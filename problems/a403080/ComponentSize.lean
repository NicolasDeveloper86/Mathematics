import ComponentSums

/-!
# Counting a single component

Read the standard prefix of the input once. For each attachment in the
same piece of that prefix, count the independent internal bits that are
neither pinned by the attachment nor held by a blocked two-mark run.
-/

namespace A403080.Reach

variable {P : Spec} {a b : State P}

/-- Every legal attachment in the piece of the normalized route is attained
by a state with that route, and this state is already in normal form. -/
theorem attachment_normal (a : State P) (y : Nat) (hy : Valid P (normal a) y)
    (hp : SamePiece (Valid P (normal a)) a.y y) :
    ∃ b : State P, b.y = y ∧ b.s = normal a ∧ normal b = b.s := by
  obtain ⟨u, hau, hu, hs⟩ := normalize a
  have hv : Valid P u.s y := hs.symm ▸ hy
  let b : State P := {u with y := y, valid := hv}
  have hpiece : SamePiece (Valid P u.s) u.y b.y := by
    rw [hs, ← hu]
    exact hp
  have he : u.s = b.s := rfl
  have path : Path Lower u b := by
    by_cases h : u.y ≤ b.y
    · exact upward he h hpiece
    · exact (upward he.symm (by omega) hpiece.symm).symm
  exact ⟨b, rfl, hs, (lower_label (hau.trans path)).1.symm.trans hs.symm⟩

/-- Test a prefix index at the specified attachment y. The first two
conditions are the reset test in normal. The last excludes the pinned bit. -/
def FreeAt (P : Spec) (s : Nat → Nat) (y t : Nat) : Prop :=
  (Internal P t ∧ ¬ (Two P t ∧
    (s (t-1) = 1-P.d ∧ s (t+1) = P.d ∧
      ((t%2 = 1 ∧ y ≤ t-P.d) ∨ (t%2 = 0 ∧ t-P.d+2 ≤ y))))) ∧
  y+P.d-1 ≠ t

noncomputable def freeIndices (P : Spec) (s : Nat → Nat) (y : Nat) : List Nat := by
  classical
  exact (List.range (P.N-1+2*P.d)).filter (fun t => decide (FreeAt P s y t))

private theorem free_mem {s : Nat → Nat} {y t : Nat} :
    t ∈ freeIndices P s y ↔ FreeAt P s y t := by
  simp only [freeIndices, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨(P.bounds (t+1) h.1.1.2).2, h⟩⟩

private theorem reset_iff (hy : a.y = b.y)
    (gap : ∀ j, ¬ Internal P j → a.s j = b.s j) (t : Nat) :
    (Internal P t ∧ ¬ (Two P t ∧ Blocked a t)) ↔
      (Internal P t ∧ ¬ (Two P t ∧ Blocked b t)) := by
  by_cases ht : Two P t
  · unfold Blocked
    rw [gap _ ht.2.1, gap _ ht.2.2, hy]
  · simp [ht]

private theorem same_pin (hy : a.y = b.y) (t : Nat) (e : a.y+P.d-1 = t) :
    a.s t = b.s t := by
  have ha := a.valid.2.2
  have hb := b.valid.2.2
  rw [e] at ha
  rw [← hy, e] at hb
  have := a.bit t
  have := b.bit t
  omega

/-- At fixed y, normalizing erases exactly the freely assignable bits.
Both neighbors of a maximal two-mark run are outside all internal indices. -/
private theorem normal_fiber (hy : a.y = b.y) :
    normal a = normal b ↔
      ∀ t, t ∉ freeIndices P a.s a.y → a.s t = b.s t := by
  constructor
  · intro h t ht
    have gap (j : Nat) (hj : ¬ Internal P j) : a.s j = b.s j := by
      simpa only [normal, hj, false_and, ite_false] using congrFun h j
    by_cases e : a.y+P.d-1 = t
    · exact same_pin hy t e
    have h₁ : ¬ (Internal P t ∧ ¬ (Two P t ∧ Blocked a t)) :=
      fun hr => ht (free_mem.mpr ⟨hr, e⟩)
    have h₂ := mt (reset_iff hy gap t).mpr h₁
    simpa only [normal, ite_eq_right h₁, ite_eq_right h₂] using congrFun h t
  · intro h
    have gap (j : Nat) (hj : ¬ Internal P j) : a.s j = b.s j :=
      h j fun hm => hj (free_mem.mp hm).1.1
    funext t
    by_cases e : Internal P t ∧ ¬ (Two P t ∧ Blocked a t)
    · rw [normal, normal, ite_eq_left e, ite_eq_left ((reset_iff hy gap t).mp e)]
    · rw [normal, normal, ite_eq_right e, ite_eq_right (mt (reset_iff hy gap t).mpr e)]
      exact h t fun hm => e (free_mem.mp hm).1

/-! ## The cube of independent choices -/

private def Vary (xs : List Nat) (a b : State P) : Prop :=
  a.y = b.y ∧ ∀ t, t ∉ xs → a.s t = b.s t

private theorem complement_at (a : State P) {t : Nat}
    (hi : Internal P t) (hp : a.y+P.d-1 ≠ t) :
    ∃ b : State P, a.y = b.y ∧ a.s t ≠ b.s t ∧ ∀ i, i ≠ t → a.s i = b.s i := by
  let f := fun j => if j = t then 1-a.s j else a.s j
  have lo := (P.bounds t hi.1).1
  have up := (P.bounds (t+1) hi.2).2
  have diff (j : Nat) (hj : j ≠ t) : f j = a.s j := by simp [f, hj]
  have hv : Valid P f a.y :=
    ⟨a.valid.1, a.valid.2.1, by rw [diff _ hp]; exact a.valid.2.2⟩
  have bit (j) : f j ≤ 1 := by
    unfold f
    split
    · omega
    · exact a.bit _
  have last (j) (hj : P.N-1+2*P.d ≤ j) : f j = 1 :=
    (diff j (by omega)).trans (a.last _ hj)
  have same (j) (hj : ¬ P.mark j) : f (j-1) = f j := by
    have hn : j ≠ t := by rintro rfl; exact hj hi.1
    have hm : j-1 ≠ t := fun e => hj ((show t+1 = j by omega) ▸ hi.2)
    rw [diff _ hm, diff _ hn, a.same _ hj]
  refine ⟨⟨f, a.y, bit, (diff _ (by omega)).trans a.zero, last, same, hv⟩,
    rfl, ?_, fun j hj => (diff j hj).symm⟩
  change a.s t ≠ f t
  simp only [f, ite_true]
  have := a.bit t
  omega

private theorem vary_count (xs : List Nat) (a : State P) (nd : xs.Nodup)
    (free : ∀ t ∈ xs, Internal P t ∧ a.y+P.d-1 ≠ t) :
    Counts (Vary xs a) (2^xs.length) := by
  induction xs generalizing a with
  | nil =>
    exact counts_one a ⟨rfl, fun _ _ => rfl⟩ (fun b hb =>
      State.ext (funext fun t => (hb.2 t (by simp)).symm) hb.1.symm)
  | cons t xs ih =>
    obtain ⟨hn,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨hi,hp⟩ := free t (List.mem_cons_self ..)
    obtain ⟨c,hc,ne,eq⟩ := complement_at a hi hp
    have f (j) (hj : j ∈ xs) : Internal P j ∧ a.y+P.d-1 ≠ j :=
      free j (List.mem_cons_of_mem t hj)
    have left := ih a nd' f
    have right := ih c nd' (by rw [← hc]; exact f)
    have disjoint (b : State P) (ha : Vary xs a b) (hb : Vary xs c b) : False :=
      ne ((ha.2 t hn).trans (hb.2 t hn).symm)
    rw [List.length_cons, Nat.pow_succ, Nat.mul_two]
    apply counts_iff (counts_or left right disjoint)
    intro b
    constructor
    · rintro (h|h)
      · exact ⟨h.1, fun j hj => h.2 j (fun e => hj (List.mem_cons_of_mem _ e))⟩
      · refine ⟨hc.trans h.1, ?_⟩
        intro j hj
        obtain ⟨neq,hj'⟩ := not_or.mp (mt List.mem_cons.mpr hj)
        exact (eq j neq).trans (h.2 j hj')
    · intro h
      by_cases e : a.s t = b.s t
      · refine .inl ⟨h.1, ?_⟩
        intro j hj
        by_cases ej : j = t
        · exact ej.symm ▸ e
        · exact h.2 j (mt List.mem_cons.mp (not_or.mpr ⟨ej,hj⟩))
      · refine .inr ⟨hc.symm.trans h.1, ?_⟩
        intro j hj
        by_cases ej : j = t
        · subst j
          have := a.bit t
          have := b.bit t
          have := c.bit t
          omega
        · exact (eq j ej).symm.trans (h.2 j (mt List.mem_cons.mp (not_or.mpr ⟨ej,hj⟩)))

/-- Local multiplicity at one attachment. The exponent counts prefix
positions, not the number of freely assigned directions individually. -/
noncomputable def attachmentWeight (a : State P) (y : Nat) : Nat := by
  classical
  exact if Valid P (normal a) y ∧ SamePiece (Valid P (normal a)) a.y y
    then 2^(freeIndices P (normal a) y).length else 0

/-- Total number of local states carrying the given component label. -/
noncomputable def componentSize (a : State P) : Nat :=
  ((List.range P.N).map (fun i => attachmentWeight a (i+1))).sum

theorem attachment_weight (a : State P) (y : Nat) :
    Counts (fun b : State P => SameLabel a b ∧ b.y = y) (attachmentWeight a y) := by
  classical
  unfold attachmentWeight
  split
  · next ok =>
    obtain ⟨u, hy, hs, hn⟩ := attachment_normal a y ok.1 ok.2
    have lab : SameLabel a u :=
      ⟨hs.symm.trans hn.symm, by rw [hy]; exact ok.2⟩
    rw [← hs, ← hy]
    have count : Counts (Vary (freeIndices P u.s u.y) u)
        (2^(freeIndices P u.s u.y).length) :=
      vary_count _ _ (List.nodup_range.filter _)
        (fun _ h => ⟨(free_mem.mp h).1.1,(free_mem.mp h).2⟩)
    apply counts_iff count
    intro b
    constructor
    · intro h
      have lu : SameLabel u b :=
        ⟨(normal_fiber h.1).mpr h.2, by rw [h.1]; exact SamePiece.refl _ _⟩
      exact ⟨lab.trans lu, h.1.symm⟩
    · rintro ⟨h,e⟩
      exact ⟨e.symm, (normal_fiber e.symm).mp (lab.symm.trans h).1⟩
  · next bad =>
    apply counts_none
    rintro b ⟨h,rfl⟩
    exact bad ⟨by rw [h.1]; exact normal_valid b, h.2⟩

/-- Count every state connected to the given one by adding the disjoint
attachment slices. No enumeration of direction words is needed. -/
theorem component_size (a : State P) :
    Counts (fun b : State P => SameLabel a b) (componentSize a) :=
  counts_by _ State.y P.N (attachmentWeight a)
    (fun b _ => ⟨b.valid.1, b.valid.2.1⟩)
    (fun y _ _ => attachment_weight a y)

end A403080.Reach
