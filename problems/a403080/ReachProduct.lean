import ReachOrdinary
import ReachGridLines

/-!
# Product of the ordinary blocks

Paths supported on a single block lift to the whole list by retaining
all other placements. The deleted index belongs to the prescribed strip.
-/

namespace A403080.Reach

abbrev Rest (n i : Nat) := {bs : List Block // ordinaryBoard (others n i) bs}

variable {n i k : Nat}

def RestDiff (a b : Rest n i) (k : Nat) (t : Token) : Prop :=
  k < n ∧ k ≠ i/2 ∧ ODiff (growth n (shortIndex n k))
    (atBlock (i/2) a.val k) (atBlock (i/2) b.val k) t

def RestStep (a b : Rest n i) : Prop :=
  ∃ l : List (Nat × Token), l.length ≤ 6 ∧ ∀ k t, RestDiff a b k t → (k,t) ∈ l

private theorem short_legal (hk : k < n) (b : Block) :
    ordinaryLegal (min (2*k+1) (2*n-(2*k+1))) b ↔
      Cover 0 (width n (2*shortIndex n k+1)) [2*b.1+1] ∧
      GeomLegal n (shortIndex n k) [2*b.1+1] b.2 := by
  obtain ⟨hi, _, hr, hg, _, hw, _⟩ := shortIndex_geometry hk
  rw [ordinaryLegal, ← hw]
  apply and_congr_right
  intro hc
  rw [geometric_iff hi hc, hr, hg]

theorem rest_legal (a : Rest n i) (hk : k < n) (hne : k ≠ i/2) :
    ordinaryLegal (min (2*k+1) (2*n-(2*k+1))) (atBlock (i/2) a.val k) :=
  (short_legal hk _).mpr (((indexed_iff n (i/2) a.val).mp a.property).2 k hk hne)

theorem rest_ext {a b : Rest n i}
    (h : ∀ k, k < n → k ≠ i/2 → atBlock (i/2) a.val k = atBlock (i/2) b.val k) :
    a = b :=
  Subtype.ext (indexed_ext a.property b.property h)

theorem odiff_refl (g : Nat) (z : Block) (t : Token) : ¬ ODiff g z z t := by
  cases t <;> simp [ODiff]

theorem restDiff_refl (a : Rest n i) (k : Nat) (t : Token) : ¬ RestDiff a a k t :=
  fun h => odiff_refl _ _ _ h.2.2

private abbrev Slot (n k : Nat) :=
  {z : Block // ordinaryLegal (min (2*k+1) (2*n-(2*k+1))) z}

private def Fixed (k : Nat) (a b : Rest n i) : Prop :=
  ∀ j, j < n → j ≠ i/2 → j ≠ k → atBlock (i/2) a.val j = atBlock (i/2) b.val j

private theorem replace_slot (a : Rest n i) (hk : k < n) (hne : k ≠ i/2) (v : Slot n k) :
    ∃ b : Rest n i, atBlock (i/2) b.val k = v.val ∧ Fixed k a b := by
  let f := fun j => if j = k then v.val else atBlock (i/2) a.val j
  obtain ⟨bs,hl,he⟩ := indexed_exists n (i/2) f
  have hb : ordinaryBoard (others n i) bs := by
    refine (indexed_iff n (i/2) _).mpr ⟨hl, ?_⟩
    intro j hj hn
    rw [he j hj hn]
    apply (short_legal hj _).mp
    unfold f
    split
    · next h => subst j; exact v.property
    · exact rest_legal a hj hn
  refine ⟨⟨bs,hb⟩, ?_, ?_⟩
  · exact (he k hk hne).trans (by simp [f])
  · intro j hj hn hjk
    exact ((he j hj hn).trans (by simp [f, hjk])).symm

private def StepAt (u v : Slot n k) : Prop :=
  ∃ l : List Token, l.length ≤ 6 ∧
    ∀ t, ODiff (growth n (shortIndex n k)) u.val v.val t → t ∈ l

/-- Use the ordinary-block path at index k. Indexing each local token by k
preserves the length bound and accounts for every change in the list. -/
private theorem lift_slot (hk : k < n) (hne : k ≠ i/2)
    {u v : Slot n k} (h : Path StepAt u v)
    {a b : Rest n i}
    (ha : atBlock (i/2) a.val k = u.val)
    (hb : atBlock (i/2) b.val k = v.val) (hf : Fixed k a b) :
    Path RestStep a b := by
  induction h generalizing a b with
  | refl u =>
    have he : a = b := by
      apply rest_ext
      intro j hj hn
      by_cases h : j = k
      · subst j; exact ha.trans hb.symm
      · exact hf _ hj hn h
    subst b
    exact .refl _
  | step h =>
    obtain ⟨l, hl, he⟩ := h
    apply Path.step
    refine ⟨l.map (fun t => (k,t)), by rw [List.length_map]; exact hl, ?_⟩
    rintro j t ⟨hj,hn,hd⟩
    by_cases h : j = k
    · subst j
      rw [ha, hb] at hd
      exact List.mem_map.mpr ⟨t, he _ hd, rfl⟩
    · rw [hf j hj hn h] at hd
      exact False.elim (odiff_refl _ _ _ hd)
  | symm _ ih => exact (ih hb ha fun j hj hn hjk => (hf j hj hn hjk).symm).symm
  | @trans u v w _ _ ih ig =>
    obtain ⟨c,hc,hac⟩ := replace_slot a hk hne v
    have hcb : Fixed k c b := fun j hj hn h =>
      (hac j hj hn h).symm.trans (hf j hj hn h)
    exact (ih ha hc hac).trans (ig hc hb hcb)

private theorem agree_through (a b : Rest n i) (m : Nat) :
    ∃ c : Rest n i, Path RestStep a c ∧
      ∀ j, j < n → j ≠ i/2 → j < m → atBlock (i/2) c.val j = atBlock (i/2) b.val j := by
  induction m with
  | zero => exact ⟨a, .refl _, fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨c, hc, eq⟩ := ih
    by_cases doChange : k < n ∧ k ≠ i/2
    · obtain ⟨hk,hne⟩ := doChange
      let u : Slot n k := ⟨_, rest_legal c hk hne⟩
      let v : Slot n k := ⟨_, rest_legal b hk hne⟩
      obtain ⟨d,hd,hf⟩ := replace_slot c hk hne v
      have hg : growth n (shortIndex n k) ≤ 1 := by unfold growth; split <;> omega
      have hp : Path StepAt u v := ordinary_path hg u v
      have hcd : Path RestStep c d := lift_slot hk hne hp rfl hd hf
      refine ⟨d,hc.trans hcd, ?_⟩
      intro j hj hn hjk
      by_cases h : j = k
      · subst j; exact hd
      · exact (hf j hj hn h).symm.trans (eq j hj hn (by omega))
    · exact ⟨c, hc, fun j hj hn hjk => eq j hj hn (by omega)⟩

theorem rest_connected (a b : Rest n i) : Path (RestStep (n:=n) (i:=i)) a b := by
  obtain ⟨c,hc,eq⟩ := agree_through a b n
  have he : c = b := rest_ext fun j hj hn => eq j hj hn hj
  exact he ▸ hc

end A403080.Reach
