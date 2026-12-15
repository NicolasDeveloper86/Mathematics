import ReachBase

/-!
# Normal routes and the components of a prescribed strip

An attachment may skip a single unavailable position. A pair of consecutive
unavailable positions separates the line. The proof uses the side of each
such pair as a component label, avoiding any search for paths.
-/

namespace A403080.Reach

/-- For legal endpoints this is precisely being in the same piece of the
ordered list after breaking it at every gap of size at least three. -/
def SamePiece (available : Nat → Prop) (x y : Nat) : Prop :=
  ∀ q, ¬ available q → ¬ available (q+1) → (q+1 < x ↔ q+1 < y)

namespace SamePiece

variable {A : Nat → Prop} {x y z : Nat}

theorem refl (A : Nat → Prop) (x : Nat) : SamePiece A x x :=
  fun _ _ _ => Iff.rfl

theorem symm (h : SamePiece A x y) : SamePiece A y x :=
  fun q hq hk => (h q hq hk).symm

theorem trans (h : SamePiece A x y) (g : SamePiece A y z) : SamePiece A x z :=
  fun q hq hk => (h q hq hk).trans (g q hq hk)

theorem of_short (hx : A x) (hy : A y) (h : x ≤ y+2) (g : y ≤ x+2) :
    SamePiece A x y := by
  intro q hq hk
  have h₁ : x ≠ q := by rintro rfl; contradiction
  have h₂ : x ≠ q+1 := by rintro rfl; contradiction
  have h₃ : y ≠ q := by rintro rfl; contradiction
  have h₄ : y ≠ q+1 := by rintro rfl; contradiction
  omega

/-- Walk monotonically through successive legal positions. The relation R
may contain whole paths on matchings, including their attachment data. -/
theorem walk {R : Nat → Nat → Prop}
    (id : ∀ x, A x → R x x)
    (comp : ∀ x y z, R x y → R y z → R x z)
    (one : ∀ x, A x → A (x+1) → R x (x+1))
    (two : ∀ x, A x → ¬ A (x+1) → A (x+2) → R x (x+2))
    (hx : A x) (hy : A y) (hxy : x ≤ y) (h : SamePiece A x y) :
    R x y := by
  suffices ∀ d x, y-x = d → A x → x ≤ y → SamePiece A x y → R x y from
    this (y-x) x rfl hx hxy h
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x hd hx hxy h
    by_cases e : x = y
    · subst y; exact id x hx
    by_cases hx1 : A (x+1)
    · exact comp _ _ _ (one x hx hx1)
        (ih (y-(x+1)) (by omega) _ rfl hx1 (by omega)
          ((of_short hx1 hx (by omega) (by omega)).trans h))
    · have ne : y ≠ x+1 := by rintro rfl; contradiction
      have hx2 : A (x+2) := by
        apply Classical.byContradiction
        intro bad
        have sep := h (x+1) hx1 bad
        have ne2 : y ≠ x+2 := by rintro rfl; contradiction
        omega
      exact comp _ _ _ (two x hx hx1 hx2)
        (ih (y-(x+2)) (by omega) _ rfl hx2 (by omega)
          ((of_short hx2 hx (by omega) (by omega)).trans h))

end SamePiece

variable {P : Spec} {a b c : State P} {t : Nat}

/-- Keep the parity at gaps, and also at a blocked maximal run of two.
At every other internal position, set it to the parity which allows
an attachment between the two consecutive starting values. -/
noncomputable def normal (a : State P) (t : Nat) : Nat := by
  classical
  exact if Internal P t ∧ ¬ (Two P t ∧ Blocked a t) then (t-P.d)%2 else a.s t

/-- The label reads only the two states. There is no path quantifier. -/
def SameLabel (a b : State P) : Prop :=
  normal a = normal b ∧ SamePiece (Valid P (normal a)) a.y b.y

theorem sameLabel_refl (a : State P) : SameLabel a a :=
  ⟨rfl, SamePiece.refl _ _⟩

theorem SameLabel.symm (h : SameLabel a b) : SameLabel b a :=
  ⟨h.1.symm, h.1 ▸ h.2.symm⟩

theorem SameLabel.trans (h : SameLabel a b) (k : SameLabel b c) : SameLabel a c :=
  ⟨h.1.trans k.1, h.2.trans (h.1.symm ▸ k.2)⟩

private theorem internal_bd (ht : Internal P t) :
    1 ≤ t ∧ t < P.N-1+2*P.d :=
  ⟨(P.bounds t ht.1).1, (P.bounds (t+1) ht.2).2⟩

/-- The legal attachment pins the parity at its own cut. -/
private theorem pinned (a : State P) (he : a.y+P.d-1 = t) :
    a.s t = (t-P.d)%2 := by
  obtain ⟨hy, _, h⟩ := a.valid
  rw [he] at h
  have hb := a.bit t
  omega

theorem normal_valid (a : State P) : Valid P (normal a) a.y := by
  have e : normal a (a.y+P.d-1) = a.s (a.y+P.d-1) := by
    unfold normal
    split
    · exact (pinned a rfl).symm
    · rfl
  exact ⟨a.valid.1, a.valid.2.1, by rw [e]; exact a.valid.2.2⟩

/-- An obstruction lies strictly beyond the nearest boundary of its side.
The odd case excludes y = t-d and the even case excludes y = t-d+2. -/
private theorem far_side (ht : Internal P t) (hb : Blocked a t) :
    (t%2 = 1 ∧ a.y < t-P.d) ∨ (t%2 = 0 ∧ t-P.d+2 < a.y) := by
  obtain ⟨hl, hr, ho|he⟩ := hb
  · have hy : a.y ≠ t-P.d := by
      intro h
      have hylo := a.valid.1
      have hidx : a.y+P.d-1 = t-1 := by omega
      have hv := a.valid.2.2
      rw [hidx, hl] at hv
      have hd := P.bit
      omega
    omega
  · have hy : a.y ≠ t-P.d+2 := by
      intro h
      have hd := P.bit
      have ht' := (internal_bd ht).1
      have hidx : a.y+P.d-1 = t+1 := by omega
      have hv := a.valid.2.2
      rw [hidx, hr] at hv
      omega
    omega

/-- A blocked two-mark run carrying a nonstandard parity cannot leave
its side of the obstruction, even if the attachment moves simultaneously. -/
private theorem persistent (h : Upper a b) (ht : Two P t) (hb : Blocked a t)
    (hne : a.s t ≠ (t-P.d)%2) : Blocked b t := by
  have he := h.lock t ht hb
  have hpin : b.y+P.d-1 ≠ t := fun eq => hne (he.trans (pinned b eq))
  have hd := P.bit
  have ht' := (internal_bd ht.1).1
  have hj := h.jump
  refine ⟨(h.gap _ ht.2.1).symm.trans hb.1, (h.gap _ ht.2.2).symm.trans hb.2.1, ?_⟩
  rcases far_side ht.1 hb with ho|he'
  · left; omega
  · right; omega

private theorem normal_exception (h : Upper a b) (ht : Internal P t)
    (hne : normal a t ≠ (t-P.d)%2) : normal a t = normal b t := by
  unfold normal at hne ⊢
  split at hne
  · contradiction
  · next hcase =>
    have hex : Two P t ∧ Blocked a t := Classical.byContradiction fun e => hcase ⟨ht,e⟩
    have hex' := persistent h hex.1 hex.2 hne
    rw [ite_eq_right hcase, ite_eq_right (fun e => e.2 ⟨hex.1,hex'⟩)]
    exact h.lock _ hex.1 hex.2

theorem upper_label (h : Upper a b) (g : Upper b a) : SameLabel a b := by
  have hn : normal a = normal b := by
    funext t
    by_cases ht : Internal P t
    · by_cases ha : normal a t = (t-P.d)%2
      · by_cases hb : normal b t = (t-P.d)%2
        · exact ha.trans hb.symm
        · exact (normal_exception g ht hb).symm
      · exact normal_exception h ht ha
    · simpa only [normal, ht, false_and, ite_false] using h.gap t ht
  exact ⟨hn, SamePiece.of_short (normal_valid a) (hn.symm ▸ normal_valid b) h.jump.1 h.jump.2⟩

/-! ## Safe changes of one prefix entry -/

private structure Change (a b : State P) (t : Nat) : Prop where
  internal : Internal P t
  place : a.y = b.y
  changed : a.s t ≠ b.s t
  same : ∀ j, j ≠ t → a.s j = b.s j

private theorem Change.step (h : Change a b t) (hn : ¬ Blocked a t) :
    Path Lower a b :=
  .step (.inl ⟨t, h.internal, h.place, h.changed, h.same, hn⟩)

private theorem change_exists (a : State P) (ht : Internal P t) (hpin : a.y+P.d-1 ≠ t) :
    ∃ b, Change a b t := by
  let f := fun j => if j = t then 1-a.s j else a.s j
  have hb := internal_bd ht
  have diff (j : Nat) (hj : j ≠ t) : f j = a.s j := by simp [f, hj]
  have valid : Valid P f a.y := by
    exact ⟨a.valid.1, a.valid.2.1, by rw [diff _ hpin]; exact a.valid.2.2⟩
  have bit (j) : f j ≤ 1 := by
    unfold f
    split
    · omega
    · exact a.bit _
  have last (j) (hj : P.N-1+2*P.d ≤ j) : f j = 1 :=
    (diff j (by omega)).trans (a.last _ hj)
  have same (j) (hj : ¬ P.mark j) : f (j-1) = f j := by
    have hn : j ≠ t := by rintro rfl; exact hj ht.1
    have hm : j-1 ≠ t := fun e => hj ((show t+1 = j by omega) ▸ ht.2)
    rw [diff _ hm, diff _ hn, a.same _ hj]
  refine ⟨⟨f, a.y, bit, (diff _ (by omega)).trans a.zero, last, same, valid⟩,
    ht, rfl, ?_, fun j hj => (diff j hj).symm⟩
  change a.s t ≠ f t
  simp only [f, ite_true]
  have := a.bit t
  omega

private theorem lower_upper (h : Lower a b) : Upper a b ∧ Upper b a := by
  rcases h with ⟨t, ht, hy, _, hs, hn⟩ | ⟨hs, hy, hj, _⟩
  · have gap : ∀ j, ¬ Internal P j → a.s j = b.s j :=
      fun j hj => hs j (fun e => hj (e ▸ ht))
    have hn' : ¬ Blocked b t := by
      unfold Blocked at *
      rw [← hs _ (show t-1 ≠ t from by have := (internal_bd ht).1; omega),
        ← hs _ (show t+1 ≠ t from by omega), ← hy]
      exact hn
    constructor
    · exact ⟨gap, by omega, fun j _ hb => hs _ (fun e => hn (e ▸ hb))⟩
    · exact ⟨fun j hj => (gap _ hj).symm, by omega,
        fun j _ hb => (hs _ (fun e => hn' (e ▸ hb))).symm⟩
  · exact ⟨⟨fun t _ => congrFun hs t, by omega, fun t _ _ => congrFun hs t⟩,
      ⟨fun t _ => congrFun hs.symm t, by omega, fun t _ _ => congrFun hs.symm t⟩⟩

theorem lower_label (h : Path Lower a b) : SameLabel a b := by
  induction h with
  | refl => exact sameLabel_refl _
  | step h => exact upper_label (lower_upper h).1 (lower_upper h).2
  | symm _ ih => exact ih.symm
  | trans _ _ ih ig => exact ih.trans ig

/-- A neighboring internal index has opposite parity and stays on the
same side of the attachment. The conclusion is independent of its bits. -/
private theorem helper_free {j : Nat} (ht : Internal P t) (hb : Blocked a t)
    (hj : Internal P j) (adj : j = t-1 ∨ j = t+1) :
    a.y+P.d-1 ≠ j ∧ ∀ b : State P, a.y = b.y → ¬ Blocked b j := by
  have hf := far_side ht hb
  have hd := P.bit
  have hi := (internal_bd ht).1
  have hi' := (internal_bd hj).1
  refine ⟨by omega, ?_⟩
  intro b hy h
  have := h.2.2
  omega

/-- The same two edits in opposite orders produce the same prefix
function. Here v is obtained by changing j in b. -/
private theorem square {j : Nat} {u v : State P} (ab : Change a b t)
    (au : Change a u j) (bv : Change b v j) (hne : j ≠ t) :
    Change u v t := by
  refine ⟨ab.internal, au.place.symm.trans (ab.place.trans bv.place), ?_, ?_⟩
  · rw [← au.same t hne.symm, ← bv.same t hne.symm]
    exact ab.changed
  · intro k hk
    by_cases e : k = j
    · subst k
      have h₁ := au.changed
      have h₂ := bv.changed
      have h₃ := ab.same j hne
      have := a.bit j
      have := u.bit j
      have := v.bit j
      omega
    rw [← au.same k e, ← bv.same k e, ab.same k hk]

private theorem detour {j : Nat} (ab : Change a b t) (hb : Blocked a t)
    (hj : Internal P j) (adj : j = t-1 ∨ j = t+1) :
    Path Lower a b := by
  obtain ⟨pin, free⟩ := helper_free ab.internal hb hj adj
  obtain ⟨u, au⟩ := change_exists a hj pin
  obtain ⟨v, bv⟩ := change_exists b hj (ab.place ▸ pin)
  have ht := (internal_bd ab.internal).1
  have uv := square ab au bv (by omega)
  have hn : ¬ Blocked u t := by
    intro hu
    apply au.changed
    rcases adj with e|e
    · rw [e, hb.1, hu.1]
    · rw [e, hb.2.1, hu.2.1]
  exact ((au.step (free a rfl)).trans (uv.step hn)).trans (bv.step (free b ab.place)).symm

private theorem repair (h : a.s t ≠ normal a t) :
    ∃ b, Path Lower a b ∧ a.y = b.y ∧ b.s t = normal a t ∧
      ∀ j, j ≠ t → a.s j = b.s j := by
  have ht : Internal P t ∧ ¬ (Two P t ∧ Blocked a t) := by
    apply Classical.byContradiction
    intro hbad
    exact h (by rw [normal, ite_eq_right hbad])
  have hn : normal a t = (t-P.d)%2 := by rw [normal, ite_eq_left ht]
  have hp : a.y+P.d-1 ≠ t := fun e => h ((pinned a e).trans hn.symm)
  obtain ⟨b, change⟩ := change_exists a ht.1 hp
  refine ⟨b, ?_, change.place, ?_, change.same⟩
  · by_cases hb : Blocked a t
    · by_cases hl : Internal P (t-1)
      · exact detour change hb hl (.inl rfl)
      · have hr : Internal P (t+1) := Classical.byContradiction fun bad =>
          ht.2 ⟨⟨ht.1,hl,bad⟩,hb⟩
        exact detour change hb hr (.inr rfl)
    · exact change.step hb
  · have := a.bit t
    have := b.bit t
    have := change.changed
    omega

private theorem sweep (a : State P) (k : Nat) :
    ∃ b, Path Lower a b ∧ a.y = b.y ∧ ∀ t, t < k → b.s t = normal a t := by
  induction k with
  | zero => exact ⟨a, .refl a, rfl, fun t ht => by omega⟩
  | succ k ih =>
    obtain ⟨b, hab, hy, hold⟩ := ih
    have hn := (lower_label hab).1
    by_cases h : b.s k = normal b k
    · refine ⟨b, hab, hy, ?_⟩
      intro t ht
      by_cases e : t = k
      · rw [e, h, hn]
      · exact hold t (by omega)
    · obtain ⟨c, hbc, hy', hk, hs⟩ := repair h
      refine ⟨c, hab.trans hbc, hy.trans hy', ?_⟩
      intro t ht
      by_cases e : t = k
      · rw [e, hk, hn]
      · exact (hs _ e).symm.trans (hold t (by omega))

/-- Change a route to standard form at its original attachment. -/
theorem normalize (a : State P) :
    ∃ b, Path Lower a b ∧ a.y = b.y ∧ b.s = normal a := by
  obtain ⟨b, hab, hy, h⟩ := sweep a (P.N-1+2*P.d)
  refine ⟨b, hab, hy, ?_⟩
  funext t
  by_cases ht : t < P.N-1+2*P.d
  · exact h t ht
  · have hi : ¬ Internal P t := fun m => ht (internal_bd m).2
    simp only [normal, hi, false_and, ite_false]
    exact (b.last t (by omega)).trans (a.last t (by omega)).symm

/-! ## Moving the attachment with a fixed route -/

private def attach (a : State P) (y : Nat) (hy : Valid P a.s y) : State P :=
  {a with y := y, valid := hy}

theorem upward (he : a.s = b.s) (hxy : a.y ≤ b.y)
    (hp : SamePiece (Valid P a.s) a.y b.y) : Path Lower a b := by
  let R := fun x y =>
    ∃ hx : Valid P a.s x, ∃ hy : Valid P a.s y, Path Lower (attach a x hx) (attach a y hy)
  have id (x) (hx : Valid P a.s x) : R x x :=
    ⟨hx, hx, .refl _⟩
  have comp (x y z) (h : R x y) (g : R y z) : R x z := by
    obtain ⟨hx, _, h'⟩ := h
    obtain ⟨_, hz, g'⟩ := g
    exact ⟨hx,hz,h'.trans g'⟩
  have one (x) (hx : Valid P a.s x) (hy : Valid P a.s (x+1)) : R x (x+1) := by
    refine ⟨hx,hy,.step (.inr ?_)⟩
    simp only [Slide, attach]
    exact ⟨True.intro, by omega, by omega, fun _ h₁ h₂ => by omega⟩
  have two (x) (hx : Valid P a.s x) (bad : ¬ Valid P a.s (x+1))
      (hy : Valid P a.s (x+2)) : R x (x+2) := by
    refine ⟨hx,hy,.step (.inr ?_)⟩
    simp only [Slide, attach]
    refine ⟨True.intro, by omega, by omega, ?_⟩
    intro y h₁ h₂
    rw [show y = x+1 by omega]
    exact bad
  have hb : Valid P a.s b.y := he.symm ▸ b.valid
  obtain ⟨_,hy,walk⟩ := SamePiece.walk id comp one two a.valid hb hxy hp
  have endeq : attach a b.y hy = b := State.ext he rfl
  rw [endeq] at walk
  exact walk

theorem lower_path (h : SameLabel a b) : Path Lower a b := by
  obtain ⟨u,hu,yu,su⟩ := normalize a
  obtain ⟨v,hv,yv,sv⟩ := normalize b
  have he : u.s = v.s := su.trans (h.1.trans sv.symm)
  have hp : SamePiece (Valid P u.s) u.y v.y := by
    rw [su, ← yu, ← yv]
    exact h.2
  refine (hu.trans ?_).trans hv.symm
  by_cases hle : u.y ≤ v.y
  · exact upward he hle hp
  · exact (upward he.symm (by omega) (he ▸ hp.symm)).symm

theorem lower_path_iff : Path Lower a b ↔ SameLabel a b :=
  ⟨lower_label, lower_path⟩

end A403080.Reach
