import RunCount

/-!
# Which breaks need a bit in the run word?

For a standard route, two consecutive unavailable attachments can only
separate states with that route at an isolated mark. At any other break
an internal prefix differs from its default, so the exception for a
two-mark run already forces both states to lie on the same side.
-/
namespace A403080.Reach.Fast

def Solo (P : Spec) (t : Nat) : Prop :=
  P.mark t ∧ ¬ P.mark (t-1) ∧ ¬ P.mark (t+1)

def Barrier (P : Spec) (s : Nat → Nat) (t : Nat) : Prop :=
  Solo P t ∧ s (t-1) ≠ s t ∧ s (t-1) = (t-P.d)%2

variable {P : Spec} {a b : State P} {t q : Nat}

private theorem unavailable (a : State P) (lo : 1 ≤ q) (hi : q ≤ P.N) :
    ¬ Valid P a.s q ↔ a.s (q+P.d-1) = q%2 := by
  simp only [Valid, lo, hi, true_and]
  have := a.bit (q+P.d-1)
  omega

private theorem break_of_barrier (h : Barrier P a.s t) :
    ¬ Valid P a.s (t-P.d) ∧ ¬ Valid P a.s (t-P.d+1) := by
  obtain ⟨hs,ne,eq⟩ := h
  have hd := P.bit
  have ht := (P.bounds t hs.1).1
  constructor
  · intro v
    have e := (unavailable a v.1 v.2.1).mpr
    rw [show t-P.d+P.d-1 = t-1 by omega] at e
    exact e eq v
  · intro v
    have e := (unavailable a v.1 v.2.1).mpr
    rw [show t-P.d+1+P.d-1 = t by omega] at e
    have := a.bit t
    exact e (by omega) v

private theorem forced (ha : normal a = a.s) (hi : Internal P t)
    (hne : a.s t ≠ (t-P.d)%2) : Blocked a t := by
  have e := congrFun ha t
  unfold normal at e
  split at e
  · exact False.elim (hne e.symm)
  · next h => exact Classical.byContradiction fun h' => h ⟨hi,fun h'' => h' h''.2⟩

private theorem side (v : Valid P a.s b.y) (bad : ¬ Valid P a.s (q+1)) :
    b.y ≠ q+1 := by
  intro e
  exact bad (e ▸ v)

/-- For fixed normal prefixes, the remaining component information consists
exactly of the sides of singleton barriers. This includes boundary barriers
with one position outside the attachment range. -/
theorem same_iff (ha : normal a = a.s) (hb : normal b = b.s) :
    SameLabel a b ↔ a.s = b.s ∧ ∀ t, Barrier P a.s t → (a.y ≤ t-P.d ↔ b.y ≤ t-P.d) := by
  rw [SameLabel, ha, hb]
  refine and_congr_right fun e => ?_
  have vb : Valid P a.s b.y := e.symm ▸ b.valid
  constructor
  · intro same t h
    obtain ⟨h₀,h₁⟩ := break_of_barrier h
    have cut := same _ h₀ h₁
    have na := side a.valid h₁
    have nb := side vb h₁
    omega
  intro tests q bad₀ bad₁
  have na := side a.valid bad₁
  have nb := side vb bad₁
  by_cases inside : 1 ≤ q ∧ q+1 ≤ P.N
  · let t := q+P.d
    have hp : a.s (t-1) = q%2 :=
      (unavailable a inside.1 (by omega)).mp bad₀
    have hr : a.s t = (q+1)%2 := by
      have eq := (unavailable a (by omega) inside.2).mp bad₁
      rwa [show q+1+P.d-1 = t by unfold t; omega] at eq
    have qeq : t-P.d = q := Nat.add_sub_cancel _ _
    have ne : a.s (t-1) ≠ a.s t := by omega
    have mark : P.mark t := Classical.byContradiction fun h => ne (a.same t h)
    by_cases prev : P.mark (t-1)
    · have pair : Internal P (t-1) :=
        ⟨prev, by rw [Nat.sub_add_cancel (P.bounds t mark).1]; exact mark⟩
      have exc : a.s (t-1) ≠ (t-1-P.d)%2 := by omega
      have left := (forced ha pair exc).2.2
      have right := (forced hb pair (e ▸ exc)).2.2
      omega
    by_cases next : P.mark (t+1)
    · have pair : Internal P t := ⟨mark,next⟩
      have exc : a.s t ≠ (t-P.d)%2 := by omega
      have left := (forced ha pair exc).2.2
      have right := (forced hb pair (e ▸ exc)).2.2
      omega
    have cut := tests t ⟨⟨mark,prev,next⟩,ne,by rw [qeq,hp]⟩
    omega
  · obtain ⟨la,ua,_⟩ := a.valid
    obtain ⟨lb,ub,_⟩ := b.valid
    omega

end A403080.Reach.Fast
