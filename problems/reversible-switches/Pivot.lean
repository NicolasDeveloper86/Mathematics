import Init

/-!
A pivot in a nonempty part of a finite graph

Grow a simple path until its endpoint has no fresh neighbor in the
chosen set. Every neighbor of the final endpoint in that set lies
on the earlier path, so it reaches the initial vertex while avoiding
the final endpoint. An empty earlier path gives an isolated endpoint.
-/
namespace SwitchNet

variable {V : Type}

/-- A walk in the graph obtained by deleting w, including both endpoints. -/
inductive Avoid (E : V → V → Prop) (w : V) : V → V → Prop where
  | refl {t} (ht : t ≠ w) : Avoid E w t t
  | cons {x y t} (hx : x ≠ w) (xy : E x y) (tail : Avoid E w y t) : Avoid E w x t

theorem Avoid.left {E : V → V → Prop} {w t x : V} (h : Avoid E w x t) : x ≠ w := by
  cases h with
  | refl ht => exact ht
  | cons hx _ _ => exact hx

theorem Avoid.right {E : V → V → Prop} {w t x : V} (h : Avoid E w x t) : t ≠ w := by
  induction h with
  | refl ht => exact ht
  | cons _ _ _ ih => exact ih

/-- All neighbors of the pivot in S lie in one component after its deletion,
or it has no neighbor in S. The list may have repeats. -/
theorem pivot (all : List V) (covers : ∀ v, v ∈ all)
    (E : V → V → Prop) (sym : ∀ x y, E x y → E y x) (irr : ∀ x, ¬ E x x)
    (S : V → Prop) (nonempty : ∃ v, S v) :
    ∃ w, S w ∧ ((∃ t, t ≠ w ∧ ∀ x, S x → E w x → Avoid E w x t) ∨
      (∀ x, S x → ¬ E w x)) := by
  classical
  obtain ⟨root, sr⟩ := nonempty
  -- The earlier vertices of the growing path already reach root while
  -- avoiding any vertex that does not occur in that earlier path.
  suffices ∀ k (remaining past : List V) (v : V),
      remaining.length = k → (∀ z, z ∉ past → z ∈ remaining) →
      S v → v ∉ past → (v = root ∨ ∃ u ∈ past, E v u) →
      (∀ w, w ∉ past → ∀ x ∈ past, Avoid E w x root) →
      ∃ w, S w ∧ ((∃ t, t ≠ w ∧ ∀ x, S x → E w x → Avoid E w x t) ∨
        (∀ x, S x → ¬ E w x)) from
    this all.length all [] root rfl (fun z _ => covers z) sr (by simp)
      (Or.inl rfl) (by simp)
  intro k
  induction k with
  | zero =>
    intro remaining past v hk cover _ fresh _ _
    have hv := cover v fresh
    simp [List.length_eq_zero_iff.mp hk] at hv
  | succ k ih =>
    intro remaining past v hk cover sv fresh path av
    by_cases extend : ∃ z, S z ∧ E v z ∧ z ∉ v :: past
    · obtain ⟨z, sz, vz, next⟩ := extend
      refine ih (remaining.erase v) (v :: past) z ?_ ?_ sz next
        (Or.inr ⟨v, by simp, sym v z vz⟩) ?_
      · rw [List.length_erase_of_mem (cover v fresh), hk]
        rfl
      · intro u hu
        simp only [List.mem_cons, not_or] at hu
        exact (List.mem_erase_of_ne hu.1).mpr (cover u hu.2)
      · intro w hw x hx
        simp only [List.mem_cons, not_or] at hw
        rcases List.mem_cons.mp hx with rfl | old
        · rcases path with rfl | ⟨u,hu,e⟩
          · exact .refl (Ne.symm hw.1)
          · exact .cons (Ne.symm hw.1) e (av w hw.2 u hu)
        · exact av w hw.2 x old
    · refine ⟨v,sv,?_⟩
      have reach (x : V) (sx : S x) (e : E v x) : Avoid E v x root := by
        apply av v fresh x
        apply Classical.byContradiction
        intro hx
        exact extend ⟨x,sx,e,by
          intro h
          rcases List.mem_cons.mp h with rfl | hm
          · exact irr _ e
          · exact hx hm⟩
      by_cases neighbor : ∃ x, S x ∧ E v x
      · obtain ⟨x,sx,e⟩ := neighbor
        exact Or.inl ⟨root,(reach x sx e).right,reach⟩
      · exact Or.inr (fun x sx e => neighbor ⟨x,sx,e⟩)

end SwitchNet
