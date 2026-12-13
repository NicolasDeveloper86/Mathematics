import SwitchBoards

/-!
Locality on the original edges of the board. Each block has four cuts.
Within the distinguished block one outer cut is always empty, so only
three consecutive cuts and the four lines they touch can change.
-/

namespace A403080.Switch

variable {n i : Nat} {xs ys : List Nat} {b c : Board n}

/-- The leftmost of the three potentially changing cuts.
Cut d joins lines d and d+1 in the board's diagonal coordinates. -/
def firstCut (i : Nat) := if i%2 = 0 then 2*i else 2*i-1

private theorem along_of_cuts (d : Nat)
    (h₁ : b.across (d-1) = c.across (d-1)) (h₂ : b.across d = c.across d) :
    b.along d = c.along d := by
  have ht := b.exactTiles d
  rw [cutMarks, h₁, h₂] at ht
  exact ht.unique (c.exactTiles d) (b.along_order d) (c.along_order d)

private theorem other_block (hb : b.PrescribedMarks i xs) (hc : c.PrescribedMarks i ys)
    (hs : SameOutside i b c) (d : Nat) (hd : d/4 ≠ i/2) :
    b.across d = c.across d := by
  by_cases hl : d < 4*n
  · have hk : d/4 < n := by omega
    obtain ⟨hj, he, _⟩ := shortIndex_geometry hk
    have hop (a : Board n) (zs : List Nat) (ha : a.PrescribedMarks i zs) :
        (a.marks (oppositeAt (shortIndex n (d/4)))).length = 1 := by
      unfold oppositeAt
      split
      · rw [show 2*shortIndex n (d/4)+3 = 2*(shortIndex n (d/4)+1)+1 by omega]
        exact ha.2 _ (by omega) (by omega)
      · rw [show 2*shortIndex n (d/4)-1 = 2*(shortIndex n (d/4)-1)+1 by omega]
        exact ha.2 _ (by omega) (by omega)
    obtain ⟨h₀,h₁,h₂,h₃⟩ := b.extract_block c _ _ hk he
      (hop b xs hb) (hop c ys hc) (hs _ hk hd).2
    rcases (show d = 4*(d/4) ∨ d = 4*(d/4)+1 ∨ d = 4*(d/4)+2 ∨ d = 4*(d/4)+3
      by omega) with h | h | h | h
    · rw [h]; exact h₀
    · rw [h]; exact h₁
    · rw [h]; exact h₂
    · rw [h]; exact h₃
  · rw [b.exterior_across d (Or.inr (by omega)), c.exterior_across d (Or.inr (by omega))]

variable (hi : i < 2*n) (hb : b.PrescribedMarks i xs) (hc : c.PrescribedMarks i ys)
  (hs : SameOutside i b c)
include hi hb hc hs

/-- Outside three consecutive cuts, every horizontal and vertical edge agrees. -/
theorem outside_across_interval (d : Nat) (hd : d < firstCut i ∨ firstCut i + 2 < d) :
    b.across d = c.across d := by
  by_cases hk : d/4 = i/2
  · have h₁ := (b.opposite_data i hi (b.opposite_single i hi hb.2)).2.2.2.2
    have h₂ := (c.opposite_data i hi (c.opposite_single i hi hc.2)).2.2.2.2
    unfold firstCut at hd
    by_cases h : i%2 = 0
    · rw [ite_eq_left h] at hd h₁ h₂
      rw [show d = 2*i+3 by omega, h₁.2, h₂.2]
    · rw [ite_eq_right h] at hd h₁ h₂
      rw [show d = 2*i-2 by omega, h₁.2, h₂.2]
  · exact other_block hb hc hs d hk

/-- Outside the four incident lines, every diagonal edge agrees. -/
theorem outside_along_interval (d : Nat) (hd : d < firstCut i ∨ firstCut i + 3 < d) :
    b.along d = c.along d :=
  along_of_cuts d (outside_across_interval hi hb hc hs _ (by omega))
    (outside_across_interval hi hb hc hs _ (by omega))

theorem outside_across (d : Nat) (hd : d/4 ≠ i/2) : b.across d = c.across d := by
  apply outside_across_interval hi hb hc hs
  unfold firstCut
  split <;> omega

theorem outside_along (d : Nat) (hd : d/4 ≠ i/2) (hd' : (d-1)/4 ≠ i/2) :
    b.along d = c.along d :=
  along_of_cuts d (outside_across hi hb hc hs _ hd') (outside_across hi hb hc hs _ hd)

end A403080.Switch
