import DiagonalGrid
import ReachEdges

/-!
Read the diagonal and crossing edges of the affected block and of each
ordinary block from a grid matching. The single mark on the opposite
line is obtained from the actual neighboring edge.
-/
namespace A403080.Reach

def growth (n i : Nat) : Nat :=
  if width n (activeAt i) < width n (oppositeAt i) then 1 else 0

variable {n i k : Nat} {b : Board n} {xs : List Nat}

private theorem far_of_across {d e y t : Nat} (hy : 1 ≤ y)
    (ht : Cover 0 (width n e) [t]) (ha : acrossAt n d y e t) :
    t = far (if width n d < width n e then 1 else 0) y := by
  simp only [cover_iff, gaps, Nat.sub_zero] at ht
  simp only [acrossAt, across_iff] at ha
  by_cases hw : width n d < width n e
  · rw [ite_eq_left hw, far]
    unfold width at hw ht
    rcases ha with ⟨he, hx⟩ | ⟨he, hx⟩ <;> split at hx <;> split <;> omega
  · rw [ite_eq_right hw, far]
    unfold width at hw ht
    rcases ha with ⟨he, hx⟩ | ⟨he, hx⟩ <;> split at hx <;> split <;> omega

theorem mate_eq_far (hi : i < 2*n)
    (hop : (b.marks (oppositeAt i)).length = 1) :
    b.mate i = far (growth n i) (b.extract i).2.1.2 := by
  obtain ⟨hy, _, ht, ha, _⟩ := b.opposite_data i hi hop
  exact far_of_across hy ht ha

private theorem shared_lines (hi : i < 2*n)
    (hop : (b.marks (oppositeAt i)).length = 1) :
    ExactTiles 0 (width n (activeAt i)) ((b.extract i).2.1.1 ++ [(b.extract i).2.1.2])
      (b.along (activeAt i)) ∧
    ExactTiles 0 (width n (oppositeAt i)) [far (growth n i) (b.extract i).2.1.2]
      (b.along (oppositeAt i)) := by
  rw [← mate_eq_far hi hop]
  obtain ⟨_, _, _, _, hc⟩ := b.opposite_data i hi hop
  generalize (b.extract i).2.1.2 = y at hc ⊢
  have ha := b.exactTiles (activeAt i)
  have ho := b.exactTiles (oppositeAt i)
  by_cases he : i%2 = 0
  · rw [ite_eq_left he] at hc
    have e₁ : activeAt i = 2*i+2 := by unfold activeAt; omega
    have e₂ : oppositeAt i = 2*i+3 := by simp [oppositeAt, he]
    simp only [e₁, e₂, cutMarks, Board.extract, he, ite_true, Board.hi,
      show 2*i+2-1 = 2*i+1 by omega, show 2*i+3-1 = 2*i+2 by omega,
      hc.1, hc.2, List.map_cons, List.map_nil, List.append_nil] at ha ho ⊢
    exact ⟨ha, ho⟩
  · rw [ite_eq_right he] at hc
    have e₁ : activeAt i = 2*i := by unfold activeAt; omega
    have e₂ : oppositeAt i = 2*i-1 := by simp [oppositeAt, he]
    simp only [e₁, e₂, cutMarks, Board.extract, he, ite_false, Board.lo,
      show 2*i-1-1 = 2*i-2 by omega, hc.1, hc.2, List.map_cons,
      List.map_nil, List.nil_append] at ha ho ⊢
    refine ⟨?_, ho⟩
    intro t
    rw [List.perm_append_comm.count_eq]
    exact ha t


theorem grid_lines (hi : i < 2*n) (h : b.PrescribedMarks i xs) :
    ExactTiles 0 (width n (activeAt i)) ((b.extract i).2.1.1 ++ [(b.extract i).2.1.2])
      (b.along (activeAt i)) ∧
    ExactTiles 0 (width n (inactiveAt i)) (b.extract i).2.2 (b.along (inactiveAt i)) ∧
    ExactTiles 0 (width n (oppositeAt i)) [far (growth n i) (b.extract i).2.1.2]
      (b.along (oppositeAt i)) := by
  obtain ⟨ha, ho⟩ := shared_lines hi (b.opposite_single i hi h.2)
  refine ⟨ha, ?_, ho⟩
  have hf := b.far_empty i hi h.2
  have hh := b.exactTiles (inactiveAt i)
  by_cases he : i%2 = 0
  · rw [farCut, ite_eq_left he] at hf
    have h₁ : inactiveAt i = 2*i := by unfold inactiveAt; omega
    simp only [h₁, cutMarks, hf, List.map_nil, List.nil_append, Board.extract, he,
      ite_true, Board.lo] at hh ⊢
    exact hh
  · rw [farCut, ite_eq_right he] at hf
    have h₁ : inactiveAt i = 2*i+2 := by unfold inactiveAt; omega
    simp only [h₁, cutMarks, hf, List.map_nil, List.append_nil, Board.extract, he,
      ite_false, Board.hi, show 2*i+2-1 = 2*i+1 by omega] at hh ⊢
    exact hh

theorem ordinary_lines (hk : k < n) (hne : k ≠ i/2) (hi : i < 2*n)
    (h : b.PrescribedMarks i xs) :
    let j := shortIndex n k
    ExactTiles 0 (width n (activeAt j)) ((b.extract j).2.1.1 ++ [(b.extract j).2.1.2])
      (b.along (activeAt j)) ∧
    ExactTiles 0 (width n (2*j+1)) (b.marks (2*j+1)) (b.along (2*j+1)) ∧
    ExactTiles 0 (width n (oppositeAt j)) [far (growth n j) (b.extract j).2.1.2]
      (b.along (oppositeAt j)) := by
  obtain ⟨hj, he, _⟩ := shortIndex_geometry hk
  have hop : (b.marks (oppositeAt (shortIndex n k))).length = 1 := by
    generalize shortIndex n k = j at *
    unfold oppositeAt
    split
    · rw [show 2*j+3 = 2*(j+1)+1 by omega]
      exact h.2 _ (by omega) (by omega)
    · rw [show 2*j-1 = 2*(j-1)+1 by omega]
      exact h.2 _ (by omega) (by omega)
  obtain ⟨ha, ho⟩ := shared_lines hj hop
  exact ⟨ha, b.exact_marks _, ho⟩

end A403080.Reach
