import RunGrid

/-! Regression inputs run through the physical list of marked positions.
The final example checks the cardinality statement on full boards. -/
namespace A403080.Reach

example : fastCount 1 0 [1] = 1 := by decide
example : fastCount 3 2 [1,2,3] = 1 := by decide
example : fastCount 3 2 [1,2,5] = 2 := by decide
example : fastCount 4 3 [1,4,5] = 3 := by decide
example : fastCount 4 3 [1,6,7] = 2 := by decide
example : fastCount 4 3 [1,2,3,4,5,6,7] = 1 := by decide
example : fastCount 6 5 [1,4,11] = 5 := by decide
example : fastCount 6 5 [1,6,11] = 5 := by decide

private theorem pattern {n i h : Nat} {xs : List Nat}
    (test : i < 2*n ∧ xs.length = 2*h+1 ∧ xs.Pairwise (· < ·) ∧ ∀ j : Fin xs.length,
      1 ≤ xs[j.val] ∧ xs[j.val] ≤ width n (2*i+1) ∧ xs[j.val]%2 = (j.val+1)%2) :
    Switch.Pattern n i h xs :=
  ⟨test.1, test.2.1, test.2.2.1, fun j hj => test.2.2.2 ⟨j,hj⟩⟩

theorem five_groups :
    Counts (fun C : Eligible 6 5 [1,4,11] → Prop => ∃ a, C = Connected a) 5 := by
  have p : Switch.Pattern 6 5 1 [1,4,11] := pattern (by decide)
  have h := grid_fast_count p
  rw [show fastCount 6 5 [1,4,11] = 5 by decide] at h
  exact h

end A403080.Reach

open A403080.Reach
#print axioms Fast.blocks_layout
#print axioms Fast.blocks_runs
#print axioms Fast.blocks_sum
#print axioms Fast.isolated_lengths
#print axioms Fast.actual_skipL
#print axioms Fast.actual_skipR
#print axioms Fast.same_iff
#print axioms Fast.split_gap
#print axioms Fast.place
#print axioms Fast.closed_single
#print axioms Fast.local_inner
#print axioms Fast.local_forward
#print axioms Fast.local_reverse
#print axioms Fast.accepts
#print axioms Fast.realize_word
#print axioms Fast.encode_iff
#print axioms Fast.words_first
#print axioms fast_count_first
#print axioms grid_fast_count
#print axioms fast_eq_transfer
#print axioms fast_isolated
#print axioms grid_isolated_count
#print axioms grid_gap_independence
#print axioms five_groups
