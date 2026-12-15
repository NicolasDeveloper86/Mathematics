import ReachCounts

/-!
How the diagonal edges of an odd or even line change when one or two
marks move. Indices outside the line contribute no changes.
-/
namespace A403080.Reach

theorem one_diff {w x y t : Nat} {ds es : List Nat}
    (hd : ExactTiles 0 w [x] ds) (he : ExactTiles 0 w [y] es) :
    (¬ (t ∈ ds ↔ t ∈ es)) ↔ ¬ (t < x ↔ t < y) := by
  by_cases ht : t ≤ w
  · rw [diag_iff hd ht, diag_iff he ht, cnt_single, cnt_single]
    split <;> split <;> omega
  · have hd' : t ∉ ds := fun hm => ht (Nat.le_of_lt (hd.edge_bounds hm).2)
    have he' : t ∉ es := fun hm => ht (Nat.le_of_lt (he.edge_bounds hm).2)
    have hx := (hd.mark_bounds (t := x) (by simp)).2
    have hy := (he.mark_bounds (t := y) (by simp)).2
    simp [hd', he', show ¬ t < x by omega, show ¬ t < y by omega]

end A403080.Reach
