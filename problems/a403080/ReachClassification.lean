import ReachLift
import ReachDiagonal
import ReachCrossChanges
import ReachFinite

/-!
# Classification on the original grid

The right side is equality of finite data computed from the two boards.
There is no search over paths. The admissibility assumptions are the same
as for the one-line counting theorem.
-/
namespace A403080.Reach
open Switch

variable {n i h : Nat} {xs : List Nat}

/-- The step bound counts the symmetric difference of the actual edges,
including changes in ordinary blocks. -/
theorem indexed (hi : i < 2*n) : Indexed n i xs := by
  intro a b
  exact small_iff (cross_index hi a.property b.property)
    (diagonal_index hi a.property b.property)

theorem same_label (p : Pattern n i h xs) (a b : Eligible n i xs) :
    Reachable a b ↔ SameLabel (profile p a) (profile p b) :=
  lift_iff p (indexed p.index) a b

/-- The first coordinate records the standard prefix parity through
each physical position on the prescribed line. The second records the
last consecutive forbidden pair strictly below the attachment. -/
def label (i : Nat) (xs : List Nat) (b : Board n) : List Nat × Nat :=
  let z := b.extract i
  rawLabel (lineSize (rankAt n i) (grows n i)) (off (grows n i))
    (fun t => t ∈ xs) (fun t => cnt z.1.1 t % 2) z.2.1.2

/-- Full-grid reachability with the six-edge symmetric difference convention. -/
theorem classification (n i h : Nat) (xs : List Nat)
    (hi : i < 2*n) (hl : xs.length = 2*h+1)
    (hv : Admissible (width n (2*i+1)) xs) (a b : Eligible n i xs) :
    Reachable a b ↔ label i xs a.val = label i xs b.val := by
  let p : Pattern n i h xs := ⟨hi,hl,hv⟩
  letI : DecidablePred (spec p).mark := fun t => inferInstanceAs (Decidable (t ∈ xs))
  exact (same_label p a b).trans (finiteLabel_iff (profile p a) (profile p b)).symm

end A403080.Reach
