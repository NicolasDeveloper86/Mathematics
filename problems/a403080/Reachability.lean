import ReachClassification
import ReachDegree
import ReachCycle

/-!
# The complete reachability criterion

The line X is numbered 2*i+1 in shifted diagonal coordinates. A node
is a complete perfect matching with exactly the prescribed marks on X
and one freely placed mark on every other odd line. Paths use genuine
alternating four- or six-edge cycles. Directions are free at every step.
-/
namespace A403080.Reach

variable {n i : Nat} {xs : List Nat}

/-- On actual boards the six-edge symmetric difference test is exactly
one alternating cycle of length four or six. -/
theorem flip_iff_cycle (a b : Board n) : Flip a b ↔ CycleFlip a b :=
  cycle_iff (board_neighbors a b) (board_neighbors b a) has_loss

def Connected (a b : Eligible n i xs) : Prop :=
  Path (fun u v : Eligible n i xs => CycleFlip u.val v.val) a b

theorem connected_iff (a b : Eligible n i xs) : Connected a b ↔ Reachable a b := by
  have eq : (fun u v : Eligible n i xs => CycleFlip u.val v.val) =
      (fun u v : Eligible n i xs => Flip u.val v.val) :=
    funext fun u => funext fun v => propext (flip_iff_cycle u.val v.val).symm
  unfold Connected Reachable
  rw [eq]

/-- For every admissible one-line prescription, two matchings are
connected exactly when their finite component labels agree. -/
theorem complete_reachability (n i h : Nat) (xs : List Nat)
    (hi : i < 2*n) (hl : xs.length = 2*h+1)
    (hv : Admissible (width n (2*i+1)) xs) (a b : Eligible n i xs) :
    Connected a b ↔ label i xs a.val = label i xs b.val :=
  (connected_iff a b).trans (classification n i h xs hi hl hv a b)

/-- A Boolean decision procedure on eligible inputs. -/
def canReach (a b : Eligible n i xs) : Bool :=
  decide (label i xs a.val = label i xs b.val)

theorem canReach_correct (n i h : Nat) (xs : List Nat)
    (hi : i < 2*n) (hl : xs.length = 2*h+1)
    (hv : Admissible (width n (2*i+1)) xs) (a b : Eligible n i xs) :
    canReach a b = true ↔ Connected a b := by
  rw [complete_reachability n i h xs hi hl hv]
  exact decide_eq_true_iff

end A403080.Reach
