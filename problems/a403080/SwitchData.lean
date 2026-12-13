import DiagonalGrid

namespace A403080.Switch

/-- Route the marks indicated by the true bits, in increasing order. -/
def pick : List Nat → List Bool → List Nat
  | t :: ts, b :: bs => if b then t :: pick ts bs else pick ts bs
  | _, _ => []

/-- A word of directions and the position of the extra attachment. -/
abbrev Route := List Bool × Nat

def start (l : Bool) (t : Nat) : Nat := t - (if l then 0 else 1)

def Good (r : Nat) (l : Bool) (xs : List Nat) (z : Route) : Prop :=
  z.1.length = xs.length ∧ (pick xs z.1).length % 2 = 1 ∧
  1 ≤ z.2 ∧ z.2 ≤ lineSize r l ∧
  (z.2 + ((pick xs z.1).filter (fun t => decide (start l t < z.2))).length) % 2 = 1

end A403080.Switch
