import ReachBase

namespace A403080.Reach

variable {P : Spec}

def Len (P : Spec) : Nat := P.N-1+2*P.d

def NoHole (P : Spec) : Prop :=
  ∀ t, 1 ≤ t → t ≤ Len P → ¬ P.mark t → ¬ P.mark (t-1) ∨ ¬ P.mark (t+1)

def ToE (a : State P) (t : Nat) : Prop := a.s (t-1) ≠ a.s t

def sh (a : State P) (t : Nat) : Nat := if a.y + P.d ≤ t then 1 else 0

def CrossDiff (a b : State P) (t : Nat) : Prop :=
  P.mark t ∧ (¬ (ToE a t ↔ ToE b t) ∨
    (ToE a t ∧ (a.s t + sh a t)%2 ≠ (b.s t + sh b t)%2) ∨
    (¬ ToE a t ∧ a.s t ≠ b.s t))

def DiagE (a : State P) (t : Nat) : Prop :=
  ¬ ToE a t ∧ (t + P.d + a.s t + sh a t)%2 = 1

open Classical in
noncomputable def total (P : Spec) (t : Nat) : Nat :=
  ((List.range (t+1)).filter (fun j => decide (P.mark j))).length

def DiagF (a : State P) (t : Nat) : Prop :=
  (P.mark t ∧ ToE a t ∧ a.s t = P.d) ∨
  (¬ P.mark t ∧ (t + P.d + a.s t + total P t)%2 = 0)

/-- g = 0 for shorter Y, 1 for longer Y. -/
def far (g y : Nat) : Nat := if y%2 = 1 then y else y + 2*g - 1

inductive Token where
  | x (t : Nat) (side : Bool)
  | y (side : Bool)
  | e (t : Nat)
  | f (t : Nat)
  | u (t : Nat)
  deriving DecidableEq, Repr

def Diff (g : Nat) (a b : State P) : Token → Prop
  | .x t _ => CrossDiff a b t
  | .y _ => a.y ≠ b.y
  | .e t => ¬ (DiagE a t ↔ DiagE b t)
  | .f t => ¬ (DiagF a t ↔ DiagF b t)
  | .u t => ¬ (t < far g a.y ↔ t < far g b.y)

def Short (g : Nat) (a b : State P) : Prop :=
  ∃ l : List Token, l.length ≤ 6 ∧ ∀ t, Diff g a b t → t ∈ l

end A403080.Reach
