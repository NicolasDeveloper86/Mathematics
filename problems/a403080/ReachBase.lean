import Init

namespace A403080.Reach

/-- Positions along X are one-based. The neighboring active line has length N. -/
structure Spec where
  N : Nat
  d : Nat
  mark : Nat → Prop
  bit : d ≤ 1
  size : 2 ≤ N
  even : N % 2 = 0
  bounds : ∀ t, mark t → 1 ≤ t ∧ t ≤ N-1+2*d

def Internal (P : Spec) (t : Nat) : Prop := P.mark t ∧ P.mark (t+1)
def Two (P : Spec) (t : Nat) : Prop :=
  Internal P t ∧ ¬ Internal P (t-1) ∧ ¬ Internal P (t+1)

def Valid (P : Spec) (s : Nat → Nat) (y : Nat) : Prop :=
  1 ≤ y ∧ y ≤ P.N ∧ (y + s (y+P.d-1)) % 2 = 1

@[ext] structure State (P : Spec) where
  s : Nat → Nat
  y : Nat
  bit : ∀ t, s t ≤ 1
  zero : s 0 = 0
  last : ∀ t, P.N-1+2*P.d ≤ t → s t = 1
  same : ∀ t, ¬ P.mark t → s (t-1) = s t
  valid : Valid P s y

variable {P : Spec}

def Blocked (a : State P) (t : Nat) : Prop :=
  a.s (t-1) = 1-P.d ∧ a.s (t+1) = P.d ∧
  ((t%2 = 1 ∧ a.y ≤ t-P.d) ∨ (t%2 = 0 ∧ t-P.d+2 ≤ a.y))

def Toggle (a b : State P) (t : Nat) : Prop :=
  Internal P t ∧ a.y = b.y ∧ a.s t ≠ b.s t ∧
  (∀ j, j ≠ t → a.s j = b.s j) ∧ ¬ Blocked a t

def Slide (a b : State P) : Prop :=
  a.s = b.s ∧ a.y < b.y ∧ b.y ≤ a.y + 2 ∧
  (∀ y, a.y < y → y < b.y → ¬ Valid P a.s y)

def Lower (a b : State P) : Prop := (∃ t, Toggle a b t) ∨ Slide a b

structure Upper (a b : State P) : Prop where
  gap : ∀ t, ¬ Internal P t → a.s t = b.s t
  jump : a.y ≤ b.y+2 ∧ b.y ≤ a.y+2
  lock : ∀ t, Two P t → Blocked a t → a.s t = b.s t

/-- Finite paths in an undirected graph, including the empty path. -/
inductive Path {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl (a) : Path R a a
  | step {a b} : R a b → Path R a b
  | symm {a b} : Path R a b → Path R b a
  | trans {a b c} : Path R a b → Path R b c → Path R a c

end A403080.Reach
