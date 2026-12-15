import ReachMetric
import ReachOtherEdges
import ReachProduct
namespace A403080.Reach

abbrev Addr := Sum Token (Nat × Token)
abbrev Across := Nat × (Nat × Nat)
abbrev Along := Nat × Nat

def hasX {n : Nat} (b : Board n) (e : Across) : Prop := e.2 ∈ b.across e.1
def hasD {n : Nat} (b : Board n) (e : Along) : Prop := e.2 ∈ b.along e.1

def changed {α : Type} (f g : α → Prop) (e : α) : Prop := ¬ (f e ↔ g e)

def tok : Addr → Token
  | .inl t => t
  | .inr z => z.2

def isX : Token → Prop
  | .x _ _ | .y _ => True
  | _ => False

def used {n : Nat} (i : Nat) (xs : List Nat) (b c : Board n) : Addr → Prop
  | .inl t => localEdges i xs b c t
  | .inr (k,t) => k < n ∧ k ≠ i/2 ∧ outsideEdges k b c t

/-- A bijective reindexing of the indicated finite supports. -/
structure Indexes {α β : Type} (P : α → Prop) (Q : β → Prop) (f : α → β) : Prop where
  maps : ∀ a, P a → Q (f a)
  inj : ∀ a b, P a → P b → f a = f b → a = b
  onto : ∀ b, Q b → ∃ a, P a ∧ f a = b

end A403080.Reach
