import RunCount
import ComponentResults

/-! A block records a physical position on the prescribed line together
with its rank and length in the four-counter scan. Lists of blocks and
words both have the rightmost entry first. -/
namespace A403080.Reach.Fast

structure Block where
  lo : Nat
  run : RunCount.Run

def Block.hi (b : Block) := b.lo + b.run.len - 1

structure Good (P : Spec) (b : Block) : Prop where
  pos : 1 ≤ b.lo
  len : 1 ≤ b.run.len
  rank : 1 ≤ b.run.rank
  parity : b.lo % 2 = b.run.rank % 2
  shorter : b.run.shorter.toNat = P.d
  before : ¬ P.mark (b.lo-1)
  after : ¬ P.mark (b.hi+1)
  inside : ∀ t, b.lo ≤ t → t ≤ b.hi → P.mark t

structure Layout (P : Spec) (bs : List Block) : Prop where
  ne : bs ≠ []
  good : ∀ b ∈ bs, Good P b
  order : bs.Pairwise (fun b c => c.hi+2 < b.lo)
  cover : ∀ t, P.mark t → ∃ b ∈ bs, b.lo ≤ t ∧ t ≤ b.hi

def lengths (bs : List Block) : List Nat := bs.reverse.map (fun b => b.run.len)
def skipL (P : Spec) (bs : List Block) : Bool := bs.any (fun b => b.lo == P.d)
def skipR (P : Spec) (bs : List Block) : Bool := bs.any (fun b => b.hi == P.N + P.d)

def Closed (P : Spec) (bs : List Block) : Prop :=
  RunCount.noGap (skipL P bs) (skipR P bs) (lengths bs) = true

variable {P : Spec} {b : Block}

theorem Good.le (g : Good P b) : b.lo ≤ b.hi := by
  unfold Block.hi
  have := g.len
  omega

theorem Good.bound (g : Good P b) : b.hi ≤ P.N-1+2*P.d :=
  (P.bounds _ (g.inside _ g.le (Nat.le_refl _))).2

end A403080.Reach.Fast
