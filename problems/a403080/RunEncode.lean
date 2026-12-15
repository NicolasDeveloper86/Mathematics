import RunLocal

/-! The run word reads the incoming parity and the local test from each
block of a normalized state. It does not record the choice of a gap. -/
namespace A403080.Reach.Fast

variable {P : Spec}

noncomputable def tag (a : State P) (b : Block) : Bool × Bool :=
  (decide (a.s (b.lo-1) = 1), test P a.s a.y b)

noncomputable def encode (a : State P) (bs : List Block) : RunCount.Word :=
  bs.map (tag a)

end A403080.Reach.Fast
