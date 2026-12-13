import DiagonalGrid

/-!
The switch correspondence partitions the objects into equal families.
Count the binary words over each baseline directly, including the one
empty word when h = 0.
-/

namespace A403080.Switch

private theorem words (m : Nat) :
    Counts (fun bs : List Bool => bs.length = m) (2^m) := by
  refine ⟨configurations (List.replicate m [false, true]), ?_, ?_, ?_⟩
  · apply configurations_nodup
    intro es h
    rw [(List.mem_replicate.mp h).2]
    decide
  · intro bs
    rw [mem_configurations]
    constructor
    · intro h
      simpa using h.length_eq
    · rintro rfl
      induction bs with
      | nil => exact Fits.nil
      | cons b bs ih =>
        rw [List.length_cons, List.replicate_succ]
        exact Fits.cons (by cases b <;> simp) ih
  · rw [configurations_length, List.map_replicate]
    change (List.replicate m 2).prod = 2^m
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.prod_cons, ih, Nat.pow_succ, Nat.mul_comm]

private theorem word_pairs (h : Nat) :
    Counts (fun bs : List Bool => bs.length = 2*h) (4^h) := by
  have hw := words (2*h)
  rw [Nat.pow_mul] at hw
  exact hw

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {h k : Nat}
  {R : α → (β × List Bool) → Prop}
  (e : Corresponds P (fun w : β × List Bool => Q w.1 ∧ w.2.length = 2*h) R)

include e

/-- Each baseline occurs with all four choices per pair of switches. -/
theorem count_product (single : Counts Q k) : Counts P (k * 4^h) := by
  have prod : Counts (fun w : β × List Bool => Q w.1 ∧ w.2.length = 2*h) (k * 4^h) := by
    obtain ⟨xs, hx, mx, lx⟩ := single
    obtain ⟨bs, hb, mb, lb⟩ := word_pairs h
    exact ⟨combine xs bs, combine_nodup hx hb,
      fun w => by rw [mem_combine, mx, mb],
      by rw [combine_length, lx, lb]⟩
  exact prod.transport (R := fun w a => R a w)
    ⟨e.read, e.realize, fun w a d hw ha hd => e.data_eq a d w ha hd hw,
      fun w v a hw hv ha => e.board_eq a w v ha hw hv⟩

/-- The family over a fixed valid baseline has exactly one object per word. -/
theorem count_fiber (b : β) (hb : Q b) :
    Counts (fun a => P a ∧ ∃ bits, R a (b,bits) ∧ bits.length = 2*h) (4^h) := by
  apply (word_pairs h).transport (R := fun bits a => R a (b,bits))
  constructor
  · intro bits hl
    obtain ⟨a, ha, hr⟩ := e.read (b,bits) ⟨hb, hl⟩
    exact ⟨a, ⟨ha, bits, hr, hl⟩, hr⟩
  · rintro a ⟨_, bits, hr, hl⟩
    exact ⟨bits, hl, hr⟩
  · intro bits a d hl ha hd
    exact e.data_eq a d (b,bits) ha.1 hd.1 ⟨hb, hl⟩
  · intro xs ys a hx hy ha rx ry
    exact congrArg Prod.snd (e.board_eq a (b,xs) (b,ys) ha.1 ⟨hb, hx⟩ ⟨hb, hy⟩ rx ry)

end A403080.Switch
