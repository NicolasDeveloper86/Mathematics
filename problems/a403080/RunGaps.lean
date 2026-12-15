import RunBridgeBase

/-! The gaps between maximal runs. An ordinary gap contains consecutive
candidate positions of both parities. At either end a retained gap has
the required parity automatically. When a landing lies inside a run,
assign this run to either side, taking care to retain a gap at a boundary. -/
namespace A403080.Reach.Fast

variable {P : Spec} {bs ls rs : List Block}

/-- Cut just before the first physical run starting at or beyond the landing.
In addition, keep a run touching the far end on the right even if the landing
is internal to it. -/
private theorem partitionRuns {y : Nat}
    (order : bs.Pairwise (fun b c => c.hi+2 < b.lo))
    (good : ∀ b ∈ bs, Good P b) :
    ∃ ls rs, bs = rs ++ ls ∧
      (∀ b ∈ ls, b.lo-P.d < y ∧ b.hi ≠ P.N + P.d) ∧
      (∀ b ∈ rs, y ≤ b.lo-P.d ∨ b.hi = P.N + P.d) := by
  induction bs with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons b bs ih =>
    obtain ⟨hord, ho⟩ := List.pairwise_cons.mp order
    have hg := good b (List.mem_cons_self ..)
    have gt : ∀ c ∈ bs, Good P c := fun c hc => good c (List.mem_cons_of_mem _ hc)
    by_cases r : y ≤ b.lo-P.d ∨ b.hi = P.N + P.d
    · obtain ⟨ls,rs,h,hl,hr⟩ := ih ho gt
      refine ⟨ls,b :: rs, by simp only [List.cons_append, h], hl, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact r
      · exact hr c hc
    · refine ⟨b :: bs, [], rfl, ?_, by simp⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · omega
      · have hc' := (gt c hc).le
        have := hord c hc
        have := hg.le
        have := hg.bound
        have := P.bit
        omega

private theorem spans_all {b : Block} (h : Layout P bs) (hb : b ∈ bs)
    (left : b.lo = P.d) (right : b.hi = P.N+P.d) : Closed P bs := by
  have singleton : bs = [b] := by
    rcases bs with _ | ⟨c, cs⟩
    · contradiction
    obtain ⟨ho,_⟩ := List.pairwise_cons.mp h.order
    have hc := h.good c (List.mem_cons_self ..)
    have := P.bit
    rcases List.mem_cons.mp hb with rfl | hm
    · cases cs with
      | nil => rfl
      | cons e es =>
        have he := h.good e (by simp)
        have := ho e (List.mem_cons_self ..)
        have := he.pos
        have := he.le
        omega
    · have := ho b hm
      have := hc.le
      have := hc.bound
      omega
  rw [singleton]
  simp [Closed, RunCount.noGap, skipL, skipR, lengths, left, right]

/-- Each attachment can be assigned to a retained gap. Only runs wholly
on one side of the attachment have that side forced. -/
theorem split_gap (h : Layout P bs) (hn : ¬ Closed P bs) (y : Nat)
    (lo : 1 ≤ y) (hi : y ≤ P.N) :
    ∃ rs ls : List Block, bs = rs ++ ls ∧
      (skipL P bs = true → ls ≠ []) ∧ (skipR P bs = true → rs ≠ []) ∧
      (∀ b ∈ ls, b.lo-P.d < y) ∧ (∀ b ∈ rs, y ≤ b.hi-P.d) := by
  obtain ⟨ls, rs, e, hl, hr⟩ := partitionRuns (y := y) h.order h.good
  refine ⟨rs, ls, e, ?_, ?_, fun b hb => (hl b hb).1, ?_⟩
  · intro hL empty
    obtain ⟨b,hb,he⟩ := List.any_eq_true.mp hL
    have left := beq_iff_eq.mp he
    have hm : b ∈ rs := by simpa [e, empty] using hb
    rcases hr b hm with le | eq
    · omega
    · exact hn (spans_all h hb left eq)
  · intro hR empty
    obtain ⟨b,hb,he⟩ := List.any_eq_true.mp hR
    exact (hl b (by simpa [e, empty] using hb)).2 (beq_iff_eq.mp he)
  · intro b hb
    have := (h.good b (e.symm ▸ List.mem_append_left ls hb)).le
    have := hr b hb
    omega

theorem closed_single (h : Layout P bs) (hc : Closed P bs) :
    ∃ b, bs = [b] ∧ 3 ≤ b.run.len ∧ b.lo = P.d ∧ b.hi = P.N + P.d := by
  have one : bs.length = 1 := by
    simp only [Closed, RunCount.noGap, lengths, Bool.and_eq_true, beq_iff_eq,
      List.length_map, List.length_reverse] at hc
    exact hc.2
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp one
  simp [Closed, RunCount.noGap, lengths, skipL, skipR] at hc
  refine ⟨b,rfl,?_,hc⟩
  have := P.size
  have := (h.good b (by simp)).pos
  unfold Block.hi at hc
  omega

/-- A retained split admits a landing with the prescribed prefix parity.
An interior gap has at least three positions, so the first two suffice.
The end gaps can use the endpoint itself. -/
theorem place (h : Layout P bs) (e : bs = rs ++ ls)
    (hl : skipL P bs = true → ls ≠ []) (hr : skipR P bs = true → rs ≠ [])
    (q : Bool) (ql : ls = [] → q = false) (qr : rs = [] → q = true) :
    ∃ y : Nat, 1 ≤ y ∧ y ≤ P.N ∧ (y + q.toNat)%2 = 1 ∧
      (∀ b ∈ ls, b.hi-P.d < y) ∧ (∀ b ∈ rs, y ≤ b.lo-P.d) := by
  have := P.bit
  have := P.size
  have := P.even
  subst bs
  cases ls with
  | nil =>
    refine ⟨1, by omega, by omega, by rw [ql rfl]; decide, by simp, ?_⟩
    intro b hb
    have hm := List.mem_append_left ([] : List Block) hb
    have := (h.good b hm).pos
    have : b.lo ≠ P.d := fun eq =>
      hl (List.any_eq_true.mpr ⟨b, hm, beq_iff_eq.mpr eq⟩) rfl
    omega
  | cons b ls =>
    cases rs with
    | nil =>
      refine ⟨P.N, by omega, by omega, ?_, ?_, by simp⟩
      · rw [qr rfl, Bool.toNat_true]
        omega
      · intro c hc
        have := (h.good c hc).bound
        have : c.hi ≠ P.N + P.d := fun eq =>
          hr (List.any_eq_true.mpr ⟨c, hc, beq_iff_eq.mpr eq⟩) rfl
        omega
    | cons a rs =>
      have hb := h.good b (by simp)
      have ha := h.good a (by simp)
      obtain ⟨_, order, across⟩ := List.pairwise_append.mp h.order
      have := across a (by simp) b (by simp)
      have := ha.le
      have := ha.bound
      have := hb.pos
      have := hb.le
      obtain ⟨y,he,hp⟩ : ∃ y, (y = b.hi-P.d+1 ∨ y = b.hi-P.d+2) ∧
          (y + q.toNat)%2 = 1 := by
        by_cases hp : (b.hi-P.d+1 + q.toNat)%2 = 1
        · exact ⟨_,.inl rfl,hp⟩
        · exact ⟨_,.inr rfl,by omega⟩
      refine ⟨y, by omega, by omega, hp, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hm
        · omega
        · have := (List.pairwise_cons.mp order).1 c hm
          omega
      · intro c hc
        have := across c hc b (by simp)
        omega

end A403080.Reach.Fast
