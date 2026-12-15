import RunEncode

/-!
# What can be recovered from a run word?

Read a normalized prefix from right to left. At an unmarked site the
value repeats. Just before a run the first bit of its tag gives the
value. Inside the run the second bit determines it. The only information
still needed to decide communication is the side of each singleton break,
also supplied by the second bits.
-/
namespace A403080.Reach.Fast

variable {P : Spec} {bs : List Block}

private theorem recover (h : Layout P bs) (a b : State P)
    (ha : normal a = a.s) (hb : normal b = b.s)
    (tags : ∀ c ∈ bs, tag a c = tag b c) :
    a.s = b.s := by
  suffices ∀ k t, Len P ≤ t+k → a.s t = b.s t from
    funext fun t => this (Len P) t (by omega)
  intro k
  induction k with
  | zero =>
    intro t ht
    rw [Nat.add_zero] at ht
    exact (a.last t ht).trans (b.last t ht).symm
  | succ k ih =>
    intro t ht
    by_cases mark : P.mark (t+1)
    · obtain ⟨c,hc,lo,hi⟩ := h.cover (t+1) mark
      by_cases first : c.lo = t+1
      · have tests := (Prod.mk.inj (tags c hc)).1
        rw [decide_eq_decide,first,Nat.add_sub_cancel] at tests
        have := a.bit t
        have := b.bit t
        omega
      · have g := h.good c hc
        have lo' : c.lo ≤ t := by omega
        rw [local_inner g a ha lo' hi, local_inner g b hb lo' hi,
          (Prod.mk.inj (tags c hc)).2]
    · exact (a.same (t+1) mark).trans
        ((ih (t+1) (by omega)).trans (b.same (t+1) mark).symm)

private theorem singleton_run (h : Layout P bs) {t : Nat} (hs : Solo P t) :
    ∃ c ∈ bs, c.lo = t ∧ c.run.len = 1 := by
  obtain ⟨c,hc,lo,hi⟩ := h.cover t hs.1
  have g := h.good c hc
  have start : c.lo = t := by
    apply Classical.byContradiction
    intro ne
    exact hs.2.1 (g.inside (t-1) (by omega) (by omega))
  have stop : c.hi = t := by
    apply Classical.byContradiction
    intro ne
    exact hs.2.2 (g.inside (t+1) (by omega) (by omega))
  refine ⟨c,hc,start,?_⟩
  unfold Block.hi at stop
  have := g.len
  omega

theorem encode_iff (h : Layout P bs) (a b : State P)
    (ha : normal a = a.s) (hb : normal b = b.s) :
    encode a bs = encode b bs ↔ SameLabel a b := by
  rw [encode, encode, List.map_inj_left, same_iff ha hb]
  constructor
  · intro tags
    have eq := recover h a b ha hb tags
    refine ⟨eq, ?_⟩
    intro t bar
    obtain ⟨c,hc,rfl,one⟩ := singleton_run h bar.1
    have tests := (Prod.mk.inj (tags c hc)).2
    rw [test, test, ite_eq_left one, ite_eq_left one, decide_eq_decide, ← eq] at tests
    exact ⟨fun h' => (tests.mp ⟨bar,h'⟩).2, fun h' => (tests.mpr ⟨bar,h'⟩).2⟩
  · rintro ⟨eq,sides⟩ c _
    rw [tag, tag, ← eq]
    refine Prod.ext rfl ?_
    change test P a.s a.y c = test P a.s b.y c
    rw [test, test]
    split
    · exact decide_eq_decide.mpr (and_congr_right (sides c.lo))
    · rfl

end A403080.Reach.Fast
