import ReachIndex

/-! # Indexing all changed diagonal edges

The prescribed odd line and every unused separator have fixed tilings.
All remaining changed diagonal pairs have one index in the exceptional
block or in an ordinary block.
-/

namespace A403080.Reach

variable {n i k d t : Nat} {xs : List Nat} {b c : Board n}

private theorem separator (h : b.PrescribedMarks i xs) (hlo : 0 < d) (hhi : d < 4*n)
    (hd : d%4 = 0) (hne : d ≠ inactiveAt i) : cutMarks b.across d = [] := by
  unfold inactiveAt at hne
  have lo := b.singleton_load (d/2-1) (by omega) (h.2 _ (by omega) (by omega))
  have hi := b.singleton_load (d/2) (by omega) (h.2 _ (by omega) (by omega))
  rw [ite_eq_right (by omega), show 2*(d/2-1)+1 = d-1 by omega] at lo
  rw [ite_eq_left (by omega), show 2*(d/2) = d by omega] at hi
  simp [cutMarks, lo.2, hi.1]

private theorem changed_bounds (h : ¬ (t ∈ b.along d ↔ t ∈ c.along d)) :
    0 < t ∧ t < width n d ∧ 0 < d ∧ d < 4*n := by
  have bh : 0 < t ∧ t < width n d := by
    by_cases hb : t ∈ b.along d
    · exact (b.exactTiles d).edge_bounds hb
    · have hc : t ∈ c.along d := by
        apply Classical.byContradiction
        intro hnc
        exact h (iff_of_false hb hnc)
      exact (c.exactTiles d).edge_bounds hc
  unfold width at *
  omega

private theorem changed_lines (hb : b.PrescribedMarks i xs) (hc : c.PrescribedMarks i xs)
    (h : ¬ (t ∈ b.along d ↔ t ∈ c.along d)) :
    d ≠ 2*i+1 ∧ (d%4 = 0 → d = inactiveAt i) := by
  have fixed : b.along d = c.along d → False := by
    intro e
    exact h (by rw [e])
  obtain ⟨_,_,hlo,hhi⟩ := changed_bounds h
  constructor
  · intro eq
    subst d
    have ha := b.exact_marks (2*i+1)
    have hg := c.exact_marks (2*i+1)
    rw [hb.1] at ha
    rw [hc.1] at hg
    exact fixed (ha.unique hg (b.along_order _) (c.along_order _))
  · intro hd
    apply Classical.byContradiction
    intro hne
    have ha := b.exactTiles d
    have hg := c.exactTiles d
    rw [separator hb hlo hhi hd hne] at ha
    rw [separator hc hlo hhi hd hne] at hg
    exact fixed (ha.unique hg (b.along_order _) (c.along_order _))

private def lineOf (n i : Nat) : Addr → Along
  | .inl (.e t) => (activeAt i, t-off (grows n i))
  | .inl (.f t) => (inactiveAt i, t-off (!grows n i))
  | .inl (.u t) => (oppositeAt i, t)
  | .inr (k, .e t) => (activeAt (shortIndex n k), t)
  | .inr (k, .f t) => (2*shortIndex n k+1, t)
  | .inr (k, .u t) => (oppositeAt (shortIndex n k), t)
  | _ => (0,0)

private def address (n i : Nat) (p : Along) : Addr :=
  let d := p.1
  let t := p.2
  let k := d/4
  if d = inactiveAt i then .inl (.f (t+off (!grows n i)))
  else if k = i/2 then
    if d = activeAt i then .inl (.e (t+off (grows n i)))
    else .inl (.u t)
  else if d = 4*k+2 then .inr (k,.e t)
  else if d = 2*shortIndex n k+1 then .inr (k,.f t)
  else .inr (k,.u t)

private theorem opposite_info (i : Nat) :
    oppositeAt i % 4 ≠ 0 ∧ oppositeAt i / 4 = i/2 ∧
    oppositeAt i ≠ activeAt i ∧ oppositeAt i ≠ 2*i+1 := by
  unfold oppositeAt activeAt
  split <;> omega

private theorem read_diag (z : Addr) (h : used i xs b c z ∧ ¬ isX (tok z)) :
    changed (hasD b) (hasD c) (lineOf n i z) ∧ address n i (lineOf n i z) = z := by
  rcases z with w | ⟨k,w⟩
  · cases w with
    | x t side | y side => exact False.elim (h.2 trivial)
    | e t =>
      refine ⟨h.1, ?_⟩
      have ht := (changed_bounds (b:=b) (c:=c) (d:=activeAt i)
        (t:=t-off (grows n i)) h.1).1
      simp only [address, lineOf, activeAt, inactiveAt]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_true,
        Nat.sub_add_cancel (by omega)]
    | f t =>
      refine ⟨h.1, ?_⟩
      have ht := (changed_bounds (b:=b) (c:=c) (d:=inactiveAt i)
        (t:=t-off (!grows n i)) h.1).1
      simp only [address, lineOf, ite_true]
      rw [Nat.sub_add_cancel (by omega)]
    | u t =>
      refine ⟨h.1, ?_⟩
      obtain ⟨hm, he, hn, _⟩ := opposite_info i
      have neq : oppositeAt i ≠ inactiveAt i := by unfold inactiveAt; omega
      simp only [address, lineOf, neq, ite_false, he, ite_true, hn]
  · obtain ⟨⟨hk, hn, hw⟩, hd⟩ := h
    obtain ⟨_,he,_,_,ha,_⟩ := shortIndex_geometry hk
    cases w with
    | x t side | y side => exact False.elim (hd trivial)
    | e t =>
      refine ⟨hw, ?_⟩
      simp only [address, lineOf, ha, show (4*k+2)/4 = k by omega,
        show 4*k+2 ≠ inactiveAt i by unfold inactiveAt; omega, hn, ite_false, ite_true]
    | f t =>
      refine ⟨hw, ?_⟩
      have hv : (2*shortIndex n k+1)/4 = k := by omega
      have hi : 2*shortIndex n k+1 ≠ inactiveAt i := by unfold inactiveAt; omega
      have ho : 2*shortIndex n k+1 ≠ 4*k+2 := by omega
      simp only [address, lineOf, hv, hi, hn, ho, ite_false, ite_true]
    | u t =>
      refine ⟨hw, ?_⟩
      obtain ⟨hm, hv, ho, hl⟩ := opposite_info (shortIndex n k)
      have hi : oppositeAt (shortIndex n k) ≠ inactiveAt i := by unfold inactiveAt; omega
      rw [ha] at ho
      simp only [address, lineOf, hv, hi, hn, ho, he, hl, ite_false]

private theorem triple_lines (j : Nat) (hk : d/4 = j/2) (hm : d%4 ≠ 0) :
    d = 2*j+1 ∨ d = activeAt j ∨ d = oppositeAt j := by
  unfold activeAt oppositeAt
  split <;> omega

private theorem onto_diag (hb : b.PrescribedMarks i xs) (hc : c.PrescribedMarks i xs)
    (p : Along) (h : changed (hasD b) (hasD c) p) :
    ∃ z, (used i xs b c z ∧ ¬ isX (tok z)) ∧ lineOf n i z = p := by
  rcases p with ⟨d,t⟩
  change ¬ (t ∈ b.along d ↔ t ∈ c.along d) at h
  obtain ⟨hX,hsep⟩ := changed_lines hb hc h
  by_cases hm : d%4 = 0
  · have he := hsep hm
    subst d
    refine ⟨.inl (.f (t+off (!grows n i))), ⟨?_, by simp [isX,tok]⟩, ?_⟩
    · simpa only [used, localEdges, Nat.add_sub_cancel] using h
    · simp only [lineOf, Nat.add_sub_cancel]
  by_cases hk : d/4 = i/2
  · rcases triple_lines i hk hm with he|he|he
    · contradiction
    · subst d
      refine ⟨.inl (.e (t+off (grows n i))), ⟨?_, by simp [isX,tok]⟩, ?_⟩
      · simpa only [used, localEdges, Nat.add_sub_cancel] using h
      · simp only [lineOf, Nat.add_sub_cancel]
    · subst d
      exact ⟨.inl (.u t), ⟨h, by simp [isX,tok]⟩, rfl⟩
  have hd := (changed_bounds h).2.2.2
  generalize he : d/4 = k at hk
  have hlo : k < n := by omega
  have eq := (shortIndex_geometry hlo).2.1
  rcases triple_lines (shortIndex n k) (he.trans eq.symm) hm with hq|hq|hq
  · subst d
    exact ⟨.inr (k,.f t), ⟨⟨hlo,hk,h⟩, by simp [isX,tok]⟩, rfl⟩
  · subst d
    exact ⟨.inr (k,.e t), ⟨⟨hlo,hk,h⟩, by simp [isX,tok]⟩, rfl⟩
  · subst d
    exact ⟨.inr (k,.u t), ⟨⟨hlo,hk,h⟩, by simp [isX,tok]⟩, rfl⟩

/-- On the support of the changed diagonal tokens, the raw edge address
is a bijection onto the symmetric difference of the along-line edges. -/
theorem diagonal_index (_hi : i < 2*n) (hb : b.PrescribedMarks i xs)
    (hc : c.PrescribedMarks i xs) :
    ∃ f : Addr → Along, Indexes (fun t => used i xs b c t ∧ ¬ isX (tok t))
      (changed (hasD b) (hasD c)) f := by
  refine ⟨lineOf n i, fun z hz => (read_diag z hz).1, ?_, onto_diag hb hc⟩
  intro z w hz hw he
  exact (read_diag z hz).2.symm.trans
    ((congrArg (address n i) he).trans (read_diag w hw).2)

end A403080.Reach
