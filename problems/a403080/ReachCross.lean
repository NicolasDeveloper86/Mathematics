import ReachIndex

/-!
An actual crossing is indexed by the odd line of its source and, on
the prescribed line only, the source position. On any other odd line
there is exactly one crossing. The second coordinate there is zero.
-/
namespace A403080.Reach

def oddPosition (e : Across) : Nat := if e.1%2=0 then e.2.2 else e.2.1

def xKey (i : Nat) (e : Across) : Nat × Nat :=
  (e.1/2, if e.1/2 = i then oddPosition e else 0)

def xAddr (n i : Nat) (z : Nat × Nat) (s : Bool) : Addr :=
  if z.1 = i then .inl (.x z.2 s)
  else if z.1/2 = i/2 then .inl (.y s)
  else if z.1 = shortIndex n (z.1/2) then .inr (z.1/2, .x 0 s)
  else .inr (z.1/2, .y s)

variable {n i j k t : Nat} {xs : List Nat} {b c : Board n} {e f : Across}

theorem xKey_bounds (h : hasX b e) :
    (xKey i e).1 < 2*n ∧ ((xKey i e).1 ≠ i → (xKey i e).2 = 0) := by
  have h₁ := b.across_bounds _ h
  simp only [width] at h₁
  simp only [xKey]
  exact ⟨by omega, fun hn => ite_eq_right hn⟩

private theorem source_iff (hj : e.1/2 = j) :
    hasX b e ∧ oddPosition e = t ↔
    (∃ u, e = (2*j,u,t) ∧ (u,t) ∈ b.across (2*j)) ∨
    (∃ u, e = (2*j+1,t,u) ∧ (t,u) ∈ b.across (2*j+1)) := by
  constructor
  · rintro ⟨h, rfl⟩
    by_cases he : e.1%2 = 0
    · left
      refine ⟨e.2.1,?_⟩
      rw [show 2*j = e.1 by omega, oddPosition, ite_eq_left he]
      exact ⟨rfl, h⟩
    · right
      refine ⟨e.2.2,?_⟩
      rw [show 2*j+1 = e.1 by omega, oddPosition, ite_eq_right he]
      exact ⟨rfl, h⟩
  · rintro (⟨u, rfl, h⟩ | ⟨u, rfl, h⟩)
    · exact ⟨h, ite_eq_left (show (2*j)%2 = 0 by omega)⟩
    · exact ⟨h, ite_eq_right (show (2*j+1)%2 ≠ 0 by omega)⟩

private theorem source_mem :
    t ∈ b.marks (2*j+1) ↔ ∃ e, hasX b e ∧ e.1/2 = j ∧ oddPosition e = t := by
  rw [(b.marks_perm _).mem_iff, cutMarks, Nat.add_sub_cancel, List.mem_append,
    List.mem_map, List.mem_map]
  constructor
  · rintro (⟨⟨u,t⟩,h,rfl⟩|⟨⟨t,u⟩,h,rfl⟩)
    · exact ⟨(2*j,u,t),h, show 2*j/2 = j by omega, ite_eq_left (show (2*j)%2=0 by omega)⟩
    · exact ⟨(2*j+1,t,u),h, show (2*j+1)/2 = j by omega, ite_eq_right (show (2*j+1)%2≠0 by omega)⟩
  · rintro ⟨e,h,hj,ht⟩
    rcases (source_iff hj).mp ⟨h,ht⟩ with ⟨u,_,hu⟩|⟨u,_,hu⟩
    · exact Or.inl ⟨(u,t),hu,rfl⟩
    · exact Or.inr ⟨(t,u),hu,rfl⟩

private theorem source_inj (he : hasX b e) (hf : hasX b f)
    (hj : e.1/2 = j) (hk : f.1/2 = j) (ht : oddPosition e = oddPosition f) :
    e = f := by
  have hn := (b.marks_perm (2*j+1)).nodup (b.marks_nodup _)
  rw [cutMarks, Nat.add_sub_cancel] at hn
  obtain ⟨hn₁,hn₂,hd⟩ := List.nodup_append.mp hn
  have hx (x y z : Nat) (a : (x,z) ∈ b.across (2*j)) (g : (y,z) ∈ b.across (2*j)) : x = y := by
    apply zip_unique (xs := b.hi (2*j)) (us := b.lo (2*j)) (t := z) hn₁
    · rw [b.hi_zip_lo]
      exact List.mem_map.mpr ⟨(x,z),a,rfl⟩
    · rw [b.hi_zip_lo]
      exact List.mem_map.mpr ⟨(y,z),g,rfl⟩
  have hy (x y z : Nat) (a : (z,x) ∈ b.across (2*j+1)) (g : (z,y) ∈ b.across (2*j+1)) : x = y := by
    apply zip_unique (xs := b.lo (2*j+1)) (us := b.hi (2*j+1)) (t := z) hn₂
    · rw [b.lo_zip_hi]; exact a
    · rw [b.lo_zip_hi]; exact g
  have hz (x y z : Nat) (a : (x,z) ∈ b.across (2*j)) (g : (z,y) ∈ b.across (2*j+1)) : False :=
    hd z (List.mem_map.mpr ⟨(x,z),a,rfl⟩) z (List.mem_map.mpr ⟨(z,y),g,rfl⟩) rfl
  rcases (source_iff hj).mp ⟨he,ht⟩ with ⟨x,ex,a⟩|⟨x,ex,a⟩ <;>
    rcases (source_iff hk).mp ⟨hf,rfl⟩ with ⟨y,ey,g⟩|⟨y,ey,g⟩
  · exact ex.trans ((congrArg (fun w => (2*j,w,oddPosition f)) (hx x y _ a g)).trans ey.symm)
  · exact False.elim (hz x y _ a g)
  · exact False.elim (hz y x _ g a)
  · exact ex.trans ((congrArg (fun w => (2*j+1,oddPosition f,w)) (hy x y _ a g)).trans ey.symm)

private theorem singleton_pos (hb : b.PrescribedMarks i xs)
    (he : hasX b e) (hj : e.1/2 = j) (hn : j ≠ i) :
    b.marks (2*j+1) = [oddPosition e] := by
  have hu : j < 2*n := hj ▸ (xKey_bounds (i:=i) he).1
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp (hb.2 j hu hn)
  have hm : oddPosition e ∈ b.marks (2*j+1) := source_mem.mpr ⟨e,he,hj,rfl⟩
  rw [ht, List.mem_singleton] at hm
  rw [ht, hm]

theorem xKey_inj (hb : b.PrescribedMarks i xs) (he : hasX b e) (hf : hasX b f)
    (hk : xKey i e = xKey i f) : e = f := by
  have hj : e.1/2 = f.1/2 := congrArg Prod.fst hk
  apply source_inj he hf hj rfl
  by_cases h : f.1/2 = i
  · simpa [xKey,hj,h] using congrArg Prod.snd hk
  · exact List.singleton_inj.mp ((singleton_pos hb he hj h).symm.trans (singleton_pos hb hf rfl h))


theorem xKey_realize (_hi : i < 2*n) (hb : b.PrescribedMarks i xs)
    (_hc : c.PrescribedMarks i xs) {z : Nat × Nat} (hz : z.1 < 2*n)
    (hn : z.1 ≠ i → z.2 = 0) {s : Bool} (hu : used i xs b c (xAddr n i z s)) :
    ∃ e, hasX b e ∧ xKey i e = z := by
  obtain ⟨j,t⟩ := z
  change j < 2*n at hz
  by_cases hj : j = i
  · subst j
    simp only [xAddr, ite_true, used, localEdges] at hu
    have hm : t ∈ b.marks (2*i+1) := by rw [hb.1]; exact hu.1
    obtain ⟨e,h,he,ht⟩ := source_mem.mp hm
    exact ⟨e,h,by simp [xKey, he, ht]⟩
  · obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (hb.2 j hz hj)
    have hm : a ∈ b.marks (2*j+1) := by rw [ha]; simp
    obtain ⟨e,h,he,_⟩ := source_mem.mp hm
    have ht : t = 0 := hn hj
    exact ⟨e,h,by simp [xKey, he, hj, ht]⟩

private theorem swap_mem {u : Nat} {l : List (Nat × Nat)} :
    (t,u) ∈ l.map Prod.swap ↔ (u,t) ∈ l := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩, hm, h⟩ := List.mem_map.mp h
    simp only [Prod.swap, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    exact hm
  · intro h
    exact List.mem_map.mpr ⟨(u,t),h,rfl⟩

private theorem common_iff :
    commonX (b.extract i) (c.extract i) t ↔
    (∃ u, (u,t) ∈ b.across (2*i) ∧ (u,t) ∈ c.across (2*i)) ∨
    (∃ u, (t,u) ∈ b.across (2*i+1) ∧ (t,u) ∈ c.across (2*i+1)) := by
  by_cases h : i%2 = 0
  · simp only [commonX, shared, Board.extract, h, ite_true, Board.lo_zip_hi,
      Board.hi_zip_lo, swap_mem]
    exact or_comm
  · simp only [commonX, shared, Board.extract, h, ite_false, Board.lo_zip_hi,
      Board.hi_zip_lo, swap_mem]

private theorem occupied (he : hasX b e) (hi : e.1/2 = i) :
    commonX (b.extract i) (c.extract i) (oddPosition e) ↔ hasX c e := by
  rw [common_iff]
  constructor
  · rintro (⟨u,hu,hv⟩ | ⟨u,hu,hv⟩)
    · have hh : e = (2*i,u,oddPosition e) := by
        apply source_inj he (show hasX b (2*i,u,oddPosition e) from hu) hi
          (show 2*i/2 = i by omega)
        exact (ite_eq_left (show (2*i)%2=0 by omega)).symm
      exact hh.symm ▸ (show hasX c (2*i,u,oddPosition e) from hv)
    · have hh : e = (2*i+1,oddPosition e,u) := by
        apply source_inj he (show hasX b (2*i+1,oddPosition e,u) from hu) hi
          (show (2*i+1)/2 = i by omega)
        exact (ite_eq_right (show (2*i+1)%2≠0 by omega)).symm
      exact hh.symm ▸ (show hasX c (2*i+1,oddPosition e,u) from hv)
  · intro hc
    rcases (source_iff hi).mp ⟨he,rfl⟩ with ⟨u,h,hu⟩|⟨u,h,hu⟩
    · left
      exact ⟨u,hu,show hasX c (2*i,u,oddPosition e) from h ▸ hc⟩
    · right
      exact ⟨u,hu,show hasX c (2*i+1,oddPosition e,u) from h ▸ hc⟩


private def oppEdge (n m y : Nat) : Across :=
  if m%2 = 0 then (2*m+2,y,far (growth n m) y)
  else (2*m-1,far (growth n m) y,y)

private theorem opposite_slot {m : Nat} (hm : m < 2*n)
    (hop : (b.marks (oppositeAt m)).length = 1) :
    hasX b (oppEdge n m (b.extract m).2.1.2) := by
  have he := (b.opposite_data m hm hop).2.2.2.2
  rw [mate_eq_far hm hop] at he
  unfold oppEdge hasX
  split <;> rename_i hc
  · rw [ite_eq_left hc] at he
    simp [he.1]
  · rw [ite_eq_right hc] at he
    simp [he.1]

/-- Every singleton crossing is completely determined by its slot on
the shared active line, read from the other odd neighbor. -/
private theorem singleton_slot {m : Nat} (hb : b.PrescribedMarks i xs)
    (hc : c.PrescribedMarks i xs) (he : hasX b e) (hj : e.1/2 ≠ i)
    (hm : e.1/2 ≠ m) (hk : e.1/2/2 = m/2) :
    (b.extract m).2.1.2 = (c.extract m).2.1.2 ↔ hasX c e := by
  have hj' : e.1/2 < 2*n := (xKey_bounds (i:=i) he).1
  have hm' : m < 2*n := by omega
  have hline : oppositeAt m = 2*(e.1/2)+1 := by
    unfold oppositeAt
    split <;> omega
  have agree (z : Board n) (hz : z.PrescribedMarks i xs) :
      hasX z (oppEdge n m (z.extract m).2.1.2) := by
    apply opposite_slot hm'
    rw [hline]
    exact hz.2 _ hj' hj
  have key (y : Nat) : xKey i e = xKey i (oppEdge n m y) := by
    have hj'' : (oppEdge n m y).1/2 = e.1/2 := by
      unfold oppEdge
      split <;> dsimp only <;> omega
    simp only [xKey, hj'', hj, ite_false]
  have he' := xKey_inj hb he (agree b hb) (key _)
  constructor
  · intro hh
    rw [he',hh]
    exact agree c hc
  · intro hf
    have hf' := xKey_inj hc hf (agree c hc) (key _)
    have heq := he'.symm.trans hf'
    unfold oppEdge at heq
    split at heq
    · exact congrArg (fun q : Across => q.2.1) heq
    · exact congrArg (fun q : Across => q.2.2) heq

private theorem partner_slot {m : Nat} (hj : j ≠ m) (hk : j/2 = m/2) :
    (b.extract j).2.1.1.headD 0 = (b.extract m).2.1.2 := by
  unfold Board.extract
  by_cases hm : m%2=0
  · rw [ite_eq_left hm, ite_eq_right (show j%2 ≠ 0 by omega), show 2*j = 2*m+2 by omega]
  · rw [ite_eq_right hm, ite_eq_left (show j%2=0 by omega), show 2*j+1 = 2*m-1 by omega]

/-- A crossing from the old matching gives a changed token precisely
when the new matching does not contain that same edge. -/
theorem xKey_used (_hi : i < 2*n) (hb : b.PrescribedMarks i xs)
    (hc : c.PrescribedMarks i xs) (he : hasX b e) (s : Bool) :
    used i xs b c (xAddr n i (xKey i e) s) ↔ ¬ hasX c e := by
  have hj : e.1/2 < 2*n := (xKey_bounds (i:=i) he).1
  by_cases hx : e.1/2 = i
  · have hm : oddPosition e ∈ xs := by
      rw [← hb.1]
      exact source_mem.mpr ⟨e,he,hx,rfl⟩
    simp only [xAddr,xKey,hx,ite_true,used,localEdges,hm,true_and,occupied he hx]
  simp only [xAddr,xKey,hx,ite_false]
  by_cases hk : e.1/2/2 = i/2
  · rw [ite_eq_left hk]
    exact not_congr (singleton_slot hb hc he hx hx hk)
  rw [ite_eq_right hk]
  have hnk : e.1/2/2 < n := by omega
  have hp := (shortIndex_geometry hnk).2.1
  by_cases hs : e.1/2 = shortIndex n (e.1/2/2)
  · rw [ite_eq_left hs]
    simp only [used, outsideEdges, hnk, hk, ne_eq, not_false_eq_true, true_and]
    let m := if e.1/2%2 = 0 then e.1/2+1 else e.1/2-1
    have hm : e.1/2 ≠ m := by unfold m; split <;> omega
    have hm' : e.1/2/2 = m/2 := by unfold m; split <;> omega
    rw [← hs, partner_slot hm hm', partner_slot hm hm']
    exact not_congr (singleton_slot hb hc he hx hm hm')
  · rw [ite_eq_right hs]
    simp only [used, outsideEdges, hnk, hk, ne_eq, not_false_eq_true, true_and]
    exact not_congr (singleton_slot hb hc he hx hs hp.symm)

end A403080.Reach
