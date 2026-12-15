import ReachCycleBase

/-!
The two colors of the symmetric difference are the edges belonging to
just the first or just the second board. Each changed edge has exactly
two neighbors of the opposite color. With a budget of six edges this
forces a single alternating cycle, of length four or six.
-/
namespace A403080.Reach

variable {n : Nat} {a b : Board n} {e f g i j k : Edge}

private theorem sides {u : Edge} (h : changed (present a) (present b) u) :
    Only a b u ∨ Only b a u := by
  unfold changed at h
  unfold Only
  by_cases hx : present a u
  · exact .inl ⟨hx,fun hy => h (iff_of_true hx hy)⟩
  · exact .inr ⟨Classical.byContradiction fun hy => h (iff_of_false hx hy),hx⟩

private theorem Only.changedL (h : Only a b e) : changed (present a) (present b) e :=
  fun he => h.2 (he.mp h.1)

private theorem Only.changedR (h : Only a b e) : changed (present b) (present a) e :=
  fun he => h.2 (he.mpr h.1)

private theorem Flip.rev (h : Flip a b) : Flip b a := by
  obtain ⟨hne,l,hl,hm⟩ := h
  exact ⟨Ne.symm hne,l,hl,fun u hu => hm u (fun hz => hu hz.symm)⟩

private theorem next_edge (ha : Neighbors a b)
    (he : Only a b e) (hf : Only b a f) (hef : Meet e f) :
    ∃ g, Only b a g ∧ Meet e g ∧ g ≠ f := by
  obtain ⟨u,v,hne,hu,hv,heu,hev,all⟩ := ha e he
  rcases all f hf hef with rfl | rfl
  · exact ⟨v,hv,hev,hne.symm⟩
  · exact ⟨u,hu,heu,hne⟩

private theorem two_neighbors (ha : Neighbors a b)
    (he : Only a b e) (hf : Only b a f) (hg : Only b a g)
    (hef : Meet e f) (heg : Meet e g) (hne : f ≠ g)
    (hj : Only b a j) (hej : Meet e j) : j = f ∨ j = g := by
  obtain ⟨u,v,_,_,_,_,_,all⟩ := ha e he
  have h₁ := all f hf hef
  have h₂ := all g hg heg
  have h₃ := all j hj hej
  grind

private theorem size_bound (h : Flip a b) (l : List Edge) (hn : l.Nodup)
    (hd : ∀ x ∈ l, changed (present a) (present b) x) : l.length ≤ 6 := by
  obtain ⟨r,hr,hm⟩ := h.2
  have hsub : l ⊆ r := fun {x} hx => hm x (hd x hx)
  exact Nat.le_trans (hn.length_le_of_subset hsub) hr

/-- A fifth changed edge outside a closed four-cycle would have to
bring two fresh neighbors and exceed the budget. -/
private theorem square_side (ha : Neighbors a b) (hb : Neighbors b a)
    (h : Flip a b) (he : Only a b e) (hi : Only a b i) (hf : Only b a f)
    (hg : Only b a g) (hei : e ≠ i) (hfg : f ≠ g)
    (hef : Meet e f) (hif : Meet i f) (heg : Meet e g) (hig : Meet i g)
    {x : Edge} (hx : Only a b x) : x = e ∨ x = i := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨y,z,hyz,hy,hz,hxy,hxz,_⟩ := ha x hx
  have fresh {w : Edge} (hw : Only b a w) (hxw : Meet x w) : w ≠ f ∧ w ≠ g := by
    constructor
    · rintro rfl
      exact bad (two_neighbors hb hw he hi hef.symm hif.symm hei hx hxw.symm)
    · rintro rfl
      exact bad (two_neighbors hb hw he hi heg.symm hig.symm hei hx hxw.symm)
  have hy' := fresh hy hxy
  have hz' := fresh hz hxz
  have hn : [e,i,x,f,g,y,z].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind (splits := 24) [Only]
  have hs := size_bound h _ hn (by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨he.changedL,hi.changedL,hx.changedL,hf.changedR,hg.changedR,hy.changedR,hz.changedR⟩)
  exact Nat.not_succ_le_self 6 hs

private theorem complete_six (h : Flip a b) (l : List Edge) (hl : l.length = 6)
    (hn : l.Nodup) (hd : ∀ x ∈ l, changed (present a) (present b) x) : Exactly a b l := by
  refine ⟨hn, fun x => ⟨?_,hd x⟩⟩
  intro hx
  apply Classical.byContradiction
  intro bad
  have hs := size_bound h (x :: l) (List.nodup_cons.mpr ⟨bad,hn⟩)
    (List.forall_mem_cons.mpr ⟨hx,hd⟩)
  rw [List.length_cons,hl] at hs
  exact Nat.not_succ_le_self 6 hs

private theorem only_ne (he : Only a b e) : a ≠ b := by
  intro eq
  subst b
  exact he.2 he.1

/-- For two edge sets with two opposite-color neighbors per changed
edge, the six-edge bound is equivalent to the stated cycle definition. -/
theorem cycle_iff (ha : Neighbors a b) (hb : Neighbors b a)
    (hex : a ≠ b → (∃ e, Only a b e) ∨ ∃ e, Only b a e) : Flip a b ↔ CycleFlip a b := by
  constructor
  · intro h
    have start : ∃ e, Only a b e := by
      rcases hex h.1 with hs | ⟨f,hf⟩
      · exact hs
      · obtain ⟨e,_,_,he,_⟩ := hb f hf
        exact ⟨e,he⟩
    obtain ⟨e,he⟩ := start
    obtain ⟨f,g,hfg,hf,hg,hef,heg,_⟩ := ha e he
    obtain ⟨i,hi,hfi,hie⟩ := next_edge hb hf he hef.symm
    by_cases hig : Meet i g
    · left
      refine ⟨e,f,i,g,?_,he,hf,hi,hg,hef,hfi,hig,heg.symm⟩
      constructor
      · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
        grind [Only]
      · intro x
        constructor
        · intro hx
          rcases sides hx with hx | hx
          · rcases square_side ha hb h he hi hf hg hie.symm hfg hef hfi.symm heg hig hx
              with rfl | rfl <;> simp
          · rcases square_side hb ha h.rev hf hg he hi hfg hie.symm hef.symm heg.symm
              hfi hig.symm hx with rfl | rfl <;> simp
        · simp only [List.mem_cons,List.not_mem_nil,or_false]
          rintro (rfl | rfl | rfl | rfl)
          · exact he.changedL
          · exact hf.changedR
          · exact hi.changedL
          · exact hg.changedR
    · right
      obtain ⟨j,hj,hij,hjf⟩ := next_edge ha hi hf hfi.symm
      obtain ⟨k,hk,hgk,hke⟩ := next_edge hb hg he heg.symm
      have hjg : j ≠ g := by rintro rfl; contradiction
      have hki : k ≠ i := by rintro rfl; exact hig hgk.symm
      have hn : [e,f,i,j,k,g].Nodup := by
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
        grind (splits := 20) [Only]
      have hall := complete_six h _ rfl hn (by
        simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
        exact ⟨he.changedL,hf.changedR,hi.changedL,hj.changedR,hk.changedL,hg.changedR⟩)
      obtain ⟨z,hz,hjz,hzi⟩ := next_edge hb hj hi hij.symm
      have hze : z ≠ e := by
        rintro rfl
        exact (two_neighbors ha he hf hg hef heg hfg hj hjz.symm).elim hjf hjg
      have hzk : z = k := by
        have hz' := (hall.2 z).mp hz.changedL
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz'
        grind [Only]
      subst z
      exact ⟨e,f,i,j,k,g,hall,he,hf,hi,hj,hk,hg,hef,hfi,hij,hjz,hgk.symm,heg.symm⟩
  · rintro (⟨e,f,i,g,h,he,_⟩ | ⟨e,f,i,j,k,g,h,he,_⟩)
    · exact ⟨only_ne he,[e,f,i,g],by simp,fun x hx => (h.2 x).mp hx⟩
    · exact ⟨only_ne he,[e,f,i,j,k,g],by simp,fun x hx => (h.2 x).mp hx⟩

end A403080.Reach
