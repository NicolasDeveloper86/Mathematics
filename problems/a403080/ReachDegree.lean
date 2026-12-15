import ReachCycleBase

/-!
Degree one on the original grid implies that a removed edge meets
exactly two distinct added edges. This argument uses all edges and
does not require a prescription or diagonal parity assumptions.
-/
namespace A403080.Reach

variable {n d t : Nat} {a b : Board n} {e f : Edge}

theorem has_loss (h : a ≠ b) : (∃ e, Only a b e) ∨ ∃ e, Only b a e := by
  apply Classical.byContradiction
  intro hne
  apply h
  apply Board.ext_across
  funext d
  have hn (z : Board n) : (z.across d).Nodup :=
    (z.across_order d).imp fun h => fun he => Nat.lt_irrefl _ (he ▸ h)
  apply List.Perm.eq_of_pairwise (fun x y _ _ hxy hyx =>
    False.elim (Nat.lt_asymm hxy hyx)) (a.across_order d) (b.across_order d)
  apply (List.perm_ext_iff_of_nodup (hn a) (hn b)).mpr
  intro p
  exact ⟨fun ha => Classical.byContradiction fun hb =>
           hne (.inl ⟨.inl (d,p),ha,hb⟩),
         fun hb => Classical.byContradiction fun ha =>
           hne (.inr ⟨.inl (d,p),hb,ha⟩)⟩

/-- Every endpoint on line d, paired with the edge incident there. -/
private def star (a : Board n) (d : Nat) : List (Nat × Edge) :=
  (((a.across (d-1)).map (fun p => (p.2, .inl (d-1,p))) ++
    (a.across d).map (fun p => (p.1, .inl (d,p)))) ++
    (a.along d).map (fun t => (t, .inr (d,t)))) ++
    (a.along d).map (fun t => (t+1, .inr (d,t)))

private theorem count_succ (l : List Nat) (t : Nat) :
    (l.map (fun x => x+1)).count (t+1) = l.count t := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.count_cons, ih]

private theorem degree (b : Board n) (ht : 0 < t) (hw : t ≤ width n d) :
    ((star b d).map Prod.fst).count t = 1 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have he := b.exactTiles d (u+1)
  rw [ite_eq_left ⟨ht,hw⟩,Nat.add_sub_cancel] at he
  simpa only [star, List.map_append, List.map_map, Function.comp_def, show (fun x : Nat => x) = id from rfl, List.map_id,
      List.count_append,count_succ,cutMarks] using he

private theorem star_in (he : present a e) (hv : touches e (d,t)) :
    (t,e) ∈ star a d := by
  simp only [star, List.mem_append, List.mem_map]
  rcases e with ⟨r,x,y⟩|⟨r,x⟩ <;>
    simp only [touches, Prod.mk.injEq] at hv <;> rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (.inl (.inr ⟨(t,y),he,rfl⟩))
  · exact .inl (.inl (.inl ⟨(x,t),he,rfl⟩))
  · exact .inl (.inr ⟨t,he,rfl⟩)
  · exact .inr ⟨x,he,rfl⟩

private theorem star_out (hd : 0 < d) (h : (t,e) ∈ star a d) :
    present a e ∧ touches e (d,t) := by
  simp only [star, List.mem_append, List.mem_map,Prod.mk.injEq] at h
  rcases h with ((⟨p,h,rfl,rfl⟩|⟨p,h,rfl,rfl⟩)|⟨u,h,rfl,rfl⟩)|⟨u,h,rfl,rfl⟩
  · exact ⟨h,Or.inr (Prod.ext (by dsimp; omega) rfl)⟩
  · exact ⟨h,Or.inl rfl⟩
  · exact ⟨h,Or.inl rfl⟩
  · exact ⟨h,Or.inr rfl⟩

private theorem unique_edge {l : List (Nat × Edge)} (h : (l.map Prod.fst).count t = 1)
    (he : (t,e) ∈ l) (hf : (t,f) ∈ l) : e = f := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq] at h
    by_cases hx : p.1 = t
    · rw [ite_eq_left hx] at h
      have ne (x : Edge) (hh : (t,x) ∈ p :: l) : (t,x) = p := by
        rcases List.mem_cons.mp hh with eq|hl
        · exact eq
        · have := List.count_pos_iff.mpr
            (show t ∈ l.map Prod.fst from List.mem_map.mpr ⟨(t,x),hl,rfl⟩)
          omega
      exact congrArg Prod.snd ((ne e he).trans (ne f hf).symm)
    · rw [ite_eq_right hx, Nat.add_zero] at h
      apply ih h
      · exact (List.mem_cons.mp he).resolve_left fun eq => hx (eq ▸ rfl)
      · exact (List.mem_cons.mp hf).resolve_left fun eq => hx (eq ▸ rfl)

private theorem on_board (he : present a e) (h : touches e (d,t)) :
    0 < d ∧ 0 < t ∧ t ≤ width n d := by
  rcases e with ⟨r,x,y⟩|⟨r,x⟩
  · have ha := a.across_bounds r (p:=(x,y)) he
    simp only [width] at ha ⊢
    simp only [touches, Prod.mk.injEq] at h
    omega
  · have ha := a.along_bounds r (t:=x) he
    unfold width at ha ⊢
    simp only [touches, Prod.mk.injEq] at h
    omega

private def firstV : Edge → Nat × Nat
  | .inl (d,t,_) => (d,t)
  | .inr v => v

private def lastV : Edge → Nat × Nat
  | .inl (d,_,u) => (d+1,u)
  | .inr (d,t) => (d,t+1)

private theorem ends_iff {v : Nat × Nat} : touches e v ↔ v = firstV e ∨ v = lastV e := by
  rcases e with ⟨r,x,y⟩|⟨r,x⟩ <;> rfl

private theorem both (h₁ : touches f (firstV e)) (h₂ : touches f (lastV e)) : e = f := by
  rcases e with ⟨r,x,y⟩|⟨r,x⟩ <;> rcases f with ⟨s,u,v⟩|⟨s,u⟩ <;>
    simp only [touches,firstV,lastV,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq] at h₁ h₂ ⊢ <;>
    omega

private theorem replacement {v : Nat × Nat} (h : Only a b e) (hv : touches e v) :
    ∃ f, Only b a f ∧ touches f v ∧ ∀ z, present b z → touches z v → z = f := by
  rcases v with ⟨d,t⟩
  obtain ⟨hd, ht, hw⟩ := on_board h.1 hv
  have hb := degree b ht hw
  have hp : t ∈ (star b d).map Prod.fst := List.count_pos_iff.mp (by omega)
  obtain ⟨⟨u,f⟩,hf,hu⟩ := List.mem_map.mp hp
  change u = t at hu
  subst u
  obtain ⟨hf₁,hf₂⟩ := star_out hd hf
  refine ⟨f,⟨hf₁,?_⟩,hf₂,fun z hz hz' => unique_edge hb (star_in hz hz') hf⟩
  intro ha
  have he := unique_edge (degree a ht hw) (star_in h.1 hv) (star_in ha hf₂)
  exact h.2 (he.symm ▸ hf₁)

/-- Two distinct edges replace the endpoints of any lost edge. They are
precisely its two neighbors in the symmetric difference. -/
theorem board_neighbors (a b : Board n) : Neighbors a b := by
  intro e h
  have h₁ : touches e (firstV e) := ends_iff.mpr (.inl rfl)
  have h₂ : touches e (lastV e) := ends_iff.mpr (.inr rfl)
  obtain ⟨f,hf,fa,fu⟩ := replacement h h₁
  obtain ⟨g,hg,ga,gu⟩ := replacement h h₂
  refine ⟨f,g,?_,hf,hg,⟨_,h₁,fa⟩,⟨_,h₂,ga⟩,?_⟩
  · rintro rfl
    have he := both fa ga
    exact h.2 (he.symm ▸ hf.1)
  · rintro z hz ⟨v,hv,hz'⟩
    rcases ends_iff.mp hv with rfl|rfl
    · exact Or.inl (fu _ hz.1 hz')
    · exact Or.inr (gu _ hz.1 hz')

end A403080.Reach
