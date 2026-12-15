import ReachCross

/-!
A changed crossing belongs to a unique odd line. Use its position as
an additional key on the prescribed line. Each other odd line carries
only one crossing. The Boolean distinguishes the old and the new edge.
-/
namespace A403080.Reach

private abbrev CrossSite := (Nat × Nat) × Bool

/-- Crossings removed from b use true, crossings added in c use false. -/
private def oldEdge (b : Board n) (e : Across) : Bool := decide (e.2 ∈ b.across e.1)

private def other (j : Nat) := if j%2 = 0 then j+1 else j-1

private theorem other_pair (j : Nat) : other j / 2 = j / 2 ∧ other j ≠ j := by
  unfold other
  split <;> omega

private theorem other_unique {j k : Nat} (he : j/2 = k/2) (hn : j ≠ k) : other k = j := by
  unfold other
  split <;> omega

private def encodeCross (n i : Nat) (w : CrossSite) : Addr :=
  xAddr n i w.1 w.2

private def decodeCross (n i : Nat) : Addr → CrossSite
  | .inl (.x t s) => ((i,t),s)
  | .inl (.y s) => ((other i,0),s)
  | .inr (k,.x _ s) => ((shortIndex n k,0),s)
  | .inr (k,.y s) => ((other (shortIndex n k),0),s)
  | _ => ((0,0),false)

variable {n i j k t : Nat} {xs : List Nat} {b c : Board n} {s : Bool}

private theorem decode_encode (hn : j < 2*n) (ht : j ≠ i → t = 0) (s : Bool) :
    decodeCross n i (encodeCross n i ((j,t),s)) = ((j,t),s) := by
  dsimp only [encodeCross, xAddr]
  by_cases he : j = i
  · subst j
    simp [decodeCross]
  have hz := ht he
  subst t
  rw [ite_eq_right he]
  by_cases hh : j/2 = i/2
  · rw [ite_eq_left hh]
    simp [decodeCross, other_unique hh he]
  rw [ite_eq_right hh]
  have hk := (shortIndex_geometry (n := n) (k := j/2) (by omega)).2.1
  by_cases hj : j = shortIndex n (j/2)
  · rw [ite_eq_left hj]
    exact Prod.ext (Prod.ext hj.symm rfl) rfl
  rw [ite_eq_right hj]
  exact Prod.ext (Prod.ext (other_unique hk.symm hj) rfl) rfl

private theorem encode_decode {z : Addr}
    (hu : used i xs b c z ∧ isX (tok z)) :
    encodeCross n i (decodeCross n i z) = z := by
  rcases z with z | ⟨k,z⟩
  · cases z with
    | x t s => simp [decodeCross, encodeCross, xAddr]
    | y s => simp [decodeCross, encodeCross, xAddr, (other_pair i).1, (other_pair i).2]
    | _ => exact False.elim hu.2
  · obtain ⟨⟨hk,hn,hd⟩,hz⟩ := hu
    have he := (shortIndex_geometry hk).2.1
    have hh := other_pair (shortIndex n k)
    have h₁ : shortIndex n k ≠ i := by omega
    have h₂ : other (shortIndex n k) ≠ i := by omega
    cases z with
    | x t s =>
      have ht : t = 0 := hd.1
      simp [decodeCross, encodeCross, xAddr, ht, h₁, he, hn]
    | y s =>
      simp [decodeCross, encodeCross, xAddr, hh.1, hh.2, h₂, he, hn]
    | _ => exact False.elim hz

private theorem decode_bounds {z : Addr}
    (hi : i < 2*n) (hu : used i xs b c z ∧ isX (tok z)) :
    (decodeCross n i z).1.1 < 2*n ∧ ((decodeCross n i z).1.1 ≠ i → (decodeCross n i z).1.2 = 0) := by
  rcases z with z | ⟨k,z⟩
  · cases z with
    | x t s => exact ⟨hi,fun h => False.elim (h rfl)⟩
    | y s =>
      have he := (other_pair i).1
      exact ⟨show other i < 2*n by omega, fun _ => rfl⟩
    | _ => exact False.elim hu.2
  · have hk : k < n := hu.1.1
    have he := (shortIndex_geometry hk).2.1
    cases z with
    | x t s => exact ⟨(shortIndex_geometry hk).1,fun _ => rfl⟩
    | y s =>
      have hh := (other_pair (shortIndex n k)).1
      exact ⟨show other (shortIndex n k) < 2*n by omega, fun _ => rfl⟩
    | _ => exact False.elim hu.2

private theorem enc_cross (n i : Nat) (w : CrossSite) :
    isX (tok (encodeCross n i w)) := by
  dsimp only [encodeCross, xAddr]
  split
  · exact True.intro
  split
  · exact True.intro
  split <;> exact True.intro

private theorem common_symm {a b : Placement} (hc : commonX a b t) : commonX b a t := by
  rcases hc with ⟨v,h,k⟩ | ⟨v,h,k⟩
  · exact .inl ⟨v,k,h⟩
  · exact .inr ⟨v,k,h⟩

private theorem used_symm {z : Addr} (h : used i xs b c z) : used i xs c b z := by
  rcases z with z | ⟨k,z⟩
  · cases z with
    | x => exact ⟨h.1, fun he => h.2 (common_symm he)⟩
    | y => exact Ne.symm h
    | e | f | u => exact fun he => h he.symm
  · obtain ⟨hk, hn, hz⟩ := h
    refine ⟨hk,hn,?_⟩
    cases z with
    | x => exact ⟨hz.1, Ne.symm hz.2⟩
    | y => exact Ne.symm hz
    | e | f | u => exact fun he => hz he.symm

private def site (i : Nat) (b : Board n) (e : Across) : CrossSite :=
  (xKey i e, oldEdge b e)

private theorem old_iff (b : Board n) (e : Across) : oldEdge b e = true ↔ hasX b e :=
  by simp [oldEdge, hasX]

private theorem split_change {e : Across} (h : changed (hasX b) (hasX c) e) :
    (hasX b e ∧ ¬ hasX c e) ∨ (hasX c e ∧ ¬ hasX b e) := by
  unfold changed at h
  by_cases ha : hasX b e
  · exact Or.inl ⟨ha,fun hb => h (iff_of_true ha hb)⟩
  · exact Or.inr ⟨Classical.byContradiction fun hb => h (iff_of_false ha hb),ha⟩

private theorem site_left {e : Across} (h : changed (hasX b) (hasX c) e) :
    decodeCross n i (encodeCross n i (site i b e)) = site i b e := by
  have hx : (xKey i e).1 < 2*n ∧ ((xKey i e).1 ≠ i → (xKey i e).2 = 0) :=
    (split_change h).elim (fun hb => xKey_bounds hb.1) (fun hc => xKey_bounds hc.1)
  exact decode_encode hx.1 hx.2 _

private theorem inj (hb : b.PrescribedMarks i xs) (hc : c.PrescribedMarks i xs)
    {e f : Across} (he : changed (hasX b) (hasX c) e) (hf : changed (hasX b) (hasX c) f)
    (eq : encodeCross n i (site i b e) = encodeCross n i (site i b f)) : e = f := by
  have hh := congrArg (decodeCross n i) eq
  rw [site_left he, site_left hf] at hh
  have heq : xKey i e = xKey i f := congrArg Prod.fst hh
  have hs : oldEdge b e = oldEdge b f := congrArg Prod.snd hh
  have he' : hasX b e ↔ hasX b f := by rw [← old_iff, ← old_iff, hs]
  rcases split_change he with ⟨h,_⟩|⟨h,hne⟩
  · exact xKey_inj hb h (he'.mp h) heq
  · have hn : ¬hasX b f := fun hf => hne (he'.mpr hf)
    exact xKey_inj hc h ((split_change hf).resolve_left (fun hb => hn hb.1)).1 heq

/-- Each changed crossing corresponds to exactly one changed token. -/
theorem cross_index (hi : i < 2*n) (hb : b.PrescribedMarks i xs)
    (hc : c.PrescribedMarks i xs) :
    ∃ f : Across → Addr, Indexes (changed (hasX b) (hasX c))
      (fun t => used i xs b c t ∧ isX (tok t)) f := by
  refine ⟨fun e => encodeCross n i (site i b e),?_,fun _ _ he hf => inj hb hc he hf,?_⟩
  · intro e he
    refine ⟨?_,enc_cross _ _ _⟩
    rcases split_change he with ⟨h,g⟩|⟨h,g⟩
    · exact (xKey_used hi hb hc h _).mpr g
    · exact used_symm ((xKey_used hi hc hb h _).mpr g)
  · intro z hz
    obtain ⟨h₁,h₂⟩ := decode_bounds hi hz
    have hu : used i xs b c (xAddr n i (decodeCross n i z).1 (decodeCross n i z).2) := by
      change used i xs b c (encodeCross n i (decodeCross n i z))
      rw [encode_decode hz]
      exact hz.1
    by_cases hs : (decodeCross n i z).2 = true
    · obtain ⟨e,he,heq⟩ := xKey_realize hi hb hc h₁ h₂ hu
      have hn := (xKey_used hi hb hc he (decodeCross n i z).2).mp (heq.symm ▸ hu)
      have hsite : site i b e = decodeCross n i z :=
        Prod.ext heq (((old_iff _ _).mpr he).trans hs.symm)
      exact ⟨e, fun h => hn (h.mp he), (congrArg (encodeCross n i) hsite).trans (encode_decode hz)⟩
    · obtain ⟨e,he,heq⟩ := xKey_realize hi hc hb h₁ h₂ (used_symm hu)
      have hn := (xKey_used hi hc hb he (decodeCross n i z).2).mp (heq.symm ▸ used_symm hu)
      have hfalse : oldEdge b e ≠ true := fun h => hn ((old_iff _ _).mp h)
      have hsite : site i b e = decodeCross n i z :=
        Prod.ext heq ((Bool.eq_false_iff.mpr hfalse).trans (Bool.eq_false_iff.mpr hs).symm)
      exact ⟨e, fun h => hn (h.mpr he), (congrArg (encodeCross n i) hsite).trans (encode_decode hz)⟩

end A403080.Reach
