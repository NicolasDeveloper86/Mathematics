import ReachIndex

namespace A403080.Reach
open Switch
variable {n i h t : Nat} {xs : List Nat} {b c : Board n} (p : Pattern n i h xs)

private theorem cross_diff (a z : Local p) (ht : t ∈ xs)
    (ha : ExactTiles 0 (width n (activeAt i)) (a.val.2.1.1 ++ [a.val.2.1.2])
      (b.along (activeAt i)))
    (hf : ExactTiles 0 (width n (inactiveAt i)) a.val.2.2 (b.along (inactiveAt i)))
    (hz : ExactTiles 0 (width n (activeAt i)) (z.val.2.1.1 ++ [z.val.2.1.2])
      (c.along (activeAt i)))
    (hg : ExactTiles 0 (width n (inactiveAt i)) z.val.2.2 (c.along (inactiveAt i))) :
    (¬ commonX a.val z.val t) ↔ CrossDiff (state p a) (state p z) t := by
  obtain ⟨hu,hv,hv',hs⟩ := side_lemmas p a
  obtain ⟨hzu,hzv,hzv',hzs⟩ := side_lemmas p z
  obtain ⟨hpos,hle⟩ := (spec p).bounds t ht
  change t ≤ Len (spec p) at hle
  rw [spec_len] at hle
  obtain ⟨w₁,w₂⟩ := widths p
  have hw₁ : t-off (grows n i) ≤ width n (activeAt i) := by omega
  have hw₂ : t-off (!grows n i) ≤ width n (inactiveAt i) := by omega
  rw [← List.append_nil a.val.2.2] at hf
  rw [← List.append_nil z.val.2.2] at hg
  rw [commonX, shared_iff a.property.2.1 hu ha z.property.2.1 hzu hz hpos hw₁,
    shared_iff a.property.2.2.2.1 hv hf z.property.2.2.2.1 hzv hg hpos hw₂,
    extra, extra, hv', hzv', ← state_toE p a, ← state_toE p z, CrossDiff]
  have e₁ : (state p a).s t = cnt a.val.1.1 t % 2 := rfl
  have e₂ : (state p z).s t = cnt z.val.1.1 t % 2 := rfl
  have hx : (spec p).mark t := ht
  have hp := hs t
  have hq := hzs t
  have hr : cnt [] (t-off (!grows n i)) = 0 := rfl
  by_cases he : ToE (state p a) t <;> by_cases he' : ToE (state p z) t <;>
    simp only [he,he',hx,ht,not_true_eq_false,not_false_eq_true,false_and,
      true_and,and_true,or_false,false_or,true_or,iff_false,iff_true,hr,Nat.add_zero] <;> omega

private theorem beyond (a z : Local p) (ht : ¬ (0 < t ∧ t ≤ width n (2*i+1))) :
    (DiagE (state p a) t ↔ DiagE (state p z) t) ∧
    (DiagF (state p a) t ↔ DiagF (state p z) t) := by
  rw [← spec_len p] at ht
  have hn : ¬(spec p).mark t := fun h => ht ((spec p).bounds t h)
  have hs : (state p a).s t = (state p z).s t := by
    by_cases hz : t = 0
    · rw [hz, State.zero, State.zero]
    · rw [State.last _ t (by unfold Len at ht; omega),
          State.last _ t (by unfold Len at ht; omega)]
  have hsh : sh (state p a) t = sh (state p z) t := by
    have va := (state p a).valid
    have vz := (state p z).valid
    unfold Valid at va vz
    unfold Len at ht
    unfold sh
    split <;> split <;> omega
  have h₁ := (state p a).same t hn
  have h₂ := (state p z).same t hn
  simp only [DiagE,DiagF,ToE,h₁,h₂,hs,hsh, and_self]

theorem local_diff (a z : Local p) (hb : b.PrescribedMarks i xs)
    (hc : c.PrescribedMarks i xs) (he : b.extract i = a.val)
    (hf : c.extract i = z.val) (u : Token) :
    localEdges i xs b c u ↔ Diff (growth n i) (state p a) (state p z) u := by
  have hb' := grid_lines p.index hb
  have hc' := grid_lines p.index hc
  rw [he] at hb'
  rw [hf] at hc'
  obtain ⟨ea,fa,ya⟩ := hb'
  obtain ⟨ez,fz,yz⟩ := hc'
  cases u with
  | x t side =>
    rw [localEdges, he, hf, Diff]
    by_cases ht : t ∈ xs
    · exact (and_iff_right ht).trans (cross_diff p a z ht ea fa ez fz)
    · exact ⟨fun h => (ht h.1).elim, fun h => (ht h.1).elim⟩
  | y side => rw [localEdges, he, hf]; rfl
  | u t => exact one_diff ya yz
  | e t =>
    rw [localEdges,Diff]
    by_cases ht : 0 < t ∧ t ≤ width n (2*i+1)
    · rw [evenE p a t ht.1 ht.2 ea,evenE p z t ht.1 ht.2 ez]
    · have hw := (widths p).1
      have ha : t-off (grows n i) ∉ b.along (activeAt i) := by
        intro hm
        have := ea.edge_bounds hm
        omega
      have hz : t-off (grows n i) ∉ c.along (activeAt i) := by
        intro hm
        have := ez.edge_bounds hm
        omega
      exact iff_of_false (fun h => h (iff_of_false ha hz)) (fun h => h (beyond p a z ht).1)
  | f t =>
    rw [localEdges,Diff]
    by_cases ht : 0 < t ∧ t ≤ width n (2*i+1)
    · rw [evenF p a t ht.1 ht.2 fa,evenF p z t ht.1 ht.2 fz]
    · have hw := (widths p).2
      have ha : t-off (!grows n i) ∉ b.along (inactiveAt i) := by
        intro hm
        have := fa.edge_bounds hm
        omega
      have hz : t-off (!grows n i) ∉ c.along (inactiveAt i) := by
        intro hm
        have := fz.edge_bounds hm
        omega
      exact iff_of_false (fun h => h (iff_of_false ha hz)) (fun h => h (beyond p a z ht).2)

end A403080.Reach
