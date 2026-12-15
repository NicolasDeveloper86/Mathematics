import ReachCounts

/-!
On a neighboring line, a source t can cover q or q+1 with q=t-d.
Only the latter edge can cross the prefix boundary at q.
-/
namespace A403080.Reach

def off (l : Bool) : Nat := if l then 0 else 1

variable {xs us vs ds : List Nat} {w t v : Nat} {l : Bool}

theorem linked_slot (h : Linked l xs us) (hx : t ∈ xs) :
    ∃ v, (t,v) ∈ xs.zip us := by
  induction xs generalizing us with
  | nil => simp at hx
  | cons x xs ih =>
    cases us with
    | nil => simp [Linked] at h
    | cons u us =>
      rw [Linked] at h
      rcases List.mem_cons.mp hx with he | he
      · subst x
        exact ⟨u, by simp⟩
      · obtain ⟨v,hv⟩ := ih h.2 he
        exact ⟨v, by simp [hv]⟩

theorem linked_bounds (h : Linked l xs us) (ht : 0 < t) (hv : (t,v) ∈ xs.zip us) :
    t ∈ xs ∧ v ∈ us ∧ (v = t-off l ∨ v = t-off l+1) := by
  induction xs generalizing us with
  | nil => simp at hv
  | cons x xs ih =>
    cases us with
    | nil => simp at hv
    | cons u us =>
      rw [Linked] at h
      rw [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl,rfl⟩ | he
      · refine ⟨by simp, by simp, ?_⟩
        have hb := h.1
        cases l <;> simp [shifted, off] at hb ⊢ <;> omega
      · obtain ⟨hs,ht',hu⟩ := ih h.2 he
        exact ⟨by simp [hs], by simp [ht'],hu⟩

theorem cnt_link (h : Linked l xs us) (hn : xs.Nodup) (ht : 0 < t) :
    cnt xs t = cnt us (t-off l) +
      if (t,t-off l+1) ∈ xs.zip us then 1 else 0 := by
  induction xs generalizing us with
  | nil => cases us <;> simp [Linked, cnt] at *
  | cons x xs ih =>
    cases us with
    | nil => simp [Linked] at h
    | cons u us =>
      rw [Linked] at h
      obtain ⟨hn,hs⟩ := List.nodup_cons.mp hn
      have he := ih h.2 hs
      change cnt ([x] ++ xs) t = cnt ([u] ++ us) (t-off l) + _
      simp only [cnt_append, cnt_single, List.zip_cons_cons,
        List.mem_cons, Prod.mk.injEq]
      have hu := h.1
      by_cases hx : t = x
      · subst x
        have ha : (t,t-off l+1) ∉ xs.zip us :=
          fun hm => hn (linked_bounds h.2 ht hm).1
        simp only [ha, ite_false, true_and, or_false, Nat.le_refl, ite_true] at he ⊢
        cases l <;> simp [shifted, off] at hu he ⊢ <;> split <;> split <;> omega
      · have hb : (if x ≤ t then 1 else 0) = (if u ≤ t-off l then 1 else 0) := by
          cases l <;> simp [shifted, off] at hu ⊢ <;> split <;> split <;> omega
        simp only [hx, false_and, false_or, hb, he, Nat.add_assoc]

theorem zip_unique {a b : Nat} (hn : xs.Nodup) (ha : (t,a) ∈ xs.zip us)
    (hb : (t,b) ∈ xs.zip us) : a = b := by
  induction xs generalizing us with
  | nil => simp at ha
  | cons x xs ih =>
    cases us with
    | nil => simp at ha
    | cons u us =>
      obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
      have aux (c : Nat) (he : (t,c) ∈ xs.zip us) : t ≠ x := by
        intro eq
        subst x
        exact hx (List.of_mem_zip he).1
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at ha hb
      rcases ha with ⟨rfl,rfl⟩ | ha <;> rcases hb with ⟨he,hb⟩ | hb
      · exact hb.symm
      · exact (aux _ hb rfl).elim
      · exact (aux _ ha he).elim
      · exact ih hn ha hb

theorem link_at (hl : Linked l xs us) (hn : xs.Nodup) (ht : 0 < t)
    (hc : ExactTiles 0 w (us ++ vs) ds) (hw : t-off l ≤ w)
    (hv : (t,v) ∈ xs.zip us) :
    t-off l ∉ ds ∧ v%2 = (cnt xs t + cnt vs (t-off l))%2 := by
  have he := cnt_link hl hn ht
  obtain ⟨_,hu,hb⟩ := linked_bounds hl ht hv
  have hm := List.count_pos_iff.mpr (List.mem_append_left vs hu)
  have hs := hc v
  have hd : t-off l ∉ ds := by
    intro hh
    have hh' := List.count_pos_iff.mpr hh
    rcases hb with rfl | rfl
    · split at hs <;> omega
    · rw [Nat.add_sub_cancel] at hs
      split at hs <;> omega
  refine ⟨hd, ?_⟩
  have hp := cut_parity hc hw
  rw [List.count_eq_zero_of_not_mem hd, cnt_append] at hp
  rcases hb with rfl | rfl
  · have hne : (t,t-off l+1) ∉ xs.zip us := by
      intro hx
      have := zip_unique hn hv hx
      omega
    rw [ite_eq_right hne] at he
    omega
  · rw [ite_eq_left hv] at he
    omega

theorem diag_link (hl : Linked l xs us) (hn : xs.Nodup) (ht : 0 < t)
    (hc : ExactTiles 0 w (us ++ vs) ds) (hw : t-off l ≤ w) :
    t-off l ∈ ds ↔ t ∉ xs ∧
      (t + off l + cnt xs t + cnt vs (t-off l))%2 = 1 := by
  by_cases hx : t ∈ xs
  · obtain ⟨v,hv⟩ := linked_slot hl hx
    simp [hx, (link_at hl hn ht hc hw hv).1]
  · have he := cnt_link hl hn ht
    have hne : (t,t-off l+1) ∉ xs.zip us :=
      fun hm => hx (linked_bounds hl ht hm).1
    rw [ite_eq_right hne] at he
    rw [diag_iff hc hw, cnt_append, and_iff_right hx]
    have : off l ≤ 1 := by cases l <;> simp [off]
    omega

/-- A shared crossing from the same source to the same target in the
two actual ordered edge lists. -/
def shared (t : Nat) (xs us xs' us' : List Nat) : Prop :=
  ∃ v, (t,v) ∈ xs.zip us ∧ (t,v) ∈ xs'.zip us'

theorem shared_iff {xs' us' vs' ds' : List Nat}
    (a : Linked l xs us) (an : xs.Nodup) (ac : ExactTiles 0 w (us ++ vs) ds)
    (b : Linked l xs' us') (bn : xs'.Nodup) (bc : ExactTiles 0 w (us' ++ vs') ds')
    (ht : 0 < t) (hw : t-off l ≤ w) :
    shared t xs us xs' us' ↔
      t ∈ xs ∧ t ∈ xs' ∧
        (cnt xs t + cnt vs (t-off l))%2 = (cnt xs' t + cnt vs' (t-off l))%2 := by
  constructor
  · rintro ⟨v, ha,hb⟩
    exact ⟨(List.of_mem_zip ha).1, (List.of_mem_zip hb).1,
      (link_at a an ht ac hw ha).2.symm.trans (link_at b bn ht bc hw hb).2⟩
  · rintro ⟨h₁,h₂,h⟩
    obtain ⟨v,ha⟩ := linked_slot a h₁
    obtain ⟨v',hb⟩ := linked_slot b h₂
    have hv := (linked_bounds a ht ha).2.2
    have hv' := (linked_bounds b ht hb).2.2
    have he := (link_at a an ht ac hw ha).2
    have he' := (link_at b bn ht bc hw hb).2
    have e : v = v' := by omega
    exact ⟨v,ha,e.symm ▸ hb⟩

end A403080.Reach
