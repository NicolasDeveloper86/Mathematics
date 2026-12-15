import ReachEdges

/-!
Necessary conditions for one short flip. Work with the changed edges:
each changed crossing has an old and a new edge, whereas a diagonal
edge is indexed by its starting position.
-/
namespace A403080.Reach

theorem Short.symm {P : Spec} {a b : State P} {g : Nat}
    (h : Short g a b) : Short g b a := by
  obtain ⟨l, hl, hm⟩ := h
  refine ⟨l, hl, fun t hd => hm t ?_⟩
  cases t with
  | x t _ =>
    simp only [Diff, CrossDiff] at hd ⊢
    obtain ⟨hmk, hx⟩ := hd
    refine ⟨hmk, ?_⟩
    by_cases he : ToE a t ↔ ToE b t
    · rw [← he, iff_self, not_true, false_or] at hx
      exact Or.inr (hx.imp (fun x => ⟨x.1, Ne.symm x.2⟩) (fun x => ⟨x.1, Ne.symm x.2⟩))
    · exact Or.inl he
  | y _ => exact Ne.symm hd
  | e _ | f _ | u _ => exact fun he => hd he.symm

namespace Necessity

variable {P : Spec} {a b : State P} {t : Nat}

private theorem firstTurn (h : a.s t ≠ b.s t) :
    ∃ i, i ≤ t ∧ CrossDiff a b i := by
  induction t with
  | zero => exact False.elim (h (a.zero.trans b.zero.symm))
  | succ t ih =>
    by_cases he : a.s t = b.s t
    · refine ⟨t+1, Nat.le_refl _, ?_, Or.inl ?_⟩
      · apply Classical.byContradiction
        intro hn
        have h₁ := a.same (t+1) hn
        have h₂ := b.same (t+1) hn
        simp only [Nat.add_sub_cancel] at h₁ h₂
        omega
      · simp only [ToE, Nat.add_sub_cancel]
        have h₁ := a.bit t
        have h₂ := a.bit (t+1)
        have h₃ := b.bit (t+1)
        omega
    · obtain ⟨i, hi, ht⟩ := ih he
      exact ⟨i, by omega, ht⟩

private theorem lastTurn (h : a.s t ≠ b.s t) :
    ∃ j, t < j ∧ CrossDiff a b j := by
  suffices ∀ k, P.N-1+2*P.d ≤ t+k → ∃ j, t < j ∧ CrossDiff a b j by
    exact this (P.N-1+2*P.d) (by omega)
  intro k
  induction k generalizing t with
  | zero =>
    intro ht
    exact False.elim (h ((a.last t ht).trans (b.last t ht).symm))
  | succ k ih =>
    intro ht
    by_cases he : a.s (t+1) = b.s (t+1)
    · refine ⟨t+1, Nat.lt_succ_self _, ?_, Or.inl ?_⟩
      · apply Classical.byContradiction
        intro hn
        have h₁ := a.same (t+1) hn
        have h₂ := b.same (t+1) hn
        simp only [Nat.add_sub_cancel] at h₁ h₂
        omega
      · simp only [ToE, Nat.add_sub_cancel]
        have h₁ := a.bit t
        have h₂ := a.bit (t+1)
        have h₃ := b.bit t
        omega
    · obtain ⟨j, hj, ht⟩ := ih he (by omega)
      exact ⟨j, by omega, ht⟩

variable {g : Nat}

private theorem seven (h : Short g a b) (l : List Token)
    (hlen : 6 < l.length) (hn : l.Nodup) (hd : ∀ x ∈ l, Diff g a b x) : False := by
  obtain ⟨r, hr, hm⟩ := h
  have hsub : l ⊆ r := fun {x} hx => hm x (hd x hx)
  have := hn.length_le_of_subset hsub
  omega

/-- A different prefix already costs four crossing edges, leaving at most
two more changed edges. -/
private theorem prefix_budget (h : Short g a b) (hne : a.s t ≠ b.s t)
    {u v : Nat} (huv : u ≠ v) (hu : Diff g a b (.f u)) (hv : Diff g a b (.f v))
    (he : a.y = b.y → Diff g a b (.e u)) : False := by
  obtain ⟨i, hi, ci⟩ := firstTurn hne
  obtain ⟨j, hj, cj⟩ := lastTurn hne
  have hij : i ≠ j := by omega
  by_cases hy : a.y = b.y
  · apply seven h [.x i false, .x i true, .x j false, .x j true, .f u, .f v, .e u]
    · exact Nat.lt_succ_self 6
    · simp [hij, huv]
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true]
      exact ⟨ci, ci, cj, cj, hu, hv, he hy⟩
  · apply seven h [.x i false, .x i true, .x j false, .x j true, .f u, .f v, .y false]
    · exact Nat.lt_succ_self 6
    · simp [hij, huv]
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true]
      exact ⟨ci, ci, cj, cj, hu, hv, hy⟩

private theorem changeF (hn : ¬ P.mark t) (hs : a.s t ≠ b.s t) :
    Diff g a b (.f t) := by
  have := a.bit t
  have := b.bit t
  simp [Diff, DiagF, hn]
  omega

private theorem changeE (hn : ¬ P.mark t) (hs : a.s t ≠ b.s t) (hy : a.y = b.y) :
    Diff g a b (.e t) := by
  have := a.bit t
  have := b.bit t
  simp [Diff, DiagE, ToE, a.same t hn, b.same t hn, sh, hy]
  omega

private theorem freeEq (hP : NoHole P) (h : Short g a b) (hn : ¬ P.mark t) :
    a.s t = b.s t := by
  apply Classical.byContradiction
  intro hs
  have hu : t ≠ 0 := fun he => hs (by rw [he, a.zero, b.zero])
  have hv : t < Len P := Nat.lt_of_not_le (fun he =>
    hs ((a.last t he).trans (b.last t he).symm))
  rcases hP t (by omega) (by omega) hn with hp | hp
  · have ht : a.s (t-1) ≠ b.s (t-1) := by rw [a.same t hn, b.same t hn]; exact hs
    exact prefix_budget h hs (by omega) (changeF hn hs) (changeF hp ht) (changeE hn hs)
  · have ht : a.s (t+1) ≠ b.s (t+1) := by
      rw [← a.same (t+1) hp, ← b.same (t+1) hp]
      exact hs
    exact prefix_budget h hs (by omega) (changeF hn hs) (changeF hp ht) (changeE hn hs)

private theorem gap (hP : NoHole P) (h : Short g a b) (t : Nat) (hn : ¬ Internal P t) :
    a.s t = b.s t := by
  by_cases ht : P.mark t
  · have hp : ¬ P.mark (t+1) := fun e => hn ⟨ht, e⟩
    exact (a.same (t+1) hp).trans ((freeEq hP h hp).trans (b.same (t+1) hp).symm)
  · exact freeEq hP h ht


private theorem lock (hP : NoHole P) (h : Short g a b) (t : Nat)
    (ht : Two P t) (hc : Blocked a t) : a.s t = b.s t := by
  apply Classical.byContradiction
  intro hs
  have hp := gap hP h (t-1) ht.2.1
  have hn := gap hP h (t+1) ht.2.2
  have hd := P.bit
  have ha := a.bit t
  have hb := b.bit t
  obtain ⟨hl, hr, hside⟩ := hc
  refine prefix_budget h hs (u := t) (v := t+1) (by omega) ?_ ?_ ?_
  · simp [Diff, DiagF, ToE, ht.1.1]
    omega
  · simp [Diff, DiagF, ToE, ht.1.2]
    omega
  · intro hy
    have hpos := (P.bounds t ht.1.1).1
    simp [Diff, DiagE, ToE, sh, hy]
    split <;> omega


/- Each start between the attachments supplies a changed edge. If the mark
goes to E, its rank has changed parity. Otherwise the E diagonal changed. -/
open Classical in
private noncomputable def middle (a : State P) (t : Nat) : Token :=
  if ToE a t then .x t false else .e t

private theorem middle_change (hs : a.s = b.s)
    (hl : a.y+P.d ≤ t) (hr : t < b.y+P.d) : Diff g a b (middle a t) := by
  unfold middle
  split
  next h =>
    have hm : P.mark t := Classical.byContradiction (fun hn => h (a.same t hn))
    refine ⟨hm, Or.inr (Or.inl ⟨h, ?_⟩)⟩
    simp only [sh, ite_eq_left hl, ite_eq_right (Nat.not_le.mpr hr), hs]
    omega
  next h =>
    have h' : ¬ ToE b t := by unfold ToE at *; rw [← hs]; exact h
    simp [Diff, DiagE, h, h', sh, ite_eq_left hl, ite_eq_right (Nat.not_le.mpr hr), hs]
    omega

private theorem jump (hg : g ≤ 1) (h : Short g a b) : b.y ≤ a.y + 2 := by
  apply Nat.le_of_not_gt
  intro hj
  have hy : a.y ≠ b.y := by omega
  have hfar : far g a.y + 2 ≤ far g b.y := by
    have := a.valid.1
    unfold far
    split <;> split <;> omega
  let w := far g a.y
  have hu : Diff g a b (.u w) := by simp [Diff, w]; omega
  by_cases hs : a.s = b.s
  · have hv : Diff g a b (.u (w+1)) := by simp [Diff, w]; omega
    let t := a.y+P.d
    apply seven h [.y false, .y true, .u w, .u (w+1),
      middle a t, middle a (t+1), middle a (t+2)]
    · exact Nat.lt_succ_self 6
    · unfold middle
      split <;> split <;> split <;> simp
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true]
      exact ⟨hy, hy, hu, hv, middle_change hs (by omega) (by omega),
        middle_change hs (by omega) (by omega), middle_change hs (by omega) (by omega)⟩
  · have hne : ∃ t, a.s t ≠ b.s t := Classical.byContradiction
      (fun hn => hs (funext (fun i => Classical.byContradiction fun hne => hn ⟨i, hne⟩)))
    obtain ⟨t, ht⟩ := hne
    obtain ⟨i, hi, ci⟩ := firstTurn ht
    obtain ⟨j, hj, cj⟩ := lastTurn ht
    have hij : i ≠ j := by omega
    apply seven h [.x i false, .x i true, .x j false, .x j true, .y false, .y true, .u w]
    · exact Nat.lt_succ_self 6
    · simp [hij]
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true]
      exact ⟨ci, ci, cj, cj, hy, hy, hu⟩

end Necessity

/-- Necessary local conditions for *all* short flips, including those
that change the directions and attachment simultaneously. -/
theorem short_upper {P : Spec} {g : Nat} {a b : State P} (hg : g ≤ 1)
    (hP : NoHole P) (h : Short g a b) : Upper a b :=
  ⟨Necessity.gap hP h, ⟨Necessity.jump hg h.symm, Necessity.jump hg h⟩,
    Necessity.lock hP h⟩

end A403080.Reach
