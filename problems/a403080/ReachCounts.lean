import Switches
import ReachEdges

/-! Prefix counts and an edge test for an arbitrary tiled diagonal. -/
namespace A403080.Reach

def cnt (xs : List Nat) (t : Nat) := (xs.filter fun x => decide (x ≤ t)).length

variable {xs ds us vs : List Nat} {w t : Nat}

theorem cnt_perm (h : xs.Perm us) (t : Nat) : cnt xs t = cnt us t :=
  (h.filter _).length_eq

@[simp] theorem cnt_append (xs us : List Nat) (t : Nat) :
    cnt (xs ++ us) t = cnt xs t + cnt us t := by simp [cnt]

@[simp] theorem cnt_single (t u : Nat) : cnt [u] t = if u ≤ t then 1 else 0 := by
  by_cases h : u ≤ t <;> simp [cnt, h]

theorem cnt_full (h : ∀ x ∈ xs, x ≤ t) : cnt xs t = xs.length := by
  unfold cnt
  rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (h x hx))]

theorem cnt_zero (xs : List Nat) : cnt xs 0 = xs.count 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change cnt ([x] ++ xs) 0 = _
    rw [cnt_append, cnt_single, List.count_cons]
    by_cases hx : x = 0
    · simp [hx, ih, Nat.add_comm]
    · simp [hx, ih]

theorem cnt_step (xs : List Nat) (t : Nat) :
    cnt xs (t+1) = cnt xs t + xs.count (t+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change cnt ([x] ++ xs) (t+1) = cnt ([x] ++ xs) t + _
    rw [cnt_append, cnt_append, cnt_single, cnt_single, List.count_cons]
    simp only [beq_iff_eq]
    split <;> split <;> split <;> omega

theorem cnt_prev (xs : List Nat) (ht : 0 < t) :
    cnt xs t = cnt xs (t-1) + xs.count t := by
  simpa [Nat.sub_add_cancel ht] using cnt_step xs (t-1)

theorem cut_parity (h : ExactTiles 0 w xs ds) (ht : t ≤ w) :
    ds.count t = (cnt xs t + t)%2 := by
  induction t with
  | zero =>
    have hb := h 0
    simp only [Nat.not_lt_zero, false_and, ite_false] at hb
    rw [cnt_zero]
    omega
  | succ t ih =>
    have hi := ih (by omega)
    have hs := h (t+1)
    rw [ite_eq_left ⟨by omega,ht⟩, Nat.add_sub_cancel] at hs
    rw [cnt_step]
    omega

theorem diag_iff (h : ExactTiles 0 w xs ds) (ht : t ≤ w) :
    t ∈ ds ↔ (cnt xs t + t)%2 = 1 := by
  rw [← List.count_pos_iff, cut_parity h ht]
  omega

theorem mark_parity (h : ExactTiles 0 w xs ds) (hx : t ∈ xs) :
    cnt xs t % 2 = t % 2 := by
  have hu := (h.mark_bounds hx).2
  have hs := h t
  have hd := cut_parity h hu
  have hm := List.count_pos_iff.mpr hx
  split at hs <;> omega

theorem no_hole (h : ExactTiles 0 w xs ds) (ht : 1 ≤ t) (hu : t ≤ w)
    (hn : t ∉ xs) : t-1 ∉ xs ∨ t+1 ∉ xs := by
  have hs := h t
  rw [ite_eq_left ⟨ht,hu⟩, List.count_eq_zero_of_not_mem hn] at hs
  by_cases ha : t-1 ∈ xs
  · right
    intro hb
    have ha' := List.count_pos_iff.mpr ha
    have hb' := List.count_pos_iff.mpr hb
    have h₁ := h (t-1)
    have h₂ := h (t+1)
    rw [Nat.add_sub_cancel] at h₂
    split at h₁ <;> split at h₂ <;> omega
  · exact Or.inl ha

theorem cnt_total {P : Spec} (hm : ∀ j, P.mark j ↔ j ∈ xs) (hn : xs.Nodup) (t : Nat) :
    total P t = cnt xs t := by
  classical
  unfold total cnt
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.sublist List.filter_sublist)
    (hn.sublist List.filter_sublist)).mpr
  intro j
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, hm]
  exact ⟨fun h => ⟨h.2, by omega⟩, fun h => ⟨by omega, h.1⟩⟩

end A403080.Reach
