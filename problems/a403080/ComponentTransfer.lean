import ComponentSums

/-!
An independent count by a two-bit transfer. For a candidate first
attachment y, the recurrence reads physical prefix bits from left to
right. Each test uses only the two preceding bits and the incoming bit.
-/
namespace A403080.Reach.Transfer

/-- Check validity at y and failure at its previous two positive positions,
at the time the relevant bit v becomes available. -/
def Watch (P : Spec) (y t v : Nat) : Prop :=
  ∀ z, 1 ≤ z → z ≤ y → y ≤ z+2 → z+P.d-1 = t → ((z+v)%2 = 1 ↔ z = y)

def Transition (P : Spec) (y t u v w : Nat) : Prop :=
  Watch P y t v ∧ (¬ P.mark (t+1) → v = w) ∧
  (Internal P t → v = (t-P.d)%2 ∨
    (Two P t ∧ u = 1-P.d ∧ w = P.d ∧
     ((t%2 = 1 ∧ y ≤ t-P.d) ∨ (t%2 = 0 ∧ t-P.d+2 ≤ y))))

/-- The initial call has length Len P, position zero and two zero bits. -/
noncomputable def transfer (P : Spec) (y : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, k, _, v => by
    classical
    exact if v = 1 ∧ Watch P y k v then 1 else 0
  | l+1, k, u, v => by
    classical
    exact (if Transition P y k u v 0 then transfer P y l (k+1) v 0 else 0) +
      (if Transition P y k u v 1 then transfer P y l (k+1) v 1 else 0)

def Words (P : Spec) (y l k : Nat) (f s : Nat → Nat) : Prop :=
  (∀ t, t ≤ k → s t = f t) ∧
  (∀ t, k < t → s t ≤ 1) ∧
  (∀ t, k+l ≤ t → s t = 1) ∧
  (∀ t, k ≤ t → t < k+l → Transition P y t (s (t-1)) (s t) (s (t+1))) ∧
  Watch P y (k+l) (s (k+l))

theorem transfer_counts (P : Spec) (y l k : Nat) (f : Nat → Nat) :
    Counts (Words P y l k f) (transfer P y l k (f (k-1)) (f k)) := by
  classical
  induction l generalizing k f with
  | zero =>
    rw [transfer]
    split
    · rename_i h
      let s := fun t => if t ≤ k then f t else 1
      apply counts_one s
      · refine ⟨fun t ht => ite_eq_left ht, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
        · simp [s, Nat.not_le_of_gt ht]
        · by_cases he : t = k
          · subst t; simp [s, h.1]
          · simp [s, show ¬ t ≤ k by omega]
        · intro t a b; omega
        · simpa [s] using h.2
      · intro z hz
        funext t
        by_cases ht : t ≤ k
        · exact (hz.1 t ht).trans (ite_eq_left ht).symm
        · exact (hz.2.2.1 t (by omega)).trans (ite_eq_right ht).symm
    · rename_i h
      apply counts_none
      intro z hz
      have he := hz.1 k (Nat.le_refl _)
      apply h
      rw [← he]
      exact ⟨hz.2.2.1 k (by omega), hz.2.2.2.2⟩
  | succ l ih =>
    rw [transfer]
    have branch (b : Nat) (hb : b ≤ 1) :
        Counts (fun s => Words P y (l+1) k f s ∧ s (k+1) = b)
          (if Transition P y k (f (k-1)) (f k) b then transfer P y l (k+1) (f k) b else 0) := by
      split
      · rename_i ok
        let g := fun t => if t = k+1 then b else f t
        have h := ih (k+1) g
        have hg : g k = f k := by simp [g]
        have hb' : g (k+1) = b := ite_eq_left rfl
        rw [Nat.add_sub_cancel, hg, hb'] at h
        apply counts_iff h
        intro s
        have same (t : Nat) (ht : t ≤ k) : g t = f t := ite_eq_right (by omega)
        have endeq : k+1+l = k+(l+1) := by omega
        constructor
        · rintro ⟨pre,lim,tail,steps,last⟩
          have pre' : ∀ t, t ≤ k → s t = f t :=
            fun t ht => (pre t (by omega)).trans (same t ht)
          have sb := (pre (k+1) (by omega)).trans hb'
          rw [endeq] at tail steps last
          refine ⟨⟨pre', ?_,tail,?_,last⟩,sb⟩
          · intro t ht
            by_cases e : t = k+1
            · rw [e,sb]; exact hb
            · exact lim t (by omega)
          · intro t a c
            by_cases e : t = k
            · subst t
              rw [pre' (k-1) (by omega), pre' k (by omega), sb]
              exact ok
            · exact steps t (by omega) c
        · rintro ⟨⟨pre,lim,tail,steps,last⟩,sb⟩
          unfold Words
          rw [endeq]
          refine ⟨?_, fun t ht => lim t (by omega),tail,fun t a c => steps t (by omega) c,last⟩
          intro t ht
          by_cases e : t = k+1
          · rw [e,sb,hb']
          · exact (pre t (by omega)).trans (same t (by omega)).symm
      · rename_i bad
        apply counts_none
        rintro s ⟨h,hb'⟩
        apply bad
        rw [← h.1 (k-1) (by omega), ← h.1 k (by omega), ← hb']
        exact h.2.2.2.1 k (by omega) (by omega)
    apply counts_iff (counts_or (branch 0 (by decide)) (branch 1 (by decide))
      (by rintro s ⟨_,h⟩ ⟨_,e⟩; omega))
    intro s
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      have := h.2.1 (k+1) (by omega)
      by_cases e : s (k+1) = 0
      · exact .inl ⟨h,e⟩
      · exact .inr ⟨h,by omega⟩

end A403080.Reach.Transfer
