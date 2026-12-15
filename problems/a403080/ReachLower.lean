import ReachEdges

namespace A403080.Reach
variable {P : Spec} {a b : State P} {t : Nat}

private theorem toggle_off_reservation (h : Toggle a b t) :
    a.y ≠ t - P.d + 1 := by
  obtain ⟨⟨hm,_⟩, hy, hs, _, _⟩ := h
  have ht := (P.bounds t hm).1
  have hd := P.bit
  have hu := a.valid.2.2
  have hv := b.valid.2.2
  intro he
  have hr : a.y + P.d - 1 = t := by omega
  rw [← hy, hr] at hv
  rw [hr] at hu
  have hb := a.bit t
  have hc := b.bit t
  omega

variable {g : Nat}

private theorem outside_toggle (h : Toggle a b t) {v : Nat} (hm : v ≠ t) (hn : v ≠ t+1) :
    ¬ CrossDiff a b v ∧ (DiagE a v ↔ DiagE b v) ∧ (DiagF a v ↔ DiagF b v) := by
  have ht := (P.bounds t h.1.1).1
  have hb := h.2.2.2.1
  have hd := hb v hm
  have he := hb (v-1) (by omega)
  simp [CrossDiff, DiagE, DiagF, ToE, sh, h.2.1, hd, he]

/-- At two consecutive sources an exchange can affect four candidate diagonal
edges. A direct toggle needs only two of them except in the blocked case. -/
private theorem toggle_candidates (h : Toggle a b t) :
    ∃ u v : Token, (Diff g a b (.e t) → Token.e t = u ∨ Token.e t = v) ∧
      (Diff g a b (.f t) → Token.f t = u ∨ Token.f t = v) ∧
      (Diff g a b (.e (t+1)) → Token.e (t+1) = u ∨ Token.e (t+1) = v) ∧
      (Diff g a b (.f (t+1)) → Token.f (t+1) = u ∨ Token.f (t+1) = v) := by
  have ht := (P.bounds t h.1.1).1
  have hd := P.bit
  have hm := h.1.1
  have hn := h.1.2
  have he := toggle_off_reservation h
  have p := h.2.2.2.1 (t-1) (by omega)
  have q := h.2.2.2.1 (t+1) (by omega)
  have hp := a.bit (t-1)
  have hq := a.bit (t+1)
  have hw : sh a t ≤ 1 := by unfold sh; split <;> omega
  have hx : sh a (t+1) = sh a t := by unfold sh; split <;> split <;> omega
  have hs (i : Nat) : sh b i = sh a i := by unfold sh; rw [h.2.1]
  have e₁ : Diff g a b (.e t) → (t + P.d + a.s (t-1) + sh a t)%2 = 1 := by
    intro hdiff
    apply Classical.byContradiction
    intro heq
    apply hdiff
    unfold DiagE ToE
    rw [hs, ← p]
    constructor <;> intro ha <;> exact False.elim (heq (by rw [show a.s (t-1) = _ from Classical.byContradiction ha.1]; exact ha.2))
  have e₂ : Diff g a b (.e (t+1)) → (t+1 + P.d + a.s (t+1) + sh a t)%2 = 1 := by
    intro hdiff
    apply Classical.byContradiction
    intro heq
    apply hdiff
    unfold DiagE
    rw [hs, hx, ← q]
    constructor <;> intro ha <;> exact False.elim (heq ha.2)
  have f₁ : Diff g a b (.f t) → a.s (t-1) = 1 - P.d := by
    intro hdiff
    apply Classical.byContradiction
    intro heq
    apply hdiff
    simp only [DiagF, ToE, hm, ← p, true_and, not_true, false_and, or_false]
    constructor <;> intro ha <;> exfalso <;> omega
  have f₂ : Diff g a b (.f (t+1)) → a.s (t+1) = P.d := by
    intro hdiff
    apply Classical.byContradiction
    intro heq
    apply hdiff
    simp [DiagF, hn, ← q, heq]
  by_cases hi : t%2 = sh a t
  · have hc : a.s (t-1) = 1 - P.d → a.s (t+1) ≠ P.d := by
      intro h₁ h₂
      apply h.2.2.2.2
      refine ⟨h₁,h₂,?_⟩
      unfold sh at hi
      split at hi <;> omega
    by_cases hl : a.s (t-1) = 1-P.d
    · have hr := hc hl
      refine ⟨.e t, .f t, fun _ => .inl rfl, fun _ => .inr rfl, ?_, ?_⟩
      · intro hf
        have := e₂ hf
        exfalso
        omega
      · exact fun hf => False.elim (hr (f₂ hf))
    · refine ⟨.e (t+1), .f (t+1), ?_, ?_, fun _ => .inl rfl, fun _ => .inr rfl⟩
      · intro hf
        have := e₁ hf
        exfalso
        omega
      · exact fun hf => False.elim (hl (f₁ hf))
  · refine ⟨if a.s (t-1) = 1-P.d then .f t else .e t,
            if a.s (t+1) = P.d then .f (t+1) else .e (t+1), ?_, ?_, ?_, ?_⟩
    · intro hf
      left
      have := e₁ hf
      rw [ite_eq_right (by omega)]
    · intro hf
      left
      rw [ite_eq_left (f₁ hf)]
    · intro hf
      right
      have := e₂ hf
      rw [ite_eq_right (by omega)]
    · intro hf
      right
      rw [ite_eq_left (f₂ hf)]

private theorem toggle_short (h : Toggle a b t) : Short g a b := by
  obtain ⟨u,v,he₁,hf₁,he₂,hf₂⟩ := toggle_candidates (g := g) h
  refine ⟨[.x t false, .x t true, .x (t+1) false, .x (t+1) true, u, v], by simp, ?_⟩
  intro tok ht
  cases tok with
  | y _ => exact False.elim (ht h.2.1)
  | u i => exact False.elim (ht (by rw [h.2.1]))
  | x i k =>
    have : i = t ∨ i = t+1 := by
      by_cases hi : i = t
      · exact Or.inl hi
      by_cases hj : i = t+1
      · exact Or.inr hj
      exact False.elim ((outside_toggle h hi hj).1 ht)
    rcases this with rfl | rfl <;> cases k <;> simp
  | e i =>
    have : Token.e i = u ∨ Token.e i = v := by
      by_cases hi : i = t
      · subst i
        exact he₁ ht
      by_cases hj : i = t+1
      · subst i
        exact he₂ ht
      exact False.elim (ht (outside_toggle h hi hj).2.1)
    simpa using this
  | f i =>
    have : Token.f i = u ∨ Token.f i = v := by
      by_cases hi : i = t
      · subst i
        exact hf₁ ht
      by_cases hj : i = t+1
      · subst i
        exact hf₂ ht
      exact False.elim (ht (outside_toggle h hi hj).2.2)
    simpa using this

/-- A slide can only affect E and X near the intermediate positions.
The entire opposite neighbor F is unchanged. -/
private theorem slide_support (h : Slide a b) (i : Nat) :
    (DiagF a i ↔ DiagF b i) ∧
    ((i < a.y + P.d ∨ b.y + P.d ≤ i) →
      ¬ CrossDiff a b i ∧ (DiagE a i ↔ DiagE b i)) := by
  have hy := h.2.1
  constructor
  · simp [DiagF, ToE, h.1]
  · intro hi
    have hs : sh a i = sh b i := by
      unfold sh
      split <;> split <;> omega
    simp [CrossDiff, DiagE, ToE, h.1, hs]

private theorem slide_far (hg : g ≤ 1) (h : Slide a b) {i : Nat} (hd : Diff g a b (.u i)) :
    i = far g a.y ∨ i = far g a.y + 1 := by
  have hl := a.valid.1
  have hu := h.2.1
  have hv := h.2.2.1
  have hf : far g a.y ≤ far g b.y ∧ far g b.y ≤ far g a.y + 2 := by
    unfold far
    split <;> split <;> omega
  rw [Diff] at hd
  omega

private theorem slide_one (h : Slide a b) (hy : b.y = a.y+1) : ToE a (a.y+P.d) := by
  have hl := a.valid.2.2
  have hr := b.valid.2.2
  rw [← h.1, hy, show a.y + 1 + P.d - 1 = a.y + P.d by omega] at hr
  unfold ToE
  omega

private theorem slide_two (h : Slide a b) (hy : b.y = a.y+2) :
    ¬ ToE a (a.y+P.d) ∧ ¬ ToE a (a.y+P.d+1) := by
  have hl := a.valid.2.2
  have hr := b.valid.2.2
  rw [← h.1, hy, show a.y + 2 + P.d - 1 = a.y + P.d + 1 by omega] at hr
  have hi := h.2.2.2 (a.y+1) (by omega) (by omega)
  have huu := b.valid.2.1
  have hm : (a.y + 1 + a.s (a.y+P.d)) % 2 ≠ 1 := by
    intro he
    apply hi
    refine ⟨by omega, by omega, ?_⟩
    rwa [show a.y + 1 + P.d - 1 = a.y + P.d by omega]
  have hu := a.bit (a.y+P.d-1)
  have hv := a.bit (a.y+P.d)
  have hw := a.bit (a.y+P.d+1)
  unfold ToE
  rw [Nat.add_sub_cancel]
  omega

private theorem slide_middle (h : Slide a b) :
    ∃ u v : Token, (∀ i k, CrossDiff a b i → Token.x i k = u ∨ Token.x i k = v) ∧
      (∀ i, ¬ (DiagE a i ↔ DiagE b i) → Token.e i = u ∨ Token.e i = v) := by
  have hl := h.2.1
  have hu := h.2.2.1
  by_cases hy : b.y = a.y+1
  · refine ⟨.x (a.y+P.d) false, .x (a.y+P.d) true, ?_, ?_⟩
    · intro i k hi
      by_cases hv : i = a.y+P.d
      · subst i
        cases k <;> simp
      exact False.elim (((slide_support h i).2 (by omega)).1 hi)
    · intro i hi
      apply False.elim
      apply hi
      by_cases hv : i = a.y+P.d
      · subst i
        have he := slide_one h hy
        have hf : ToE b (a.y+P.d) := by unfold ToE; rw [← h.1]; exact he
        simp [DiagE, he, hf]
      exact ((slide_support h i).2 (by omega)).2
  · have hy' : b.y = a.y+2 := by omega
    obtain ⟨he,hf⟩ := slide_two h hy'
    refine ⟨.e (a.y+P.d), .e (a.y+P.d+1), ?_, ?_⟩
    · intro i k hi
      by_cases hv : i = a.y+P.d ∨ i = a.y+P.d+1
      · have hn : ¬ ToE a i := hv.elim (fun e => e.symm ▸ he) (fun e => e.symm ▸ hf)
        have hn' : ¬ ToE b i := by unfold ToE; rw [← h.1]; exact hn
        simp [CrossDiff, hn, hn', ← h.1] at hi
      exact False.elim (((slide_support h i).2 (by omega)).1 hi)
    · intro i hi
      by_cases hv : i = a.y+P.d ∨ i = a.y+P.d+1
      · simpa using hv
      exact False.elim (hi ((slide_support h i).2 (by omega)).2)

private theorem slide_short (hg : g ≤ 1) (h : Slide a b) : Short g a b := by
  obtain ⟨u,v,hx,he⟩ := slide_middle h
  refine ⟨[.y false, .y true, .u (far g a.y), .u (far g a.y + 1), u, v], by simp, ?_⟩
  intro tok ht
  cases tok with
  | y k => cases k <;> simp
  | u i => rcases slide_far hg h ht with rfl | rfl <;> simp
  | x i k => simpa using hx i k ht
  | e i => simpa using he i ht
  | f i => exact False.elim (ht (slide_support h i).1)

/-- Every normalization or consecutive attachment step changes at most six
edges in the symmetric difference, for either length of the far line. -/
theorem lower_short (hg : g ≤ 1) (h : Lower a b) : Short g a b := by
  rcases h with ⟨_,ht⟩ | hs
  · exact toggle_short ht
  · exact slide_short hg hs

end A403080.Reach
