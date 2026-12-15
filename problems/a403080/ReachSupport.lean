import ReachIndex

/-! A finite support has size at most six when some list of at most
six entries contains it. Repetitions or superfluous entries cannot
decrease the bound. The support here is the symmetric difference of
the two original edge sets, with no reference to routes or labels. -/
namespace A403080.Reach

def Small {α : Type} (P : α → Prop) : Prop :=
  ∃ l : List α, l.length ≤ 6 ∧ ∀ a, P a → a ∈ l

abbrev Edge := Sum Across Along

def present {n : Nat} (b : Board n) : Edge → Prop
  | .inl e => hasX b e
  | .inr e => hasD b e

def Flip {n : Nat} (a b : Board n) : Prop :=
  a ≠ b ∧ Small (changed (present a) (present b))

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → β}

theorem Indexes.inverse [Nonempty α] (h : Indexes P Q f) :
    ∃ g : β → α, Indexes Q P g := by
  classical
  let g (y : β) := if hy : Q y then Classical.choose (h.onto y hy)
    else Classical.choice (inferInstance : Nonempty α)
  have hg (y) (hy : Q y) : P (g y) ∧ f (g y) = y := by
    simp only [g, dite_eq_left hy]
    exact Classical.choose_spec (h.onto y hy)
  refine ⟨g,fun y hy => (hg y hy).1, ?_, ?_⟩
  · intro x y hx hy he
    exact (hg x hx).2.symm.trans ((congrArg f he).trans (hg y hy).2)
  · intro a ha
    have hx := h.maps _ ha
    exact ⟨f a,hx,h.inj _ _ (hg _ hx).1 ha (hg _ hx).2⟩

theorem Indexes.small (h : Indexes P Q f) (hp : Small P) : Small Q := by
  obtain ⟨l,hl,hs⟩ := hp
  refine ⟨l.map f, by simpa using hl, ?_⟩
  intro y hy
  obtain ⟨a,ha,he⟩ := h.onto y hy
  exact List.mem_map.mpr ⟨a,hs a ha,he⟩

variable {n i : Nat} {xs : List Nat} {b c : Board n}

theorem small_iff
    (hx : ∃ f : Across → Addr, Indexes (changed (hasX b) (hasX c))
      (fun t => used i xs b c t ∧ isX (tok t)) f)
    (hd : ∃ f : Addr → Along, Indexes (fun t => used i xs b c t ∧ ¬ isX (tok t))
      (changed (hasD b) (hasD c)) f) :
    Small (changed (present b) (present c)) ↔ Small (used i xs b c) := by
  obtain ⟨f,hf⟩ := hx
  obtain ⟨d,hd⟩ := hd
  letI : Nonempty Addr := ⟨.inl (.y true)⟩
  obtain ⟨g,hg⟩ := hd.inverse
  have h : Indexes (changed (present b) (present c)) (used i xs b c) (Sum.elim f g) := by
    constructor
    · rintro (x|x) hx
      · exact (hf.maps x hx).1
      · exact (hg.maps x hx).1
    · rintro (x|x) (y|y) hx hy eq
      · exact congrArg Sum.inl (hf.inj x y hx hy eq)
      · change f x = g y at eq
        exact ((hg.maps y hy).2 (eq ▸ (hf.maps x hx).2)).elim
      · change g x = f y at eq
        exact ((hg.maps x hx).2 (eq.symm ▸ (hf.maps y hy).2)).elim
      · exact congrArg Sum.inr (hg.inj x y hx hy eq)
    · intro t ht
      by_cases hh : isX (tok t)
      · obtain ⟨a,ha,he⟩ := hf.onto t ⟨ht,hh⟩
        exact ⟨.inl a,ha,he⟩
      · obtain ⟨a,ha,he⟩ := hg.onto t ⟨ht,hh⟩
        exact ⟨.inr a,ha,he⟩
  obtain ⟨_,hinv⟩ := h.inverse
  exact ⟨h.small,hinv.small⟩

end A403080.Reach
