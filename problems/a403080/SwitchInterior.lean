import SwitchBits

namespace A403080.Switch

private theorem pick_split {ts : List Nat} {as : List Bool}
    (h : as.length = ts.length) (us : List Nat) (bs : List Bool) :
    pick (ts ++ us) (as ++ bs) = pick ts as ++ pick us bs := by
  induction ts generalizing as with
  | nil => cases as <;> simp [pick] at h ⊢
  | cons t ts ih =>
    cases as with
    | nil => simp at h
    | cons a as =>
      simp at h
      cases a <;> simp [pick, ih h]

private theorem finish_change {n m : Nat} (h : n%2 ≠ m%2) :
    complete m = !complete n := by
  by_cases hn : n%2 = 0 <;> simp [complete, hn] <;> omega

private theorem finish_cancel {n m : Nat} (h : n%2 ≠ m%2) (a : Bool) :
    complete ((!a).toNat + m) = complete (a.toNat + n) := by
  cases a <;> simp [complete] <;> omega

private theorem ends_flip {lo hi n m t v : Nat} {f g : Nat → Nat} (c : Bool)
    (hl : lo ≤ t) (hu : t ≤ hi) (hn : n%2 ≠ m%2)
    (hf : ∀ y, if t < y then f y % 2 ≠ g y % 2 else f y = g y) :
    let p := expand lo hi n f v c
    expand lo hi m g v c =
      (if t < p.2.2 then !p.1 else p.1, if t < p.2.2 then p.2.1 else !p.2.1, p.2.2) := by
  by_cases h : v ≤ lo
  · have h1 : ¬ t < v := by omega
    have he : complete (c.toNat + m) = !complete (c.toNat + n) :=
      finish_change (by omega)
    simp [expand, h, h1, he]
  by_cases h' : hi < v
  · have h1 : t < v := by omega
    have he : complete (m + c.toNat) = !complete (n + c.toNat) :=
      finish_change (by omega)
    simp [expand, h, h', h1, he]
  let y := if c then mate lo v else v
  have hy := hf y
  by_cases h1 : t < y
  · rw [ite_eq_left h1] at hy
    have he : complete (y + g y) = !complete (y + f y) := finish_change (by omega)
    simp only [expand, ite_eq_right h, ite_eq_right h']
    rw [ite_eq_left h1, ite_eq_left h1, he, finish_cancel hn]
  · rw [ite_eq_right h1] at hy
    have he : complete ((complete (y + f y)).toNat + m) =
        !complete ((complete (y + f y)).toNat + n) := finish_change (by omega)
    simp only [expand, ite_eq_right h, ite_eq_right h']
    rw [ite_eq_right h1, ite_eq_right h1, ← hy, he]

/-- Flipping a selected interior bit preserves the attachment y. Precisely one
endpoint flips with it, determined by the strict test start l t < y. The
identity holds even before restricting to the valid words in route_bijection. -/
theorem interior_flip (l : Bool) (x t u v : Nat) (ts us : List Nat)
    (as bs : List Bool) (b c : Bool)
    (ha : as.length = ts.length) (hl : start l x ≤ start l t) (hu : start l t ≤ start l u) :
    let xs := x :: ((ts ++ t :: us) ++ [u])
    ∃ (a d : Bool) (y : Nat),
      decode l xs (([true],v), (as ++ b :: bs) ++ [c]) =
        (a :: ((as ++ b :: bs) ++ [d]), y) ∧
      decode l xs (([true],v), (as ++ (!b) :: bs) ++ [c]) =
        ((if start l t < y then !a else a) ::
          ((as ++ (!b) :: bs) ++ [if start l t < y then d else !d]), y) := by
  let mid := pick (ts ++ t :: us) (as ++ b :: bs)
  let mid' := pick (ts ++ t :: us) (as ++ (!b) :: bs)
  have hn : mid.length%2 ≠ mid'.length%2 := by
    cases b <;> simp [mid, mid', pick_split ha, pick] <;> omega
  have hf (y : Nat) : if start l t < y then before l mid y % 2 ≠ before l mid' y % 2
      else before l mid y = before l mid' y := by
    by_cases h : start l t < y <;> cases b <;>
      simp [before, mid, mid', pick_split ha, pick, h] <;> omega
  have h := ends_flip (v := v) c hl hu hn hf
  dsimp only [mid, mid'] at h
  simp only [decode_pair, h]
  exact ⟨_, _, _, rfl, rfl⟩

/-- The last bit changes both endpoints outside the middle interval.
Inside, it selects one of two adjacent attachment positions. Comparing
the settings false and true suffices since every flip is its own inverse. -/
theorem last_flip (l : Bool) (x u v : Nat) (ts : List Nat) (bs : List Bool) :
    let xs := x :: (ts ++ [u])
    let off := decode l xs (([true],v), bs ++ [false])
    let on := decode l xs (([true],v), bs ++ [true])
    if v ≤ start l x ∨ start l u < v then
      ∃ a d : Bool, off = (a :: (bs ++ [d]), v) ∧ on = ((!a) :: (bs ++ [!d]), v)
    else off.2 = v ∧ on.2 = mate (start l x) v ∧ (on.2+1 = v ∨ v+1 = on.2) := by
  simp only [decode_pair]
  by_cases h : v ≤ start l x
  · rw [ite_eq_left (Or.inl h)]
    simp only [expand, ite_eq_left h]
    refine ⟨_, _, rfl, ?_⟩
    simp only [List.cons.injEq, List.append_cancel_left_eq, Prod.mk.injEq, and_true,
      true_and, Bool.not_false, Bool.toNat_false, Bool.toNat_true]
    exact finish_change (by omega)
  by_cases k : start l u < v
  · rw [ite_eq_left (Or.inr k)]
    simp only [expand, ite_eq_right h, ite_eq_left k]
    refine ⟨_, _, rfl, ?_⟩
    simp only [List.cons.injEq, Prod.mk.injEq, and_true,
      Bool.not_false, Bool.toNat_false, Bool.toNat_true]
    exact finish_change (by omega)
  simp [expand, h, k, mate]
  split <;> omega

end A403080.Switch
