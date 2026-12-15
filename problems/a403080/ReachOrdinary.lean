import DiagonalGrid
import ReachEdges

/-!
# The ordinary blocks are connected

Each ordinary block has two slots on its even line. The smaller slot is
odd and the larger is even. Either assignment to the two neighboring odd
lines is possible, and the slots determine all the edges. The path uses
translations by two and one possible exchange at slots 1 and 2.
-/

namespace A403080.Reach

def ox (b : Block) := b.2.2.1.1.headD 0
def oy (b : Block) := b.2.2.1.2

def OSlots (s x y : Nat) : Prop :=
  (1 ≤ x ∧ x < y ∧ y ≤ 2*s ∧ x%2 = 1 ∧ y%2 = 0) ∨
  (1 ≤ y ∧ y < x ∧ x ≤ 2*s ∧ y%2 = 1 ∧ x%2 = 0)

def ODiff (g : Nat) (a b : Block) : Token → Prop
  | .x t _ => t = 0 ∧ ox a ≠ ox b
  | .y _ => oy a ≠ oy b
  | .e t => ¬ ((min (ox a) (oy a) ≤ t ∧ t < max (ox a) (oy a)) ↔
                (min (ox b) (oy b) ≤ t ∧ t < max (ox b) (oy b)))
  | .f t => ¬ (t < 2*a.1+1 ↔ t < 2*b.1+1)
  | .u t => ¬ (t < far g (oy a) ↔ t < far g (oy b))

variable {s x y g : Nat} {b : Block}

private theorem two_slots (s x y : Nat) :
    (∃ i, i ≤ [x].length ∧ Cover 0 (lineSize s true) ([x].insertIdx i y)) ↔
    OSlots s x y := by
  constructor
  · rintro ⟨i, hi, h⟩
    change i ≤ 1 at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · change Cover 0 (2*s) [y,x] at h
      right
      simp only [cover_iff, gaps] at h
      omega
    · change Cover 0 (2*s) [x,y] at h
      left
      simp only [cover_iff, gaps] at h
      omega
  · rintro (h|h)
    · refine ⟨1, Nat.le_refl _, ?_⟩
      change Cover 0 (2*s) [x,y]
      simp only [cover_iff, gaps]
      omega
    · refine ⟨0, Nat.zero_le _, ?_⟩
      change Cover 0 (2*s) [y,x]
      simp only [cover_iff, gaps]
      omega

private theorem singleton_route {t : Nat} {u v : List Nat} (h : Routing [t] u v) :
    (u = [t] ∧ v = []) ∨ (u = [] ∧ v = [t]) := by
  cases h with
  | sendLeft _ h => cases h; exact .inl ⟨rfl,rfl⟩
  | sendRight _ h => cases h; exact .inr ⟨rfl,rfl⟩

private theorem inactive_empty {us : List Nat} (h : Linked false [] us) :
    us = [] := by
  cases us with
  | nil => rfl
  | cons => contradiction

theorem ordinary_shape (h : ordinaryLegal s b) :
    b.2 = (([2*b.1+1], []), (([ox b], oy b), [])) ∧
    2*b.1+1 = far 0 (ox b) ∧ OSlots s (ox b) (oy b) := by
  rcases b with ⟨k, ⟨⟨u,v⟩, ⟨⟨xs,y⟩,ys⟩⟩⟩
  rcases h with ⟨_, hr, hx, ha, hf, _⟩
  simp only [ox, oy] at *
  rcases singleton_route hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have he : ys = [] := inactive_empty hf
    subst ys
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil =>
        refine ⟨rfl, ?_, (two_slots s x y).mp ha⟩
        simp only [Linked, shifted, ite_true] at hx
        change 2*k+1 = far 0 x
        unfold far
        split <;> omega
      | cons => simp [Linked] at hx
  · cases xs with
    | nil =>
      obtain ⟨i, hi, hc⟩ := ha
      have he : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      change Cover 0 (2*s) [y] at hc
      simp only [cover_iff, gaps] at hc
      omega
    | cons => contradiction

private abbrev Node (s : Nat) := {z : Block // ordinaryLegal s z}

private def node (h : OSlots s x y) : Node s := by
  let k := (x-1)/2
  refine ⟨(k, (([2*k+1], []), (([x], y), []))), ?_⟩
  refine ⟨?_, .sendLeft _ .nil, ?_, (two_slots s x y).mpr h, ?_, ?_⟩
  · change Cover 0 (2*s-1) [2*k+1]
    simp only [cover_iff, gaps]
    unfold k
    unfold OSlots at h
    omega
  · change Linked true [2*k+1] [x]
    simp only [Linked, shifted, ite_true]
    unfold k
    unfold OSlots at h
    exact ⟨by omega, trivial⟩
  · exact True.intro
  · change Cover 0 (2*s-2) []
    rw [cover_iff, gaps]
    omega

private theorem node_unique (a : Node s) :
    node (ordinary_shape a.property).2.2 = a := by
  obtain ⟨hs,hf,h⟩ := ordinary_shape a.property
  apply Subtype.ext
  apply Prod.ext
  · change (ox a.val-1)/2 = a.val.1
    unfold far at hf
    split at hf <;> omega
  · change (([2*((ox a.val-1)/2)+1], []), (([ox a.val], oy a.val), [])) = a.val.2
    have hk : (ox a.val-1)/2 = a.val.1 := by
      unfold far at hf
      split at hf <;> omega
    rw [hk]
    exact hs.symm

private def Adj (g : Nat) (a b : Node s) : Prop :=
  ∃ l : List Token, l.length ≤ 6 ∧ ∀ t, ODiff g a.val b.val t → t ∈ l

private theorem moveX {a b : Node s}
    (hx : ox b.val = ox a.val+2) (hy : oy b.val = oy a.val) :
    Path (Adj g) a b := by
  apply Path.step
  refine ⟨[.x 0 false, .x 0 true, .e (ox a.val), .e (ox a.val+1),
    .f (2*a.val.1+1), .f (2*a.val.1+2)], Nat.le_refl _, ?_⟩
  intro t h
  cases t with
  | x t side =>
    have ht : t = 0 := h.1
    subst t
    cases side <;> simp
  | y => exact False.elim (h hy.symm)
  | e t =>
    simp only [ODiff, hx, hy] at h
    have ht : t = ox a.val ∨ t = ox a.val+1 := by omega
    rcases ht with rfl|rfl <;> simp
  | f t =>
    have ha := (ordinary_shape a.property).2.1
    have hb := (ordinary_shape b.property).2.1
    have hh := (ordinary_shape a.property).2.2
    unfold OSlots at hh
    have hk : b.val.1 = a.val.1+1 := by
      unfold far at ha hb
      split at ha <;> split at hb <;> omega
    simp only [ODiff] at h
    have ht : t = 2*a.val.1+1 ∨ t = 2*a.val.1+2 := by omega
    rcases ht with rfl|rfl <;> simp
  | u t =>
    simp only [ODiff, hy] at h
    exact False.elim (h True.intro)

private theorem moveY {a b : Node s}
    (hx : ox b.val = ox a.val) (hy : oy b.val = oy a.val+2) :
    Path (Adj g) a b := by
  apply Path.step
  refine ⟨[.y false, .y true, .e (oy a.val), .e (oy a.val+1),
    .u (far g (oy a.val)), .u (far g (oy a.val)+1)], Nat.le_refl _, ?_⟩
  intro t h
  cases t with
  | x => exact False.elim (h.2 hx.symm)
  | y side => cases side <;> simp
  | e t =>
    simp only [ODiff, hx, hy] at h
    have ht : t = oy a.val ∨ t = oy a.val+1 := by omega
    rcases ht with rfl|rfl <;> simp
  | f t =>
    have ha := (ordinary_shape a.property).2.1
    have hb := (ordinary_shape b.property).2.1
    rw [hx, ← ha] at hb
    simp only [ODiff, hb] at h
    exact False.elim (h True.intro)
  | u t =>
    have hh := (ordinary_shape a.property).2.2
    unfold OSlots at hh
    have hk : far g (oy b.val) = far g (oy a.val)+2 := by
      unfold far
      split <;> split <;> omega
    simp only [ODiff, hk] at h
    have ht : t = far g (oy a.val) ∨ t = far g (oy a.val)+1 := by omega
    rcases ht with rfl|rfl <;> simp

private theorem swap12 (hg : g ≤ 1) (h : OSlots s 1 2) (k : OSlots s 2 1) :
    Path (Adj g) (node h) (node k) := by
  apply Path.step
  refine ⟨[.x 0 false, .x 0 true, .y false, .y true, .u 1, .u 2], Nat.le_refl _, ?_⟩
  intro t ht
  cases t with
  | x t side =>
    have he : t = 0 := ht.1
    subst t
    cases side <;> simp
  | y side => cases side <;> simp
  | e => exact False.elim (ht Iff.rfl)
  | f => exact False.elim (ht Iff.rfl)
  | u t =>
    change ¬ (t < far g 2 ↔ t < far g 1) at ht
    have he : t = 1 ∨ t = 2 := by
      unfold far at ht
      split at ht <;> split at ht <;> omega
    rcases he with rfl|rfl <;> simp

private theorem from_base (hg : g ≤ 1) (base : OSlots s 1 2)
    (h : OSlots s x y) : Path (Adj g) (node base) (node h) := by
  suffices ∀ d x y, x+y = d → ∀ h : OSlots s x y, Path (Adj g) (node base) (node h) from
    this _ x y rfl h
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x y hd h
    have hx (hk : OSlots s (x-2) y) (hx : 2 ≤ x) :
        Path (Adj g) (node base) (node h) := by
      have hp := ih (x-2+y) (by omega) _ _ rfl hk
      exact hp.trans (moveX (show x = x-2+2 by omega) rfl)
    have hy (hk : OSlots s x (y-2)) (hy : 2 ≤ y) :
        Path (Adj g) (node base) (node h) := by
      have hp := ih (x+(y-2)) (by omega) _ _ rfl hk
      exact hp.trans (moveY rfl (show y = y-2+2 by omega))
    rcases h with h|h
    · by_cases he : x = 1
      · by_cases he' : y = 2
        · subst x y
          exact .refl _
        · exact hy (.inl (by omega)) (by omega)
      · exact hx (.inl (by omega)) (by omega)
    · by_cases he : y = 1
      · by_cases he' : x = 2
        · subst x y
          exact swap12 hg base (.inr h)
        · exact hx (.inr (by omega)) (by omega)
      · exact hy (.inr (by omega)) (by omega)

/-- Every ordinary block can be changed into every other one by
steps accounting for at most six changed edge tokens. -/
theorem ordinary_path {s g : Nat} (hg : g ≤ 1) (a b : {z : Block // ordinaryLegal s z}) :
    Path (fun u v : {z : Block // ordinaryLegal s z} =>
      ∃ l : List Token, l.length ≤ 6 ∧ ∀ t, ODiff g u.val v.val t → t ∈ l) a b := by
  have ha := (ordinary_shape a.property).2.2
  have hb := (ordinary_shape b.property).2.2
  have base : OSlots s 1 2 := by
    unfold OSlots at ha ⊢
    omega
  have hp := (from_base hg base ha).symm.trans (from_base hg base hb)
  rw [node_unique a, node_unique b] at hp
  exact hp

end A403080.Reach
