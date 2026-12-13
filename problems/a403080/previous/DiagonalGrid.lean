import Init

/-!
# Perfect matchings on the diagonal grid (OEIS A403080)

The maximum count is due to Aarush Vankadari and Neon, following the
conjecture of Dawid Ryłko. See PROOF.md and PENULTIMATE.md in this directory.

Main results in namespace A403080 (at the end of this file)
* maximum counts the boards attaining the upper bound.
* uniform counts boards with prescribed marks on one odd line.
* penultimate counts the boards with two fewer diagonal edges.

Board stores the actual edges in diagonal coordinates. Counts is a finite
cardinality witness. Entry n k c says that exactly c boards of side 2n
have 2k diagonal edges. The results use no imported combinatorics library.

The argument first constrains the numbers of marks and then counts the
local choices. For the reverse direction, realize builds the edges from
those choices. Board.extract_inj and the two correspondence theorems
establish the bijections needed to count boards.
-/

/-! ## Board coordinates, coverings and the two highest levels -/

namespace A403080

/- One-based positions in a diagonal line. Line d is indexed by 2n + j - i.
The endpoints 0 and 4n are empty lines used only as boundaries. -/
def width (n d : Nat) := min d (4*n-d)
def vertex (n d t : Nat) : Nat × Nat := (t + (2*n-d), t + (d-2*n))

theorem vertex_bounds {n d t : Nat} (hd : d ≤ 4*n) :
    1 ≤ t ∧ t ≤ width n d ↔
    1 ≤ (vertex n d t).1 ∧ (vertex n d t).1 ≤ 2*n ∧
    1 ≤ (vertex n d t).2 ∧ (vertex n d t).2 ≤ 2*n := by
  simp only [vertex, width]
  omega

theorem vertex_inverse {n i j : Nat} (hi : 1 ≤ i) (hi' : i ≤ 2*n)
    (hj : 1 ≤ j) (hj' : j ≤ 2*n) :
    let d := 2*n + j - i
    let t := min i j
    1 ≤ d ∧ d < 4*n ∧ 1 ≤ t ∧ t ≤ width n d ∧ vertex n d t = (i,j) := by
  simp only [width, vertex, Prod.mk.injEq]
  omega

theorem line_inverse {n d t : Nat} :
    let v := vertex n d t
    2*n + v.2 - v.1 = d ∧ min v.1 v.2 = t := by
  simp only [vertex]
  omega

def stepAlong (v w : Nat × Nat) : Prop := w.1 = v.1 + 1 ∧ w.2 = v.2 + 1
def stepAcross (v w : Nat × Nat) : Prop :=
  (w.1 = v.1 ∧ w.2 = v.2+1) ∨ (v.1 = w.1+1 ∧ v.2 = w.2)

theorem along_iff {n d e t u : Nat} :
    stepAlong (vertex n d t) (vertex n e u) ↔ e = d ∧ u = t+1 := by
  simp only [stepAlong, vertex]
  omega

theorem across_iff {n d e t u : Nat} :
    stepAcross (vertex n d t) (vertex n e u) ↔
    e = d+1 ∧ (if d < 2*n then u = t ∨ u = t+1 else t = u ∨ t = u+1) := by
  simp only [stepAcross, vertex]
  split <;> omega

theorem odd_width {n i : Nat} (hi : i < 2*n) :
    width n (2*i+1) = 2 * min (i+1) (2*n-i) - 1 := by
  unfold width
  omega

theorem middle_width {n k : Nat} (hk : k < n) :
    width n (4*k+2) = 2 * min (2*k+1) (2*n-(2*k+1)) := by
  unfold width
  omega

/-- An odd position on either neighboring odd line is determined by the
chosen position on the middle line. This includes the corner lines. -/
theorem one_neighbor {s t : Nat} (ht : 1 ≤ t) (hb : t ≤ 2*s) (shorter : Bool) :
    ∃ u : Nat, (1 ≤ u ∧ u ≤ (if shorter then 2*s-1 else 2*s+1) ∧ u%2=1 ∧
      (if shorter then t=u ∨ t=u+1 else u=t ∨ u=t+1)) ∧
      ∀ v : Nat, 1 ≤ v → v ≤ (if shorter then 2*s-1 else 2*s+1) → v%2=1 →
      (if shorter then t=v ∨ t=v+1 else v=t ∨ v=t+1) → v = u := by
  cases shorter
  · refine ⟨if t%2=1 then t else t+1, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    constructor
    · split <;> omega
    · intro v a b c d
      split <;> omega
  · refine ⟨if t%2=1 then t else t-1, ?_⟩
    simp only [ite_true]
    constructor
    · split <;> omega
    · intro v a b c d
      split <;> omega

/-- A literal cover of positions a+1 through w. Mark the next position for a
grid edge or lay a diagonal pair on the next two positions. -/
inductive Cover : Nat → Nat → List Nat → Prop where
  | done (a : Nat) : Cover a a []
  | mark {a w xs} : Cover (a+1) w xs → Cover a w ((a+1)::xs)
  | pair {a w xs} : Cover (a+2) w xs → Cover a w xs

def gaps (a w : Nat) : List Nat → Prop
  | [] => a ≤ w ∧ (w-a)%2=0
  | t::ts => a < t ∧ (t-a)%2=1 ∧ gaps t w ts

theorem cover_iff (a w : Nat) (xs : List Nat) :
    Cover a w xs ↔ gaps a w xs := by
  constructor
  · intro h
    induction h with
    | done a => simp [gaps]
    | mark h ih => simp [gaps, ih]
    | @pair a w xs h ih =>
      cases xs with
      | nil => simp only [gaps] at ih ⊢; omega
      | cons x xs =>
        simp only [gaps] at ih ⊢
        exact ⟨by omega, by omega, ih.2.2⟩
  · intro hg
    induction h : w-a using Nat.strongRecOn generalizing a xs with
    | ind k ih =>
      cases xs with
      | nil =>
        simp only [gaps] at hg
        by_cases eq : a=w
        · subst w
          exact .done _
        · apply Cover.pair
          exact ih (w-(a+2)) (by omega) (a+2) [] (by simp only [gaps]; omega) rfl
      | cons t ts =>
        simp only [gaps] at hg
        have lim : ∀ (b : Nat) (ys : List Nat), gaps b w ys → b ≤ w := by
          intro b ys
          induction ys generalizing b with
          | nil => exact fun h' => h'.1
          | cons z zs hi =>
            simp only [gaps]
            intro h'
            exact Nat.le_trans (Nat.le_of_lt h'.1) (hi z h'.2.2)
        have ht := lim t ts hg.2.2
        by_cases eq : t=a+1
        · subst t
          apply Cover.mark
          exact ih (w-(a+1)) (by omega) (a+1) ts hg.2.2 rfl
        · apply Cover.pair
          exact ih (w-(a+2)) (by omega) (a+2) (t::ts) (by simp only [gaps]; exact ⟨by omega, by omega, hg.2.2⟩) rfl

theorem cover_parity {a w : Nat} {xs : List Nat} (h : Cover a w xs) :
    (a+xs.length)%2 = w%2 := by
  induction h with
  | done a => simp
  | mark h ih => simp only [List.length_cons]; omega
  | pair h ih => omega

/-- A set of selected grid edges in diagonal coordinates. Endpoints on
each line appear in increasing order. -/
structure CutData (n : Nat) where
  marks : Nat → List Nat
  cut : Nat → Nat
  first : cut 0 = 0
  last : cut (4*n-1) = 0
  count : ∀ d, 1 ≤ d → d < 4*n → (marks d).length = cut (d-1) + cut d
  fill : ∀ d, 1 ≤ d → d < 4*n → Cover 0 (width n d) (marks d)

namespace CutData

variable {n : Nat} (c : CutData n)

theorem cut_parity (d : Nat) (hd : d < 4*n) :
    c.cut d % 2 = if d%4=1 ∨ d%4=2 then 1 else 0 := by
  induction d with
  | zero => simp [c.first]
  | succ k ih =>
    have prev := ih (by omega)
    have hp := cover_parity (c.fill (k+1) (by omega) hd)
    rw [c.count (k+1) (by omega) hd] at hp
    simp only [Nat.add_sub_cancel, width] at hp
    split at prev <;> split <;> omega

def loads : List Nat := (List.range (2*n)).map fun i => (c.marks (2*i+1)).length

theorem loads_length : c.loads.length = 2*n := by simp [loads]

theorem loads_odd {x : Nat} (hx : x ∈ c.loads) : x%2=1 := by
  simp only [loads, List.mem_map, List.mem_range] at hx
  obtain ⟨i,hi,rfl⟩ := hx
  have hp := cover_parity (c.fill (2*i+1) (by omega) (by omega))
  unfold width at hp
  omega

theorem active_unique {i : Nat} (hi : i < 2*n)
    (hm : (c.marks (2*i+1)).length = 1) :
    (c.cut (2*i), c.cut (2*i+1)) =
      if i%2=0 then (0,1) else (1,0) := by
  have h₁ := c.cut_parity (2*i) (by omega)
  have h₂ := c.cut_parity (2*i+1) (by omega)
  rw [c.count _ (by omega) (by omega)] at hm
  simp only [Nat.add_sub_cancel] at hm
  split <;> simp only [Prod.mk.injEq] <;> split at h₁ <;> split at h₂ <;> omega

end CutData

end A403080

/-!
Every grid edge meets one odd line, so the total number of grid edges
is the sum of the mark counts on the odd lines. Cut parity determines
the ordinary triples and the possible deviations from them.
-/

namespace A403080.CutData

variable {n : Nat} (c : CutData n)

private def prefixSum (f : Nat → Nat) (m : Nat) :=
  ((List.range m).map f).sum

private theorem prefix_succ (f : Nat → Nat) (m : Nat) :
    prefixSum f (m+1) = prefixSum f m + f m := by
  simp [prefixSum, List.range_succ, List.sum_append]

private theorem lower_bound (f : Nat → Nat) (m : Nat)
    (ho : ∀ i, i < m → f i % 2 = 1) : m ≤ prefixSum f m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have ht := ih (fun i hi => ho i (by omega))
    have hk := ho k (by omega)
    rw [prefix_succ]
    omega

private theorem at_bound (f : Nat → Nat) (m : Nat)
    (ho : ∀ i, i < m → f i % 2 = 1) (hs : prefixSum f m = m) :
    ∀ i, i < m → f i = 1 := by
  induction m with
  | zero => intro i hi; omega
  | succ k ih =>
    have ht : ∀ i, i < k → f i % 2 = 1 := fun i hi => ho i (by omega)
    have hlo := lower_bound f k ht
    have hk := ho k (by omega)
    rw [prefix_succ] at hs
    intro i hi
    by_cases he : i = k
    · subst i
      omega
    · exact ih ht (by omega) i (by omega)

private theorem two_above (f : Nat → Nat) (m : Nat)
    (ho : ∀ i, i < m → f i % 2 = 1) (hs : prefixSum f m = m + 2) :
    ∃ i, i < m ∧ f i = 3 ∧ ∀ j, j < m → j ≠ i → f j = 1 := by
  induction m with
  | zero => simp [prefixSum] at hs
  | succ k ih =>
    have ht : ∀ i, i < k → f i % 2 = 1 := fun i hi => ho i (by omega)
    have hlo := lower_bound f k ht
    have hk := ho k (by omega)
    rw [prefix_succ] at hs
    by_cases he : f k = 3
    · refine ⟨k, by omega, he, ?_⟩
      intro j hj hne
      exact at_bound f k ht (by omega) j (by omega)
    · obtain ⟨i, hi, h3, hrest⟩ := ih ht (by omega)
      refine ⟨i, by omega, h3, ?_⟩
      intro j hj hne
      by_cases hjk : j = k
      · subst j
        omega
      · exact hrest j (by omega) hne

theorem odd_line_parity (i : Nat) (hi : i < 2*n) :
    (c.marks (2*i+1)).length % 2 = 1 := by
  apply c.loads_odd
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-- The sum over the odd lines counts each cut exactly once.
The two boundary cuts have count zero. -/
theorem loads_eq_cut_sum :
    c.loads.sum = ((List.range (4*n)).map c.cut).sum := by
  have step (m : Nat) (hm : m ≤ 2*n) :
      prefixSum (fun i => (c.marks (2*i+1)).length) m = prefixSum c.cut (2*m) := by
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [prefix_succ, ih (by omega), Nat.mul_succ, prefix_succ, prefix_succ,
        c.count _ (by omega) (by omega), Nat.add_sub_cancel, Nat.add_assoc]
  have eq := step (2*n) (by omega)
  rw [show 2*(2*n) = 4*n by omega] at eq
  exact eq

theorem loads_lower : 2*n ≤ c.loads.sum :=
  lower_bound (fun i => (c.marks (2*i+1)).length) (2*n) c.odd_line_parity

theorem maximum_marks (hs : c.loads.sum = 2*n) :
    ∀ i, i < 2*n → (c.marks (2*i+1)).length = 1 :=
  at_bound (fun i => (c.marks (2*i+1)).length) (2*n) c.odd_line_parity hs

/-- Exactly one odd line has three marks and every other odd line has one. -/
theorem penultimate_marks (hs : c.loads.sum = 2*n + 2) :
    ∃ i, i < 2*n ∧ (c.marks (2*i+1)).length = 3 ∧
      ∀ j, j < 2*n → j ≠ i → (c.marks (2*j+1)).length = 1 :=
  two_above (fun i => (c.marks (2*i+1)).length) (2*n) c.odd_line_parity hs

/-- Every maximum triple has exactly its two internal cuts occupied. -/
theorem maximum_cuts (hs : c.loads.sum = 2*n) (k : Nat) (hk : k < n) :
    c.cut (4*k) = 0 ∧ c.cut (4*k+1) = 1 ∧
    c.cut (4*k+2) = 1 ∧ c.cut (4*k+3) = 0 := by
  have he := c.active_unique (i := 2*k) (by omega)
    (c.maximum_marks hs (2*k) (by omega))
  have ho := c.active_unique (i := 2*k+1) (by omega)
    (c.maximum_marks hs (2*k+1) (by omega))
  rw [ite_eq_left (by omega), Prod.mk.injEq] at he
  rw [ite_eq_right (by omega), Prod.mk.injEq] at ho
  rw [show 2*(2*k) = 4*k by omega] at he
  rw [show 2*(2*k+1) = 4*k+2 by omega] at ho
  exact ⟨he.1, he.2, ho.1, ho.2⟩

/-- For a prescription on line i, all other odd lines use the active cut. -/
theorem other_cuts (i : Nat)
    (hrest : ∀ j, j < 2*n → j ≠ i → (c.marks (2*j+1)).length = 1) :
    ∀ j, j < 2*n → j ≠ i →
      (c.cut (2*j), c.cut (2*j+1)) = if j%2=0 then (0,1) else (1,0) :=
  fun j hj hne => c.active_unique hj (hrest j hj hne)

/-- On a line with three marks the two extra crossings occur on one cut.
All other lines keep their single active crossing. -/
theorem penultimate_cuts (hs : c.loads.sum = 2*n + 2) :
    ∃ i, i < 2*n ∧ (c.marks (2*i+1)).length = 3 ∧
      (if i%2=0 then
        (c.cut (2*i), c.cut (2*i+1)) = (0,3) ∨
        (c.cut (2*i), c.cut (2*i+1)) = (2,1)
      else
        (c.cut (2*i), c.cut (2*i+1)) = (3,0) ∨
        (c.cut (2*i), c.cut (2*i+1)) = (1,2)) ∧
      ∀ j, j < 2*n → j ≠ i →
        (c.cut (2*j), c.cut (2*j+1)) = if j%2=0 then (0,1) else (1,0) := by
  obtain ⟨i, hi, h3, hrest⟩ := c.penultimate_marks hs
  refine ⟨i, hi, h3, ?_, c.other_cuts i hrest⟩
  have hp := c.cut_parity (2*i) (by omega)
  rw [c.count _ (by omega) (by omega), Nat.add_sub_cancel] at h3
  simp only [Prod.mk.injEq]
  split at hp <;> split <;> omega

end A403080.CutData

namespace A403080

/-- Every position t in the interval (a,w] is either a marked position
or the start or end of one diagonal edge. Outside the interval all
three multiplicities are zero. Each entry d of ds represents (d,d+1). -/
def ExactTiles (a w : Nat) (xs ds : List Nat) : Prop :=
  ∀ t : Nat, xs.count t + ds.count t + ds.count (t-1) =
    if a < t ∧ t ≤ w then 1 else 0

namespace ExactTiles

variable {a w : Nat} {xs ds : List Nat}

theorem mark_bounds (h : ExactTiles a w xs ds) {t : Nat} (ht : t ∈ xs) :
    a < t ∧ t ≤ w := by
  have hv := h t
  have hx := List.count_pos_iff.mpr ht
  split at hv <;> omega

theorem edge_bounds (h : ExactTiles a w xs ds) {t : Nat} (ht : t ∈ ds) :
    a < t ∧ t < w := by
  have hv := h t
  have hu := h (t+1)
  rw [Nat.add_sub_cancel] at hu
  have hd := List.count_pos_iff.mpr ht
  split at hv <;> split at hu <;> omega

theorem mark_step (ha : a < w) :
    ExactTiles a w ((a+1)::xs) ds ↔ ExactTiles (a+1) w xs ds := by
  unfold ExactTiles
  simp only [List.count_cons, beq_iff_eq]
  constructor <;> intro h t <;> specialize h t <;> grind

theorem pair_step (ha : a+2 ≤ w) :
    ExactTiles a w xs ((a+1)::ds) ↔ ExactTiles (a+2) w xs ds := by
  unfold ExactTiles
  simp only [List.count_cons, beq_iff_eq]
  constructor <;> intro h t <;> specialize h t <;> grind

/-- Counts determine the set of diagonal edges, independently of their order. -/
theorem perm {es : List Nat} (hd : ExactTiles a w xs ds)
    (he : ExactTiles a w xs es) : ds.Perm es := by
  apply List.perm_iff_count.mpr
  intro t
  induction t with
  | zero =>
    have h := (hd 0).trans (he 0).symm
    simp only [Nat.zero_sub] at h
    omega
  | succ t ih =>
    have h := (hd (t+1)).trans (he (t+1)).symm
    rw [Nat.add_sub_cancel] at h
    omega

theorem unique {es : List Nat} (hd : ExactTiles a w xs ds)
    (he : ExactTiles a w xs es)
    (sd : ds.Pairwise (· < ·)) (se : es.Pairwise (· < ·)) : ds = es :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => by omega) sd se (hd.perm he)

/-- Removing the leftmost tile recovers the recursive cover relation. -/
theorem to_cover (h : ExactTiles a w xs ds) (ha : a ≤ w)
    (hs : xs.Pairwise (· < ·)) : Cover a w xs := by
  induction hn : w-a using Nat.strongRecOn generalizing a xs ds with
  | ind n ih =>
    by_cases hend : a = w
    · have hnil : xs = [] := List.eq_nil_iff_forall_not_mem.mpr
        (fun _ hx => by have := h.mark_bounds hx; omega)
      rw [hnil, hend]
      exact .done _
    by_cases hm : a+1 ∈ xs
    · cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨hlt, hs'⟩ := List.pairwise_cons.mp hs
        have hx := h.mark_bounds (List.mem_cons.mpr (Or.inl rfl))
        have heq : x = a+1 := by
          rcases List.mem_cons.mp hm with he | he
          · exact he.symm
          · have := hlt _ he
            omega
        subst x
        apply Cover.mark
        exact ih (w-(a+1)) (by omega)
          ((mark_step (a := a) (w := w) (by omega)).mp h) (by omega) hs' rfl
    · have hd : a+1 ∈ ds := by
        have hv := h (a+1)
        rw [Nat.add_sub_cancel, List.count_eq_zero.mpr hm] at hv
        have hzero : a ∉ ds := fun ha' => by have := h.edge_bounds ha'; omega
        rw [List.count_eq_zero.mpr hzero] at hv
        exact List.count_pos_iff.mp (by split at hv <;> omega)
      have hw := h.edge_bounds hd
      have h' : ExactTiles a w xs ((a+1)::ds.erase (a+1)) := by
        intro t
        have p := List.perm_cons_erase hd
        rw [← p.count_eq, ← p.count_eq, h t]
      apply Cover.pair
      exact ih (w-(a+2)) (by omega)
        ((pair_step (a := a) (w := w) (by omega)).mp h') (by omega) hs rfl

end ExactTiles

theorem Cover.tiling {a w : Nat} {xs : List Nat} (h : Cover a w xs) :
    a ≤ w ∧ xs.Pairwise (· < ·) ∧
      ∃ ds : List Nat, ds.Pairwise (· < ·) ∧ ExactTiles a w xs ds ∧
        a + xs.length + 2*ds.length = w := by
  induction h with
  | done a =>
    refine ⟨Nat.le_refl _, by simp, [], by simp, ?_, by simp⟩
    intro t
    simp
  | @mark a w xs _ ih =>
    obtain ⟨haw, hs, ds, sd, hd, he⟩ := ih
    refine ⟨by omega, List.pairwise_cons.mpr ⟨fun _ hx => (hd.mark_bounds hx).1, hs⟩,
      ds, sd, (ExactTiles.mark_step (by omega)).mpr hd, ?_⟩
    rw [List.length_cons]
    omega
  | @pair a w xs _ ih =>
    obtain ⟨haw, hs, ds, sd, hd, he⟩ := ih
    refine ⟨by omega, hs, (a+1)::ds, List.pairwise_cons.mpr ⟨?_, sd⟩,
      (ExactTiles.pair_step haw).mpr hd, ?_⟩
    · intro d hd'
      have := hd.edge_bounds hd'
      omega
    · rw [List.length_cons]
      omega

theorem cover_exact_iff {a w : Nat} {xs : List Nat} :
    Cover a w xs ↔ a ≤ w ∧ xs.Pairwise (· < ·) ∧
      ∃ ds : List Nat, ds.Pairwise (· < ·) ∧ ExactTiles a w xs ds ∧
        ∀ es : List Nat, es.Pairwise (· < ·) → ExactTiles a w xs es → ds = es := by
  constructor
  · intro h
    obtain ⟨ha, hs, ds, sd, hd, _⟩ := h.tiling
    exact ⟨ha, hs, ds, sd, hd, fun _ se he => hd.unique he sd se⟩
  · rintro ⟨ha, hs, _, _, hd, _⟩
    exact hd.to_cover ha hs

end A403080

namespace A403080

/-- Endpoints of grid edges incident to line d, separated by the side
from which the edge comes. Positions are counted with multiplicity. -/
def cutMarks (across : Nat → List (Nat × Nat)) (d : Nat) : List Nat :=
  (across (d-1)).map Prod.snd ++ (across d).map Prod.fst

/-- A perfect matching given by its actual edges in diagonal coordinates.

An entry (t,u) in across d joins position t on line d to position u on
line d+1. An entry t in along d joins positions t and t+1 on line d.
The lists are ordered by starting position. The degree equation at every
position enforces coverage exactly once, including zero occurrences
outside the board. -/
structure Board (n : Nat) where
  across : Nat → List (Nat × Nat)
  along : Nat → List Nat
  across_order : ∀ d, (across d).Pairwise (fun a b => a.1 < b.1)
  along_order : ∀ d, (along d).Pairwise (· < ·)
  adjacent : ∀ d, ∀ p ∈ across d,
    stepAcross (vertex n d p.1) (vertex n (d+1) p.2)
  exactTiles : ∀ d, ExactTiles 0 (width n d) (cutMarks across d) (along d)

namespace Board

variable {n : Nat} (b : Board n)

def marks (d : Nat) : List Nat := (cutMarks b.across d).mergeSort

theorem marks_perm (d : Nat) :
    (b.marks d).Perm (cutMarks b.across d) :=
  List.mergeSort_perm _ _

theorem marks_length (d : Nat) :
    (b.marks d).length = (b.across (d-1)).length + (b.across d).length := by
  rw [(b.marks_perm d).length_eq]
  simp [cutMarks]

theorem exact_marks (d : Nat) :
    ExactTiles 0 (width n d) (b.marks d) (b.along d) := by
  intro t
  rw [(b.marks_perm d).count_eq]
  exact b.exactTiles d t

private theorem unique_positions (xs : List Nat) (h : ∀ t, xs.count t ≤ 1) :
    xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons]
    constructor
    · intro hm
      have hx := h x
      have hp := List.count_pos_iff.mpr hm
      simp at hx
      omega
    · apply ih
      intro t
      have ht := h t
      rw [List.count_cons] at ht
      omega

theorem marks_nodup (d : Nat) : (b.marks d).Nodup := by
  apply unique_positions
  intro t
  have h := b.exact_marks d t
  split at h <;> omega

theorem marks_order (d : Nat) : (b.marks d).Pairwise (· < ·) := by
  have hw : (b.marks d).Pairwise (· ≤ ·) := by
    have hp := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by intros; simp_all; omega) (by intros; simp; omega) (cutMarks b.across d)
    simpa only [marks, decide_eq_true_eq] using hp
  apply (hw.and (b.marks_nodup d)).imp
  intro x y h
  exact Nat.lt_of_le_of_ne h.1 h.2

theorem cover (d : Nat) : Cover 0 (width n d) (b.marks d) :=
  (b.exact_marks d).to_cover (Nat.zero_le _) (b.marks_order d)

theorem across_bounds (d : Nat) {p : Nat × Nat} (hp : p ∈ b.across d) :
    0 < p.1 ∧ p.1 ≤ width n d ∧ 0 < p.2 ∧ p.2 ≤ width n (d+1) := by
  have h₁ : p.1 ∈ cutMarks b.across d :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))
  have h₂ : p.2 ∈ cutMarks b.across (d+1) :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
  obtain ⟨ha, hb⟩ := (b.exactTiles d).mark_bounds h₁
  exact ⟨ha, hb, (b.exactTiles (d+1)).mark_bounds h₂⟩

theorem along_bounds (d : Nat) {t : Nat} (ht : t ∈ b.along d) :
    0 < t ∧ t < width n d := (b.exactTiles d).edge_bounds ht

theorem along_adjacent (d : Nat) (t : Nat) :
    stepAlong (vertex n d t) (vertex n d (t+1)) :=
  along_iff.mpr ⟨rfl, rfl⟩

theorem exterior_across (d : Nat) (hd : d = 0 ∨ 4*n-1 ≤ d) :
    b.across d = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  have hh := b.across_bounds d hp
  unfold width at hh
  omega

theorem exterior_along (d : Nat) (hd : d = 0 ∨ 4*n ≤ d) :
    b.along d = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  have hh := b.along_bounds d ht
  unfold width at hh
  omega

def toCutData : CutData n where
  marks := b.marks
  cut := fun d => (b.across d).length
  first := by rw [b.exterior_across 0 (Or.inl rfl)]; rfl
  last := by rw [b.exterior_across _ (Or.inr (Nat.le_refl _))]; rfl
  count := fun d _ _ => b.marks_length d
  fill := fun d _ _ => b.cover d

/-- The local degree equation, counted by incidences of the two kinds
of edges. -/
theorem degree_sum (d : Nat) :
    (b.across (d-1)).length + (b.across d).length + 2*(b.along d).length =
      width n d := by
  obtain ⟨_, _, ds, _, hd, hw⟩ := (b.cover d).tiling
  have hlen := ((b.exact_marks d).perm hd).length_eq
  rw [b.marks_length] at hw
  omega

/-- Once the crossing edges are fixed, the unmarked runs determine all
diagonal starts. -/
theorem ext_across {a b : Board n} (he : a.across = b.across) : a = b := by
  have ha : a.along = b.along := by
    funext d
    have ht := a.exactTiles d
    rw [he] at ht
    exact ht.unique (b.exactTiles d) (a.along_order d) (b.along_order d)
  cases a
  cases b
  cases he
  cases ha
  rfl

/-- The target positions are strictly increasing. The step rule makes
them nondecreasing, and the degree equation excludes equal targets. -/
theorem target_order (d : Nat) :
    (b.across d).Pairwise (fun a b => a.2 < b.2) := by
  have hnd : (cutMarks b.across (d+1)).Nodup :=
    (b.marks_perm _).nodup (b.marks_nodup _)
  have ht : (b.across d).Pairwise (fun a b => a.2 ≠ b.2) := by
    rw [cutMarks, Nat.add_sub_cancel] at hnd
    exact List.pairwise_map.mp (List.nodup_append.mp hnd).1
  apply ((b.across_order d).and ht).imp_of_mem
  intro a c ha hc h
  have h₁ := (across_iff.mp (b.adjacent d a ha)).2
  have h₂ := (across_iff.mp (b.adjacent d c hc)).2
  split at h₁ <;> split at h₂ <;> omega

def inside (n : Nat) (v : Nat × Nat) : Prop :=
  1 ≤ v.1 ∧ v.1 ≤ 2*n ∧ 1 ≤ v.2 ∧ v.2 ≤ 2*n

theorem across_vertices (d : Nat) {p : Nat × Nat} (hp : p ∈ b.across d) :
    inside n (vertex n d p.1) ∧ inside n (vertex n (d+1) p.2) := by
  obtain ⟨hp₁, hw₁, hp₂, hw₂⟩ := b.across_bounds d hp
  have hd : d+1 ≤ 4*n := by unfold width at hw₂; omega
  exact ⟨(vertex_bounds (by omega)).mp ⟨hp₁, hw₁⟩, (vertex_bounds hd).mp ⟨hp₂, hw₂⟩⟩

theorem along_vertices (d : Nat) {t : Nat} (ht : t ∈ b.along d) :
    inside n (vertex n d t) ∧ inside n (vertex n d (t+1)) := by
  obtain ⟨hp, hw⟩ := b.along_bounds d ht
  have hd : d ≤ 4*n := by unfold width at hw; omega
  exact ⟨(vertex_bounds hd).mp ⟨hp, by omega⟩,
    (vertex_bounds hd).mp ⟨by omega, by omega⟩⟩

private def sumTo (f : Nat → Nat) (m : Nat) : Nat :=
  ((List.range m).map f).sum

private theorem sumTo_succ (f : Nat → Nat) (m : Nat) :
    sumTo f (m+1) = sumTo f m + f m := by
  simp [sumTo, List.range_succ, List.sum_append]

private theorem paired_widths (k : Nat) (hk : k ≤ 2*n) :
    sumTo (width n) k + sumTo (fun i => width n (2*n + i)) k = k * (2*n) := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    have hp := ih (by omega)
    rw [sumTo_succ, sumTo_succ, Nat.succ_mul k (2*n)]
    have hw : width n k + width n (2*n+k) = 2*n := by unfold width; omega
    omega

/-- Pairing line d with line 2n+d gives constant combined width 2n. -/
theorem sum_widths (n : Nat) :
    ((List.range (4*n)).map (width n)).sum = 4*n^2 := by
  rw [show 4*n = 2*n + 2*n by omega, List.range_add, List.map_append,
    List.sum_append, List.map_map]
  change sumTo (width n) (2*n) + sumTo (fun i => width n (2*n+i)) (2*n) = _
  rw [paired_widths _ (Nat.le_refl _), Nat.pow_two]
  show (2*n) * (2*n) = (2*2)*(n*n)
  ac_rfl

def gridCount : Nat := ((List.range (4*n)).map fun d => (b.across d).length).sum

def diagonalCount : Nat := ((List.range (4*n)).map fun d => (b.along d).length).sum

theorem loads_eq_gridCount : b.toCutData.loads.sum = b.gridCount :=
  b.toCutData.loads_eq_cut_sum

/-- For a partial list of lines, crossing edges at the final boundary
have only one endpoint in the partial board. -/
private theorem prefix_edges (m : Nat) :
    sumTo (width n) m + (b.across (m-1)).length =
      2 * (sumTo (fun d => (b.across d).length) m +
        sumTo (fun d => (b.along d).length) m) := by
  induction m with
  | zero => simp [sumTo, b.exterior_across 0 (Or.inl rfl)]
  | succ k ih =>
    rw [sumTo_succ, sumTo_succ, sumTo_succ, Nat.add_sub_cancel]
    have hh := b.degree_sum k
    omega

theorem edge_count : b.gridCount + b.diagonalCount = 2*n^2 := by
  have h := b.prefix_edges (4*n)
  rw [b.exterior_across _ (Or.inr (Nat.le_refl _)), List.length_nil,
    Nat.add_zero] at h
  change ((List.range (4*n)).map (width n)).sum =
    2 * (b.gridCount + b.diagonalCount) at h
  rw [sum_widths] at h
  omega

private theorem total_decomposition (n : Nat) :
    2*n^2 = 2*n + 2*n*(n-1) := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [Nat.pow_two, ← Nat.mul_assoc, Nat.add_sub_cancel,
      Nat.mul_succ (2*(k+1)) k, Nat.add_comm]

theorem minimum_grid : 2*n ≤ b.gridCount :=
  b.loads_eq_gridCount ▸ b.toCutData.loads_lower

theorem maximum_bound : b.diagonalCount ≤ 2*n*(n-1) := by
  have he := b.edge_count
  have hg := b.minimum_grid
  rw [total_decomposition] at he
  omega

theorem maximum_iff : b.diagonalCount = 2*n*(n-1) ↔ b.toCutData.loads.sum = 2*n := by
  have he := b.edge_count
  rw [total_decomposition] at he
  rw [b.loads_eq_gridCount]
  omega

theorem penultimate_iff :
    b.diagonalCount + 2 = 2*n*(n-1) ↔ b.toCutData.loads.sum = 2*n + 2 := by
  have he := b.edge_count
  rw [total_decomposition] at he
  rw [b.loads_eq_gridCount]
  omega

theorem maximum_marks (h : b.diagonalCount = 2*n*(n-1)) :
    ∀ i, i < 2*n → (b.marks (2*i+1)).length = 1 :=
  b.toCutData.maximum_marks (b.maximum_iff.mp h)

theorem maximum_cuts (h : b.diagonalCount = 2*n*(n-1)) (k : Nat) (hk : k < n) :
    (b.across (4*k)).length = 0 ∧ (b.across (4*k+1)).length = 1 ∧
    (b.across (4*k+2)).length = 1 ∧ (b.across (4*k+3)).length = 0 :=
  b.toCutData.maximum_cuts (b.maximum_iff.mp h) k hk

/-- The additive formulation also covers n = 0 and n = 1, where no board
can satisfy the hypothesis. -/
theorem penultimate_marks (h : b.diagonalCount + 2 = 2*n*(n-1)) :
    ∃ i, i < 2*n ∧ (b.marks (2*i+1)).length = 3 ∧
      ∀ j, j < 2*n → j ≠ i → (b.marks (2*j+1)).length = 1 :=
  b.toCutData.penultimate_marks (b.penultimate_iff.mp h)

theorem penultimate_marks_sub (hn : 2 ≤ n) (h : b.diagonalCount = 2*n*(n-1)-2) :
    ∃ i, i < 2*n ∧ (b.marks (2*i+1)).length = 3 ∧
      ∀ j, j < 2*n → j ≠ i → (b.marks (2*j+1)).length = 1 := by
  have hle : 2*1 ≤ 2*n*(n-1) := Nat.mul_le_mul (by omega) (by omega)
  exact b.penultimate_marks (by omega)

end Board
end A403080

namespace A403080.Board

variable {n : Nat} (b : Board n)

private def oddPrefix (f : Nat → Nat) (m : Nat) :=
  ((List.range m).map fun i => f (2*i+1)).sum

private theorem oddPrefix_succ (f : Nat → Nat) (m : Nat) :
    oddPrefix f (m+1) = oddPrefix f m + f (2*m+1) := by
  simp [oddPrefix, List.range_succ, List.sum_append]

private theorem paired_odd_lines (k : Nat) (hk : k ≤ n) :
    oddPrefix (width n) k + oddPrefix (fun d => width n (2*n+d)) k = k*(2*n) := by
  induction k with
  | zero => simp [oddPrefix]
  | succ k ih =>
    have hp := ih (by omega)
    rw [oddPrefix_succ, oddPrefix_succ, Nat.succ_mul k (2*n)]
    have hw : width n (2*k+1) + width n (2*n+(2*k+1)) = 2*n := by
      unfold width
      omega
    omega

private theorem odd_widths_total (n : Nat) : oddPrefix (width n) (2*n) = 2*n^2 := by
  rw [oddPrefix, Nat.two_mul, List.range_add, List.map_append, List.sum_append,
    List.map_map]
  have hf : ((fun i => width n (2*i+1)) ∘ (n + ·)) =
      (fun i => width n (2*n+(2*i+1))) := by
    funext i
    simp only [Function.comp_apply, Nat.mul_add, Nat.add_assoc]
  rw [hf]
  change oddPrefix (width n) n + oddPrefix (fun d => width n (2*n+d)) n = _
  rw [paired_odd_lines _ (Nat.le_refl _), Nat.pow_two]
  ac_rfl

private theorem odd_degrees (m : Nat) :
    oddPrefix (fun d => (b.marks d).length) m +
      2*oddPrefix (fun d => (b.along d).length) m =
      oddPrefix (width n) m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [oddPrefix_succ, oddPrefix_succ, oddPrefix_succ, b.marks_length]
    have hh := b.degree_sum (2*k+1)
    omega

/-- Every crossing uses one odd line, and those lines contain exactly
    half the vertices of the board. Thus exactly half of all diagonal
    edges lie on odd lines. -/
theorem diagonalCount_twice_odd :
    b.diagonalCount =
      2 * ((List.range (2*n)).map fun i => (b.along (2*i+1)).length).sum := by
  have hs := b.odd_degrees (2*n)
  rw [odd_widths_total] at hs
  change b.toCutData.loads.sum + 2 * _ = _ at hs
  rw [b.loads_eq_gridCount, ← b.edge_count] at hs
  exact (Nat.add_left_cancel hs).symm

theorem diagonalCount_even : b.diagonalCount % 2 = 0 := by
  rw [b.diagonalCount_twice_odd]
  exact Nat.mul_mod_right _ _

theorem next_below (h : b.diagonalCount < 2*n*(n-1)) :
    b.diagonalCount + 2 ≤ 2*n*(n-1) := by
  have he := b.diagonalCount_even
  rw [Nat.mul_assoc] at h ⊢
  omega

end A403080.Board

namespace A403080

/-- A strictly increasing presentation of the cut endpoints is the
canonical list of marks. -/
theorem Board.marks_eq_of_perm {n : Nat} (b : Board n) (d : Nat) {xs : List Nat}
    (hs : xs.Pairwise (· < ·)) (hp : xs.Perm (cutMarks b.across d)) :
    b.marks d = xs :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => by omega)
    (b.marks_order d) hs ((b.marks_perm d).trans hp.symm)

/-- A proposed list of marks that tiles a line and has the right multiset
of endpoints agrees with the sorted list of those endpoints. -/
theorem mergeSort_eq_of_cover {w : Nat} {xs ts : List Nat}
    (hc : Cover 0 w xs) (hp : xs.Perm ts) : ts.mergeSort = xs := by
  have hs : ts.mergeSort.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by intros; simp_all; omega) (by intros; simp; omega) ts
    simpa only [decide_eq_true_eq] using h
  have hx : xs.Pairwise (· ≤ ·) := hc.tiling.2.1.imp (fun h => Nat.le_of_lt h)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => Nat.le_antisymm h₁ h₂)
    hs hx ((List.mergeSort_perm _ _).trans hp.symm)

/-- Assemble a perfect matching from the crossing edges. The only
remaining choices are the diagonal edges inside each line. The cover
condition supplies these edges, uniquely in increasing order. -/
theorem board_of_cuts (n : Nat) (f : Nat → List (Nat × Nat))
    (horder : ∀ d, (f d).Pairwise (fun a b => a.1 < b.1))
    (hadj : ∀ d, ∀ p ∈ f d, stepAcross (vertex n d p.1) (vertex n (d+1) p.2))
    (hcover : ∀ d, Cover 0 (width n d) (cutMarks f d).mergeSort) :
    ∃ b : Board n, b.across = f := by
  have hex (d : Nat) :
      ∃ ds : List Nat, ds.Pairwise (· < ·) ∧ ExactTiles 0 (width n d) (cutMarks f d) ds := by
    obtain ⟨_, _, ds, hds, he, _⟩ := (hcover d).tiling
    refine ⟨ds, hds, ?_⟩
    intro t
    have hp := List.mergeSort_perm (cutMarks f d) (fun a b => decide (a ≤ b))
    rw [← hp.count_eq t]
    exact he t
  let g := fun d => Classical.choose (hex d)
  have hg (d : Nat) : (g d).Pairwise (· < ·) ∧
      ExactTiles 0 (width n d) (cutMarks f d) (g d) :=
    Classical.choose_spec (hex d)
  exact ⟨⟨f, g, horder, fun d => (hg d).1, hadj, fun d => (hg d).2⟩, rfl⟩

/-- Assembly with an explicit ordered list of marks per line.
The returned board realizes both the given cuts and the prescribed marks. -/
theorem board_of_marked_cuts (n : Nat) (f : Nat → List (Nat × Nat))
    (marks : Nat → List Nat)
    (horder : ∀ d, (f d).Pairwise (fun a b => a.1 < b.1))
    (hadj : ∀ d, ∀ p ∈ f d, stepAcross (vertex n d p.1) (vertex n (d+1) p.2))
    (hcover : ∀ d, Cover 0 (width n d) (marks d))
    (hperm : ∀ d, (marks d).Perm (cutMarks f d)) :
    ∃ b : Board n, b.across = f ∧ b.marks = marks := by
  have hsorted (d : Nat) : (cutMarks f d).mergeSort = marks d :=
    mergeSort_eq_of_cover (hcover d) (hperm d)
  obtain ⟨b, hb⟩ := board_of_cuts n f horder hadj (fun d => by
    rw [hsorted d]
    exact hcover d)
  refine ⟨b, hb, ?_⟩
  funext d
  rw [Board.marks, hb, hsorted d]

/-- Existence and uniqueness of a board realizing a given crossing list
are equivalent to the order, adjacency and line-cover conditions. -/
theorem board_iff_cuts (n : Nat) (f : Nat → List (Nat × Nat)) :
    (∃ b : Board n, b.across = f ∧ ∀ a : Board n, a.across = f → a = b) ↔
    (∀ d, (f d).Pairwise (fun a b => a.1 < b.1)) ∧
    (∀ d, ∀ p ∈ f d, stepAcross (vertex n d p.1) (vertex n (d+1) p.2)) ∧
    (∀ d, Cover 0 (width n d) (cutMarks f d).mergeSort) := by
  constructor
  · rintro ⟨b, rfl, _⟩
    exact ⟨b.across_order, b.adjacent, b.cover⟩
  · rintro ⟨horder, hadj, hcover⟩
    obtain ⟨b, hb⟩ := board_of_cuts n f horder hadj hcover
    exact ⟨b, hb, fun _ ha => Board.ext_across (ha.trans hb.symm)⟩

end A403080

namespace A403080

/-- List index j starts at zero, so its one-based position in the sorted
list is j+1. The first mark is odd and the parities alternate. -/
def Admissible (w : Nat) (xs : List Nat) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ (j : Nat) (hj : j < xs.length),
    1 ≤ xs[j] ∧ xs[j] ≤ w ∧ xs[j]%2 = (j+1)%2

private theorem indexed_gaps {a w : Nat} {xs : List Nat}
    (haw : a ≤ w) (hp : (a+xs.length)%2 = w%2) :
    gaps a w xs ↔ xs.Pairwise (· < ·) ∧ ∀ (j : Nat) (hj : j < xs.length),
      a < xs[j] ∧ xs[j] ≤ w ∧ xs[j]%2 = (a+j+1)%2 := by
  induction xs generalizing a with
  | nil =>
    simp only [List.length_nil] at hp
    simp [gaps]
    omega
  | cons x xs ih =>
    simp only [List.length_cons] at hp
    rw [gaps, List.pairwise_cons]
    constructor
    · rintro ⟨hax, hpar, hg⟩
      have hw : x ≤ w := ((cover_iff _ _ _).mpr hg).tiling.1
      obtain ⟨hs, hall⟩ := (ih hw (by omega)).mp hg
      refine ⟨⟨?_, hs⟩, ?_⟩
      · intro y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
        exact (hall j hj).1
      · intro j hj
        cases j with
        | zero =>
          rw [List.getElem_cons_zero]
          omega
        | succ j =>
          have ht := hall j (by simp only [List.length_cons] at hj; omega)
          rw [List.getElem_cons_succ]
          omega
    · rintro ⟨⟨hbefore, hs⟩, hall⟩
      have hh := hall 0 (by simp)
      rw [List.getElem_cons_zero] at hh
      refine ⟨hh.1, by omega, (ih hh.2.1 (by omega)).mpr ⟨hs, ?_⟩⟩
      intro j hj
      have ht := hall (j+1) (by simp only [List.length_cons]; omega)
      rw [List.getElem_cons_succ] at ht
      exact ⟨hbefore _ (List.getElem_mem hj), ht.2.1, by omega⟩

theorem admissible_iff {w : Nat} {xs : List Nat}
    (hw : w%2 = 1) (hl : xs.length%2 = 1) :
    Admissible w xs ↔ Cover 0 w xs := by
  rw [cover_iff, indexed_gaps (Nat.zero_le w) (by omega)]
  simp only [Admissible, Nat.zero_add]
  rfl

end A403080

/-! ## Splitting the prescribed marks and counting insertion positions -/

namespace A403080

/-- Round half the position up or down. -/
def half (up : Bool) (t : Nat) : Nat :=
  (t + (if up then 1 else 0)) / 2

/-- Slot widths from the current left boundary to the final boundary at 2r.
The first slot rounds up for the longer line and down for the shorter. -/
def slotWidths (r : Nat) (up : Bool) (left : Nat) (xs : List Nat) : List Nat :=
  match xs with
  | [] => [half up (2*r) - half up left]
  | t::ts => (half up t - half up left) :: slotWidths r (!up) t ts

/-- The list and its two boundaries are strictly increasing. -/
def InBounds (r : Nat) (left : Nat) (xs : List Nat) : Prop :=
  match xs with
  | [] => left < 2*r
  | t::ts => left < t ∧ InBounds r t ts

end A403080

/-!
The prescribed marks are split between two neighboring lines in all possible
ways. We sum the number of available insertion positions on the active line
over the splits which send an odd number of marks to that line.
-/

namespace A403080

private def putLeft (x : Nat) (z : List Nat × List Nat) :=
  (x :: z.1, z.2)

private def putRight (x : Nat) (z : List Nat × List Nat) :=
  (z.1, x :: z.2)

/-- All ways of partitioning the positions between two ordered lists.
Each step sends the next element to exactly one of the two sides. -/
def allSplits : List Nat → List (List Nat × List Nat)
  | [] => [([], [])]
  | x :: xs => (allSplits xs).map (putLeft x) ++ (allSplits xs).map (putRight x)

/-- Only splits sending an odd number of positions to the active line. -/
def oddPairs (xs : List Nat) :=
  (allSplits xs).filter (fun z => z.1.length % 2 == 1)

/-- Ordered subsequences of odd length, retaining multiplicity. -/
def oddSplits (xs : List Nat) : List (List Nat) :=
  (oddPairs xs).map Prod.fst

private def evenSplits (xs : List Nat) : List (List Nat) :=
  ((allSplits xs).filter (fun z => z.1.length % 2 == 0)).map Prod.fst

theorem allSplits_sound {xs : List Nat} {z : List Nat × List Nat}
    (h : z ∈ allSplits xs) :
    z.1.Sublist xs ∧ z.2.Sublist xs ∧ z.1.length + z.2.length = xs.length := by
  induction xs generalizing z with
  | nil =>
    simp only [allSplits, List.mem_singleton] at h
    subst z
    simp
  | cons x xs ih =>
    rw [allSplits, List.mem_append, List.mem_map, List.mem_map] at h
    rcases h with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨hl, hr, he⟩ := ih hp
      refine ⟨hl.cons_cons x, hr.cons x, ?_⟩
      simp only [putLeft, List.length_cons]
      omega
    · obtain ⟨hl, hr, he⟩ := ih hp
      refine ⟨hl.cons x, hr.cons_cons x, ?_⟩
      simp only [putRight, List.length_cons]
      omega

theorem oddPairs_sound {xs : List Nat} {z : List Nat × List Nat}
    (h : z ∈ oddPairs xs) :
    z.1.Sublist xs ∧ z.2.Sublist xs ∧ z.1.length + z.2.length = xs.length ∧
    z.1.length % 2 = 1 := by
  obtain ⟨hm, ho⟩ := List.mem_filter.mp h
  obtain ⟨hl, hr, he⟩ := allSplits_sound hm
  exact ⟨hl, hr, he, eq_of_beq ho⟩

theorem oddSplits_sound {xs us : List Nat} (h : us ∈ oddSplits xs) :
    us.Sublist xs ∧ us.length % 2 = 1 := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  obtain ⟨hl, _, _, ho⟩ := oddPairs_sound hp
  exact ⟨hl, ho⟩

private theorem bounds_lower {r lo hi : Nat} {xs : List Nat}
    (h : lo < hi) (hb : InBounds r hi xs) : InBounds r lo xs := by
  cases xs with
  | nil => exact Nat.lt_trans h hb
  | cons x xs => exact ⟨Nat.lt_trans h hb.1, hb.2⟩

theorem InBounds.sublist {r left : Nat} {xs us : List Nat}
    (hb : InBounds r left xs) (hs : us.Sublist xs) : InBounds r left us := by
  induction hs generalizing left with
  | slnil => exact hb
  | cons x _ ih => exact bounds_lower hb.1 (ih hb.2)
  | cons_cons x _ ih => exact ⟨hb.1, ih hb.2⟩

private theorem flipParity (x : Nat) (p : Nat) (hp : p ≤ 1) :
    ((fun z : List Nat × List Nat => z.1.length % 2 == p) ∘ putLeft x)
      = (fun z => z.1.length % 2 == (1-p)) := by
  funext z
  simp only [Function.comp_apply, putLeft, List.length_cons]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  omega

private theorem odd_cons (x : Nat) (xs : List Nat) :
    oddSplits (x::xs) = (evenSplits xs).map (List.cons x) ++ oddSplits xs := by
  simp only [oddSplits, oddPairs, evenSplits, allSplits, List.filter_append,
    List.filter_map, List.map_append, List.map_map, flipParity x 1 (by decide)]
  rfl

private theorem even_cons (x : Nat) (xs : List Nat) :
    evenSplits (x::xs) = (oddSplits xs).map (List.cons x) ++ evenSplits xs := by
  simp only [oddSplits, oddPairs, evenSplits, allSplits, List.filter_append,
    List.filter_map, List.map_append, List.map_map, flipParity x 0 (by decide)]
  rfl

private theorem lengths (x : Nat) (xs : List Nat) :
    (oddSplits (x::xs)).length = 2^xs.length ∧
    (evenSplits (x::xs)).length = 2^xs.length := by
  induction xs generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons y ys ih =>
    obtain ⟨ho, he⟩ := ih y
    rw [odd_cons x, even_cons x]
    simp only [List.length_append, List.length_map, ho, he,
      List.length_cons, Nat.pow_succ, Nat.mul_two]
    exact ⟨True.intro, True.intro⟩

/-- Positions of odd value contribute with alternating signs by rank. -/
def rankSum : List Nat → Int
  | [] => 0
  | t :: ts => (↑(t % 2) : Int) - rankSum ts

private def agg (ss : List (List Nat)) : Int := (ss.map rankSum).sum

private theorem agg_append (a b : List (List Nat)) :
    agg (a ++ b) = agg a + agg b := by
  simp only [agg, List.map_append, List.sum_append]

private theorem agg_prefix (x : Nat) (ss : List (List Nat)) :
    agg (ss.map (List.cons x)) =
      (ss.length : Int) * ↑(x % 2) - agg ss := by
  induction ss with
  | nil => simp [agg]
  | cons u us ih =>
    rw [List.map_cons]
    change rankSum (x::u) + agg (us.map (List.cons x)) =
      (↑(us.length + 1) : Int) * ↑(x % 2) - (rankSum u + agg us)
    rw [ih, rankSum, Int.natCast_add, Int.add_mul]
    simp only [Int.natCast_one, Int.one_mul]
    omega

/-- The difference of odd and even aggregates records the last mark.
Prepending any other mark doubles this difference. -/
private theorem diff_last (x : Nat) (xs : List Nat)
    (hlast : (x::xs).getLastD 0 % 2 = 1) :
    agg (oddSplits (x::xs)) - agg (evenSplits (x::xs)) =
    (↑(2^xs.length : Nat) : Int) := by
  induction xs generalizing x with
  | nil =>
    change x % 2 = 1 at hlast
    change (↑(x % 2) : Int) - 0 + 0 - (0 + 0) = 1
    omega
  | cons y ys ih =>
    have ht : (y::ys).getLastD 0 % 2 = 1 := by
      simpa only [List.getLastD_cons] using hlast
    have hd := ih y ht
    obtain ⟨ho, he⟩ := lengths y ys
    rw [odd_cons x, even_cons x, agg_append, agg_append,
      agg_prefix, agg_prefix, he, ho, List.length_cons, Nat.pow_succ,
      Nat.mul_two, Int.natCast_add]
    omega

/-- With both endpoints odd, the sum of signed ranks equals the number
of odd subsets, regardless of the values of the interior marks. -/
theorem rankCancellation (xs : List Nat)
    (hfirst : xs.headD 0 % 2 = 1) (hlast : xs.getLastD 0 % 2 = 1) :
    ((oddSplits xs).map rankSum).sum = ((oddSplits xs).length : Int) := by
  change agg (oddSplits xs) = _
  cases xs with
  | nil => rfl
  | cons x xs =>
    change x % 2 = 1 at hfirst
    cases xs with
    | nil =>
      change (↑(x % 2) : Int) - 0 + 0 = 1
      omega
    | cons y ys =>
      have ht : (y::ys).getLastD 0 % 2 = 1 := by
        simpa only [List.getLastD_cons] using hlast
      have hd := diff_last y ys ht
      obtain ⟨ho, he⟩ := lengths y ys
      rw [odd_cons x, agg_append, agg_prefix, List.length_append, List.length_map,
        ho, he, hfirst, Int.natCast_one, Int.mul_one, Int.natCast_add]
      omega

private theorem half_mono {a b : Nat} (h : a ≤ b) (up : Bool) :
    half up a ≤ half up b := by
  cases up <;> simp [half] <;> omega

/-- The sum of the actual nonnegative widths telescopes to an endpoint
term and an alternating sum of the selected odd positions. -/
theorem widths_telescope {r left : Nat} {xs : List Nat} (up : Bool)
    (hb : InBounds r left xs) :
    ((slotWidths r up left xs).sum : Int) =
    (r : Int) - ↑(half up left) + (if up then rankSum xs else -rankSum xs) := by
  induction xs generalizing up left with
  | nil =>
    have h : left < 2*r := hb
    cases up <;> simp [slotWidths, half, rankSum] <;> omega
  | cons x xs ih =>
    have hl : left < x := hb.1
    have hm := half_mono (Nat.le_of_lt hl) up
    rw [slotWidths, List.sum_cons, Int.natCast_add, Int.ofNat_sub hm,
      ih (!up) hb.2, rankSum]
    cases up <;> simp [half] <;> omega

private theorem sum_widths {r : Nat} (up : Bool) (ss : List (List Nat))
    (hb : ∀ us ∈ ss, InBounds r 0 us) :
    (((ss.map fun us => (slotWidths r up 0 us).sum).sum : Nat) : Int) =
      (ss.length : Int) * r + (if up then agg ss else -agg ss) := by
  induction ss with
  | nil => simp [agg]
  | cons u us ih =>
    have hu := widths_telescope up (hb u (by simp))
    have ht := ih (fun v hv => hb v (List.mem_cons_of_mem u hv))
    have ha : agg (u :: us) = rankSum u + agg us := by
      simp only [agg, List.map_cons, List.sum_cons]
    have hz : half up 0 = 0 := by cases up <;> decide
    rw [List.map_cons, List.sum_cons, Int.natCast_add, ht, hu, hz, ha,
      List.length_cons, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    cases up <;> simp <;> omega

theorem oddSplits_length (h : Nat) (xs : List Nat)
    (hlen : xs.length = 2*h+1) : (oddSplits xs).length = 4^h := by
  cases xs with
  | nil => simp at hlen
  | cons x xs =>
    have hl : xs.length = 2*h := Nat.succ.inj hlen
    rw [(lengths x xs).1, hl, Nat.pow_mul]

/-- Total number of insertion choices across all odd ordered splits of
2h+1 prescribed positions. Only the endpoints must be odd. -/
theorem totalSlots (r h : Nat) (longer : Bool) (xs : List Nat)
    (hlen : xs.length = 2*h+1) (hbd : InBounds r 0 xs)
    (hfirst : xs.headD 0 % 2 = 1) (hlast : xs.getLastD 0 % 2 = 1) :
    ((oddSplits xs).map fun us => (slotWidths r longer 0 us).sum).sum =
      4^h * (if longer then r+1 else r-1) := by
  have hb : ∀ us ∈ oddSplits xs, InBounds r 0 us :=
    fun _ hu => hbd.sublist (oddSplits_sound hu).1
  have hr : 1 ≤ r := by
    have hh : InBounds r 0 [] := hbd.sublist (List.nil_sublist xs)
    change 0 < 2*r at hh
    omega
  have hc : agg (oddSplits xs) = ((oddSplits xs).length : Int) :=
    rankCancellation xs hfirst hlast
  apply Int.ofNat_inj.mp
  rw [sum_widths longer _ hb, hc, oddSplits_length h xs hlen, Int.natCast_mul]
  cases longer with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Int.ofNat_sub hr, Int.mul_sub,
      Int.natCast_one, Int.mul_one]
    omega
  | true =>
    simp only [ite_true, Int.natCast_add, Int.mul_add, Int.natCast_one, Int.mul_one]

end A403080

namespace A403080

/-- Route every mark to exactly one of two neighbors in source order. -/
inductive Routing : List Nat → List Nat → List Nat → Prop where
  | nil : Routing [] [] []
  | sendLeft {xs us vs} (x : Nat) : Routing xs us vs → Routing (x::xs) (x::us) vs
  | sendRight {xs us vs} (x : Nat) : Routing xs us vs → Routing (x::xs) us (x::vs)

private theorem expand_allSplits (x : Nat) (xs : List Nat) :
    allSplits (x::xs) = (allSplits xs).map (fun z => (x :: z.1, z.2)) ++
      (allSplits xs).map (fun z => (z.1, x :: z.2)) := rfl

theorem allSplits_iff {xs us vs : List Nat} :
    (us, vs) ∈ allSplits xs ↔ Routing xs us vs := by
  constructor
  · induction xs generalizing us vs with
    | nil =>
      simp only [allSplits, List.mem_singleton, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      exact Routing.nil
    | cons x xs ih =>
      rw [expand_allSplits, List.mem_append, List.mem_map, List.mem_map]
      rintro (⟨⟨u,v⟩, hm, he⟩ | ⟨⟨u,v⟩, hm, he⟩)
      · cases he
        exact (ih hm).sendLeft x
      · cases he
        exact (ih hm).sendRight x
  · intro h
    induction h with
    | nil => simp [allSplits]
    | sendLeft x _ ih =>
      rw [expand_allSplits, List.mem_append, List.mem_map]
      exact Or.inl ⟨_, ih, rfl⟩
    | sendRight x _ ih =>
      rw [expand_allSplits, List.mem_append, List.mem_map, List.mem_map]
      exact Or.inr ⟨_, ih, rfl⟩

theorem oddPairs_iff {xs us vs : List Nat} :
    (us, vs) ∈ oddPairs xs ↔ Routing xs us vs ∧ us.length % 2 = 1 := by
  simp only [oddPairs, List.mem_filter, allSplits_iff, beq_iff_eq]

theorem InBounds.nodup {r left : Nat} {xs : List Nat}
    (h : InBounds r left xs) : xs.Nodup := by
  induction xs generalizing left with
  | nil => simp
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hm
    have one : [x].Sublist xs := List.singleton_sublist.mpr hm
    have bad : InBounds r x [x] := InBounds.sublist h.2 one
    exact (Nat.lt_irrefl x) bad.1

/-- For distinct prescribed marks even the first component determines
the entire routing uniquely. -/
theorem allSplits_unique_left {xs : List Nat} (hn : xs.Nodup) :
    (allSplits xs).Pairwise (fun a b => a.1 ≠ b.1) := by
  induction xs with
  | nil => simp [allSplits]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    rw [expand_allSplits, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨(ih ht).imp (fun h he => h (List.cons.inj he).2), ih ht, ?_⟩
    intro a ha b hb
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    intro he
    have hm : x ∈ q.1 := by
      change x :: p.1 = q.1 at he
      rw [← he]
      simp
    exact hx ((allSplits_sound hq).1.subset hm)

theorem oddPairs_nodup {r : Nat} {xs : List Nat}
    (hb : InBounds r 0 xs) : (oddPairs xs).Nodup := by
  have h := allSplits_unique_left hb.nodup
  exact (h.filter _).imp (fun he eq => he (congrArg Prod.fst eq))

theorem oddSplits_nodup {r : Nat} {xs : List Nat}
    (hb : InBounds r 0 xs) : (oddSplits xs).Nodup := by
  apply List.pairwise_map.mpr
  exact (allSplits_unique_left hb.nodup).filter _

end A403080

namespace A403080

theorem Routing.perm {xs us vs : List Nat} (h : Routing xs us vs) :
    xs.Perm (us ++ vs) := by
  induction h with
  | nil => exact List.Perm.refl _
  | sendLeft x _ ih => exact ih.cons x
  | sendRight x _ ih => exact (ih.cons x).trans List.perm_middle.symm

private theorem head_of_merge {x : Nat} {xs us : List Nat}
    (hx : (x::xs).Pairwise (· < ·)) (hu : us.Pairwise (· < ·))
    (hsub : us ⊆ x::xs) (hm : x ∈ us) :
    ∃ ys, us = x::ys := by
  cases us with
  | nil => contradiction
  | cons y ys =>
    rcases List.mem_cons.mp hm with he | htail
    · exact ⟨ys, by rw [he]⟩
    · have hyx := (List.pairwise_cons.mp hu).1 _ htail
      rcases List.mem_cons.mp (hsub (List.mem_cons.mpr (Or.inl rfl))) with he | hy
      · omega
      · have hxy := (List.pairwise_cons.mp hx).1 _ hy
        omega

theorem Routing.of_perm {xs us vs : List Nat}
    (hx : xs.Pairwise (· < ·)) (hu : us.Pairwise (· < ·))
    (hv : vs.Pairwise (· < ·)) (hp : xs.Perm (us ++ vs)) :
    Routing xs us vs := by
  induction xs generalizing us vs with
  | nil =>
    have hh := hp.nil_eq.symm
    simp only [List.append_eq_nil_iff] at hh
    obtain ⟨rfl, rfl⟩ := hh
    exact Routing.nil
  | cons x xs ih =>
    have hm := hp.subset (List.mem_cons.mpr (Or.inl rfl))
    rcases List.mem_append.mp hm with hl | hr
    · obtain ⟨ys, rfl⟩ := head_of_merge hx hu
        (fun _ ha => hp.symm.subset (List.mem_append.mpr (Or.inl ha))) hl
      exact (ih (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hu).2 hv
        (List.Perm.cons_inv hp)).sendLeft x
    · obtain ⟨ys, rfl⟩ := head_of_merge hx hv
        (fun _ ha => hp.symm.subset (List.mem_append.mpr (Or.inr ha))) hr
      exact (ih (List.pairwise_cons.mp hx).2 hu (List.pairwise_cons.mp hv).2
        (List.Perm.cons_inv (hp.trans List.perm_middle))).sendRight x

theorem Routing.left_only {xs us : List Nat} (h : Routing xs us []) :
    xs = us := by
  induction xs generalizing us with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases h with
    | sendLeft _ h => exact congrArg (List.cons x) (ih h)

theorem Routing.one_extra {xs us : List Nat} {y : Nat} (h : Routing xs us [y]) :
    ∃ i, i ≤ us.length ∧ xs = us.insertIdx i y := by
  induction xs generalizing us with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | sendLeft _ h =>
      obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i+1, Nat.succ_le_succ hi, by rw [List.insertIdx_succ_cons, ← he]⟩
    | sendRight _ h => exact ⟨0, Nat.zero_le _, by rw [List.insertIdx_zero, h.left_only]⟩

theorem Routing.insert_extra (us : List Nat) (y i : Nat)
    (hi : i ≤ us.length) : Routing (us.insertIdx i y) us [y] := by
  induction us generalizing i with
  | nil =>
    have he : i = 0 := by simpa using hi
    subst i
    exact Routing.nil.sendRight y
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [List.insertIdx_zero]
      apply Routing.sendRight
      have onlyLeft : ∀ as' : List Nat, Routing as' as' [] := by
        intro as'
        induction as' with
        | nil => exact Routing.nil
        | cons a _ h => exact h.sendLeft a
      exact onlyLeft _
    | succ i =>
      rw [List.insertIdx_succ_cons]
      exact (ih i (Nat.le_of_succ_le_succ hi)).sendLeft x

theorem routing_iff_perm {xs us vs : List Nat}
    (hx : xs.Pairwise (· < ·)) (hu : us.Pairwise (· < ·))
    (hv : vs.Pairwise (· < ·)) : Routing xs us vs ↔ xs.Perm (us ++ vs) :=
  ⟨Routing.perm, Routing.of_perm hx hu hv⟩

theorem perm_singleton_iff_insert {xs us : List Nat} {y : Nat}
    (hx : xs.Pairwise (· < ·)) (hu : us.Pairwise (· < ·)) :
    xs.Perm (us ++ [y]) ↔ ∃ i, i ≤ us.length ∧ xs = us.insertIdx i y := by
  rw [← routing_iff_perm hx hu (List.pairwise_singleton _ _)]
  constructor
  · exact Routing.one_extra
  · rintro ⟨i, hi, rfl⟩
    exact Routing.insert_extra us y i hi

end A403080

namespace A403080

/- Positions are one-based. "longer" means that our destination line
   is longer by one vertex than the source of length 2*r - 1. -/
def lineSize (r : Nat) (longer : Bool) : Nat :=
  if longer then 2*r else 2*r - 2

def shifted (longer : Bool) (t : Nat) : Nat :=
  if longer then t+1 else t-1

def parityBit (odd : Bool) : Nat := if odd then 1 else 0

/-- Of the two candidates t and t ± 1, select the one of prescribed parity.
    The endpoint tests on a line will discard 0 or lineSize+1. -/
def target (longer odd : Bool) (t : Nat) : Nat :=
  if t % 2 = parityBit odd then t else shifted longer t

theorem target_unique (longer odd : Bool) (t q : Nat) (ht : 0 < t) :
    (q = t ∨ q = shifted longer t) ∧ q % 2 = parityBit odd ↔
      q = target longer odd t := by
  cases longer <;> cases odd <;> simp [target, shifted, parityBit] <;>
    split <;> omega

private theorem target_order (longer odd : Bool) (left t : Nat)
    (hlt : left < t) (hl : left > 0 ∨ odd = true) :
    target longer (!odd) left < target longer odd t := by
  cases longer <;> cases odd <;> simp [target, shifted, parityBit] at * <;>
    split <;> split <;> omega

private theorem target_bounded (longer odd : Bool) (r t : Nat)
    (ht : t < 2*r) :
    target longer odd t ≤ lineSize r longer + parityBit odd := by
  cases longer <;> cases odd <;> simp [target, shifted, parityBit, lineSize] <;>
    split <;> omega

/-- Count legal assignments of marks to one side. Inspect both geometric
    neighbors. Strict increase from prev rules out 0 and repeated targets.
    It suffices to check the upper boundary at the last target. -/
def chainCount (r : Nat) (longer : Bool) (odd : Bool) (prev : Nat)
    (us : List Nat) : Nat :=
  match us with
  | [] => if prev < lineSize r longer + 1 then 1 else 0
  | t::ts =>
    (if t % 2 = parityBit odd ∧ prev < t then
       chainCount r longer (!odd) t ts else 0) +
    (if shifted longer t % 2 = parityBit odd ∧ prev < shifted longer t then
       chainCount r longer (!odd) (shifted longer t) ts else 0)

theorem chain_step (r : Nat) (longer odd : Bool) (prev t : Nat)
    (ts : List Nat) (ht : 0 < t) :
    chainCount r longer odd prev (t::ts) =
      if prev < target longer odd t then
        chainCount r longer (!odd) (target longer odd t) ts else 0 := by
  have hs : shifted longer t % 2 = parityBit odd ↔ t % 2 ≠ parityBit odd := by
    cases longer <;> cases odd <;> simp [shifted, parityBit] <;> omega
  by_cases hp : t % 2 = parityBit odd <;> simp [chainCount, target, hs, hp]

private theorem left_lt_end {r left : Nat} {us : List Nat}
    (h : InBounds r left us) : left < 2*r := by
  induction us generalizing left with
  | nil => exact h
  | cons t ts ih =>
    obtain ⟨hlt, hts⟩ := h
    exact Nat.lt_trans hlt (ih hts)

/-- If the list is empty, use the right boundary as a sentinel. -/
def nextBound (r : Nat) (longer odd : Bool) (us : List Nat) : Nat :=
  match us with
  | [] => lineSize r longer + 1
  | t::_ => target longer odd t

private theorem before_next (r : Nat) (longer odd : Bool) (t : Nat)
    (ts : List Nat) (ht : 0 < t) (h : InBounds r t ts)
    (hp : ts.length % 2 = parityBit odd) :
    target longer odd t < nextBound r longer (!odd) ts := by
  cases ts with
  | nil =>
    have hb := target_bounded longer odd r t (left_lt_end h)
    simp only [List.length_nil] at hp
    simp only [nextBound]
    omega
  | cons u us =>
    obtain ⟨hlt, _⟩ := h
    simpa [nextBound] using target_order longer (!odd) t u hlt (Or.inl ht)

private theorem chain_exact (r : Nat) (longer odd : Bool) (left prev : Nat)
    (us : List Nat) (h : InBounds r left us)
    (hp : us.length % 2 = parityBit (!odd)) :
    chainCount r longer odd prev us =
      if prev < nextBound r longer odd us then 1 else 0 := by
  induction us generalizing left prev odd with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨hlt, hts⟩ := h
    have ht : 0 < t := by omega
    have hp' : ts.length % 2 = parityBit odd := by
      cases odd <;> simp [parityBit] at * <;> omega
    have hn := before_next r longer odd t ts ht hts hp'
    rw [chain_step r longer odd prev t ts ht,
      ih (!odd) t (target longer odd t) hts (by simpa using hp'), ite_eq_left hn]
    rfl

/-- The even subsequence assigned to F has no additional mark. -/
def evenCount (r : Nat) (longer : Bool) (us : List Nat) : Nat :=
  chainCount r longer true 0 us

theorem evenCount_eq (r : Nat) (longer : Bool) (us : List Nat)
    (h : InBounds r 0 us) (he : us.length % 2 = 0) :
    evenCount r longer us = 1 := by
  unfold evenCount
  rw [chain_exact r longer true 0 0 us h he, ite_eq_left]
  cases us with
  | nil => exact Nat.zero_lt_succ _
  | cons t ts =>
    obtain ⟨ht, _⟩ := h
    simpa [target, shifted, parityBit, nextBound] using
      (target_order longer true 0 t ht (Or.inr rfl))

/-- Test candidate insertion positions y, y+2, ... strictly below upper. -/
def everySecond (upper : Nat) (f : Nat → Nat) (y : Nat) : Nat :=
  if y < upper then f y + everySecond upper f (y+2) else 0
termination_by upper - y
decreasing_by omega

private theorem everySecond_exact (upper cutoff : Nat) (f : Nat → Nat)
    (y : Nat) (hb : cutoff ≤ upper)
    (hf : ∀ z, f z = if z < cutoff then 1 else 0) :
    everySecond upper f y = (cutoff+1-y)/2 := by
  rw [everySecond]
  split
  · rw [hf, everySecond_exact upper cutoff f (y+2) hb hf]
    split <;> omega
  · omega
termination_by upper - y
decreasing_by omega

/-- Insert y immediately after prev. Its parity is opposite to prev.
    Each possible y must leave a valid chain of targets in the suffix. -/
def hereCount (r : Nat) (longer odd : Bool) (prev : Nat)
    (us : List Nat) : Nat :=
  everySecond (lineSize r longer + 1)
    (fun y => chainCount r longer (!odd) y us) (prev+1)

private theorem here_exact (r : Nat) (longer odd : Bool) (left prev : Nat)
    (us : List Nat) (h : InBounds r left us)
    (hp : us.length % 2 = parityBit odd) :
    hereCount r longer odd prev us =
      (nextBound r longer (!odd) us - prev)/2 := by
  have hb : nextBound r longer (!odd) us ≤ lineSize r longer + 1 := by
    cases us with
    | nil => exact Nat.le_refl _
    | cons t ts =>
      obtain ⟨_, hts⟩ := h
      have hh := target_bounded longer (!odd) r t (left_lt_end hts)
      have hm : parityBit (!odd) ≤ 1 := by cases odd <;> decide
      simp only [nextBound]
      omega
  unfold hereCount
  rw [everySecond_exact _ _ _ _ hb (fun z =>
    chain_exact r longer (!odd) left z us h (by simpa using hp))]
  omega

private theorem table_gap (longer odd : Bool) (left t : Nat)
    (hl : left > 0 ∨ odd = true) (ht : 0 < t) :
    (target longer (!odd) t - target longer (!odd) left)/2 =
      half (longer == odd) t - half (longer == odd) left := by
  cases longer <;> cases odd <;>
    simp [target, shifted, parityBit, half] at * <;> split <;> split <;> omega

private theorem table_end (r : Nat) (longer : Bool) (left : Nat)
    (hl : 0 < left) (hb : left < 2*r) :
    (lineSize r longer + 1 - target longer true left)/2 =
      half (!longer) (2*r) - half (!longer) left := by
  cases longer <;>
    simp [target, shifted, lineSize, parityBit, half] <;> split <;> omega

/-- Count first the slot before the next source, then the slots following
    that source's forced target. For an impossible prefix, no later slot
    can supply a legal completion. -/
def insertCore (r : Nat) (longer odd : Bool) (prev : Nat)
    (us : List Nat) : List Nat :=
  match us with
  | [] => [hereCount r longer odd prev []]
  | t::ts =>
    hereCount r longer odd prev (t::ts) ::
      (if prev < target longer odd t then
        insertCore r longer (!odd) (target longer odd t) ts
      else List.replicate (ts.length+1) 0)

private theorem insertCore_exact (r : Nat) (longer odd : Bool) (left : Nat)
    (us : List Nat) (h : InBounds r left us)
    (hl : left > 0 ∨ odd = true) (hp : us.length % 2 = parityBit odd) :
    insertCore r longer odd (target longer (!odd) left) us =
      slotWidths r (longer == odd) left us := by
  induction us generalizing left odd with
  | nil =>
    have ho : odd = false := by cases odd <;> simp [parityBit] at *
    subst odd
    have hpos : 0 < left := by simpa using hl
    rw [insertCore, here_exact r longer false left _ [] h hp, slotWidths]
    simpa [nextBound] using table_end r longer left hpos h
  | cons t ts ih =>
    obtain ⟨hlt, hts⟩ := h
    have ht : 0 < t := by omega
    have hp' : ts.length % 2 = parityBit (!odd) := by
      cases odd <;> simp [parityBit] at * <;> omega
    have hmain := ih (!odd) t hts (Or.inl ht) hp'
    have hu : (longer == !odd) = !(longer == odd) := by
      cases longer <;> cases odd <;> rfl
    rw [hu, Bool.not_not] at hmain
    rw [insertCore, here_exact r longer odd left _ (t::ts) ⟨hlt, hts⟩ hp,
      ite_eq_left (target_order longer odd left t hlt hl), hmain, slotWidths]
    simp only [nextBound, table_gap longer odd left t hl ht]

/-- Exact geometric count for each insertion slot from first to last. -/
def insertionSlots (r : Nat) (longer : Bool) (us : List Nat) : List Nat :=
  insertCore r longer true 0 us

theorem insertionSlots_eq (r : Nat) (longer : Bool) (us : List Nat)
    (h : InBounds r 0 us) (ho : us.length % 2 = 1) :
    insertionSlots r longer us = slotWidths r longer 0 us := by
  simpa [insertionSlots, target, parityBit] using
    insertCore_exact r longer true 0 us h (Or.inr rfl) ho

end A403080

namespace A403080

/-- Pair the two lists in order, with every pair a grid edge. The other
    conditions on a routing are stated using Cover, independently of its
    enumeration. The boundary test for a shifted position is in Cover. -/
def Linked (longer : Bool) : List Nat → List Nat → Prop
  | [], [] => True
  | t::ts, v::vs => (v = t ∨ v = shifted longer t) ∧ Linked longer ts vs
  | _, _ => False

private theorem bit_flip (odd : Bool) (n : Nat) (h : (n+1)%2 = parityBit odd) :
    n%2 = parityBit (!odd) := by
  cases odd <;> simp [parityBit] at * <;> omega

private theorem bit_tgt (longer odd : Bool) (t : Nat) (ht : 0 < t) :
    target longer odd t % 2 = parityBit odd :=
  ((target_unique longer odd t _ ht).mpr rfl).2

private theorem cover_cons' (prev w v : Nat) (vs : List Nat) (odd : Bool)
    (hp : prev%2 = parityBit (!odd)) :
    Cover prev w (v::vs) ↔ prev < v ∧ v%2 = parityBit odd ∧ Cover v w vs := by
  rw [cover_iff, gaps, cover_iff]
  apply and_congr_right
  intro hlt
  apply and_congr_left
  intro _
  cases odd <;> simp only [parityBit, Bool.not_true, Bool.not_false, ite_true,
    Bool.false_eq_true, ite_false] at * <;> omega

private theorem cover_before {a w : Nat} {xs : List Nat} (h : Cover a w xs) :
    a ≤ w := by
  induction h <;> omega

private theorem injective_map_nodup {α β : Type} {xs : List α}
    (f : α → β) (hinj : ∀ a b, f a = f b → a = b) (hx : xs.Nodup) :
    (xs.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp (fun {a b} h he => h (hinj a b he)) hx

/-- Enumerate all target lists without an extra mark. -/
def routeChain (r : Nat) (longer odd : Bool) (prev : Nat) :
    List Nat → List (List Nat)
  | [] => if prev < lineSize r longer + 1 then [[]] else []
  | t::ts =>
    if prev < target longer odd t then
      (routeChain r longer (!odd) (target longer odd t) ts).map
        (List.cons (target longer odd t))
    else []

private theorem routeChain_length (r : Nat) (longer odd : Bool) (prev left : Nat)
    (us : List Nat) (h : InBounds r left us) :
    (routeChain r longer odd prev us).length = chainCount r longer odd prev us := by
  induction us generalizing odd prev left with
  | nil => rw [routeChain, chainCount]; split <;> rfl
  | cons t ts ih =>
    obtain ⟨hlt, hts⟩ := h
    rw [routeChain, chain_step r longer odd prev t ts (by omega)]
    split
    · rw [List.length_map, ih (!odd) _ t hts]
    · rfl

private theorem routeChain_nodup (r : Nat) (longer odd : Bool) (prev : Nat)
    (us : List Nat) : (routeChain r longer odd prev us).Nodup := by
  induction us generalizing odd prev with
  | nil => rw [routeChain]; split <;> simp
  | cons t ts ih =>
    rw [routeChain]
    split
    · exact injective_map_nodup _ (fun _ _ eq => (List.cons.inj eq).2) (ih _ _)
    · simp

private theorem mem_routeChain (r : Nat) (longer odd : Bool) (prev left : Nat)
    (us vs : List Nat) (h : InBounds r left us)
    (ho : us.length%2 = parityBit (!odd)) (hp : prev%2 = parityBit (!odd)) :
    vs ∈ routeChain r longer odd prev us ↔
    Linked longer us vs ∧ Cover prev (lineSize r longer) vs := by
  induction us generalizing odd prev left vs with
  | nil =>
    cases vs with
    | nil =>
      have hw : lineSize r longer % 2 = 0 := by
        cases longer <;> simp [lineSize] <;> omega
      simp only [List.length_nil] at ho
      rw [routeChain, cover_iff, gaps]
      split <;> simp [Linked] <;> omega
    | cons v vs => rw [routeChain]; split <;> simp [Linked]
  | cons t ts ih =>
    obtain ⟨hlt, hts⟩ := h
    have ht : 0 < t := by omega
    have htspar := bit_flip (!odd) ts.length ho
    have htp : target longer odd t % 2 = parityBit (!!odd) := by
      simpa using bit_tgt longer odd t ht
    cases vs with
    | nil => rw [routeChain]; split <;> simp [Linked]
    | cons v vs =>
      rw [routeChain, Linked, cover_cons' prev _ v vs odd hp]
      have hout := ih (!odd) (target longer odd t) t vs hts htspar htp
      constructor
      · intro hm
        split at hm
        · rename_i hprev
          obtain ⟨ws, hw, he⟩ := List.mem_map.mp hm
          obtain ⟨hv, hvs⟩ := List.cons.inj he
          subst v
          subst ws
          obtain ⟨hadj, hpar⟩ := (target_unique longer odd t _ ht).mpr rfl
          exact ⟨⟨hadj, (hout.mp hw).1⟩, hprev, hpar, (hout.mp hw).2⟩
        · simp at hm
      · rintro ⟨⟨hadj, hrest⟩, hpv, hvp, hc⟩
        have hv := (target_unique longer odd t v ht).mp ⟨hadj, hvp⟩
        subst v
        rw [ite_eq_left hpv]
        exact List.mem_map.mpr ⟨vs, hout.mpr ⟨hrest, hc⟩, rfl⟩

def inactiveRoutes (r : Nat) (longer : Bool) (us : List Nat) : List (List Nat) :=
  routeChain r longer true 0 us

theorem inactiveRoutes_length (r : Nat) (longer : Bool) (us : List Nat)
    (h : InBounds r 0 us) :
    (inactiveRoutes r longer us).length = evenCount r longer us :=
  routeChain_length r longer true 0 0 us h

theorem inactiveRoutes_nodup (r : Nat) (longer : Bool) (us : List Nat)
    (_h : InBounds r 0 us) : (inactiveRoutes r longer us).Nodup :=
  routeChain_nodup r longer true 0 us

theorem mem_inactiveRoutes (r : Nat) (longer : Bool) (us vs : List Nat)
    (h : InBounds r 0 us) (he : us.length%2 = 0) :
    vs ∈ inactiveRoutes r longer us ↔ Linked longer us vs ∧
      Cover 0 (lineSize r longer) vs :=
  mem_routeChain r longer true 0 0 us vs h he rfl

/-- Enumerate all insertions before the next ordinary target. The second
    coordinate stores the extra mark. -/
def scanRoutes (r : Nat) (longer odd : Bool) (us : List Nat) (y : Nat) :
    List (List Nat × Nat) :=
  if y < lineSize r longer + 1 then
    ((routeChain r longer (!odd) y us).map fun vs => (vs,y)) ++
      scanRoutes r longer odd us (y+2)
  else []
termination_by lineSize r longer + 1 - y
decreasing_by omega

private theorem scan_length (r : Nat) (longer odd : Bool) (left : Nat)
    (us : List Nat) (y : Nat) (h : InBounds r left us) :
    (scanRoutes r longer odd us y).length =
      everySecond (lineSize r longer+1) (fun z => chainCount r longer (!odd) z us) y := by
  rw [scanRoutes, everySecond]
  split
  · rw [List.length_append, List.length_map, routeChain_length r longer (!odd) y left us h,
      scan_length r longer odd left us (y+2) h]
  · rfl
termination_by lineSize r longer + 1 - y
decreasing_by omega

private theorem mem_scan (r : Nat) (longer odd : Bool) (us vs : List Nat)
    (z y : Nat) :
    (vs,z) ∈ scanRoutes r longer odd us y ↔
      y ≤ z ∧ z ≤ lineSize r longer ∧ z%2 = y%2 ∧
      vs ∈ routeChain r longer (!odd) z us := by
  rw [scanRoutes]
  split
  · rw [List.mem_append, mem_scan r longer odd us vs z (y+2)]
    constructor
    · intro hm
      rcases hm with hm | ⟨hl, hu, hp, hm⟩
      · obtain ⟨ws, hw, he⟩ := List.mem_map.mp hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨Nat.le_refl _, by omega, rfl, hw⟩
      · exact ⟨by omega, hu, by omega, hm⟩
    · rintro ⟨hl, hu, hp, hm⟩
      by_cases hz : z = y
      · subst z
        exact Or.inl (List.mem_map.mpr ⟨vs, hm, rfl⟩)
      · exact Or.inr ⟨by omega, hu, by omega, hm⟩
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨hl, hu, _⟩
    omega
termination_by lineSize r longer + 1 - y
decreasing_by omega

private theorem scan_nodup (r : Nat) (longer odd : Bool) (us : List Nat)
    (y : Nat) : (scanRoutes r longer odd us y).Nodup := by
  rw [scanRoutes]
  split
  · rw [List.nodup_append]
    refine ⟨injective_map_nodup _ (fun _ _ h => (Prod.mk.inj h).1)
      (routeChain_nodup _ _ _ _ _), scan_nodup r longer odd us (y+2), ?_⟩
    intro a ha b hb he
    obtain ⟨ws, _, rfl⟩ := List.mem_map.mp ha
    subst b
    have hl := ((mem_scan r longer odd us ws y (y+2)).mp hb).1
    omega
  · exact List.nodup_nil
termination_by lineSize r longer + 1 - y
decreasing_by omega

private theorem mem_here (r : Nat) (longer odd : Bool) (prev left : Nat)
    (us vs : List Nat) (y : Nat) (h : InBounds r left us)
    (ho : us.length%2 = parityBit odd) (hp : prev%2 = parityBit (!odd)) :
    (vs,y) ∈ scanRoutes r longer odd us (prev+1) ↔
    Linked longer us vs ∧ Cover prev (lineSize r longer) (y::vs) := by
  rw [mem_scan, cover_cons' prev _ y vs odd hp]
  have hbit : (prev+1)%2 = parityBit odd := by
    cases odd <;> simp [parityBit] at * <;> omega
  rw [hbit]
  constructor
  · rintro ⟨hlt, _, hy, hm⟩
    obtain ⟨hadj, hc⟩ := (mem_routeChain r longer (!odd) y left us vs h
      (by simpa using ho) (by simpa using hy)).mp hm
    exact ⟨hadj, hlt, hy, hc⟩
  · rintro ⟨hadj, hlt, hy, hc⟩
    exact ⟨hlt, cover_before hc, hy,
      (mem_routeChain r longer (!odd) y left us vs h
        (by simpa using ho) (by simpa using hy)).mpr ⟨hadj, hc⟩⟩

private def prefixTarget (v : Nat) (z : List Nat × Nat) := (v::z.1, z.2)

/-- Try the current insertion slot, then move one forced target to the
    prefix and recursively try all later slots. -/
def routeInsert (r : Nat) (longer odd : Bool) (prev : Nat) :
    List Nat → List (List Nat × Nat)
  | [] => scanRoutes r longer odd [] (prev+1)
  | t::ts =>
    scanRoutes r longer odd (t::ts) (prev+1) ++
    (if prev < target longer odd t then
       (routeInsert r longer (!odd) (target longer odd t) ts).map
         (prefixTarget (target longer odd t))
     else [])

private theorem routeInsert_length (r : Nat) (longer odd : Bool) (prev left : Nat)
    (us : List Nat) (h : InBounds r left us) :
    (routeInsert r longer odd prev us).length =
      (insertCore r longer odd prev us).sum := by
  induction us generalizing odd prev left with
  | nil =>
    rw [routeInsert, scan_length r longer odd left [] _ h, insertCore]
    rfl
  | cons t ts ih =>
    rw [routeInsert, List.length_append, scan_length r longer odd left _ _ h,
      insertCore, List.sum_cons]
    split
    · rw [List.length_map, ih (!odd) _ t h.2]
      rfl
    · rw [List.sum_replicate_nat, Nat.mul_zero]
      rfl

private theorem routeInsert_nodup (r : Nat) (longer odd : Bool) (prev left : Nat)
    (us : List Nat) (h : InBounds r left us) :
    (routeInsert r longer odd prev us).Nodup := by
  induction us generalizing odd prev left with
  | nil => exact scan_nodup r longer odd [] _
  | cons t ts ih =>
    obtain ⟨hlt, hts⟩ := h
    have ht : 0 < t := by omega
    rw [routeInsert]
    split
    · rw [List.nodup_append]
      refine ⟨scan_nodup _ _ _ _ _, ?_, ?_⟩
      · apply injective_map_nodup _ _ (ih (!odd) _ t hts)
        intro a b he
        simpa [prefixTarget, Prod.ext_iff] using he
      · intro a ha b hb he
        obtain ⟨⟨vs, y⟩, _, rfl⟩ := List.mem_map.mp hb
        subst a
        have hm := ((mem_scan r longer odd (t::ts)
          (target longer odd t :: vs) y (prev+1)).mp ha).2.2.2
        rw [routeChain] at hm
        split at hm
        · obtain ⟨ws, _, heq⟩ := List.mem_map.mp hm
          have hh := (List.cons.inj heq).1
          have hbit := bit_tgt longer (!odd) t ht
          rw [hh, bit_tgt longer odd t ht] at hbit
          cases odd <;> contradiction
        · simp at hm
    · simpa using scan_nodup r longer odd (t::ts) (prev+1)

private theorem mem_routeInsert (r : Nat) (longer odd : Bool) (prev left : Nat)
    (us vs : List Nat) (y : Nat) (h : InBounds r left us)
    (ho : us.length%2 = parityBit odd) (hp : prev%2 = parityBit (!odd)) :
    (vs,y) ∈ routeInsert r longer odd prev us ↔
    Linked longer us vs ∧ ∃ i, i ≤ vs.length ∧
      Cover prev (lineSize r longer) (vs.insertIdx i y) := by
  induction us generalizing odd prev left vs with
  | nil =>
    rw [routeInsert, mem_here r longer odd prev left [] vs y h ho hp]
    cases vs <;> simp [Linked]
  | cons t ts ih =>
    rw [routeInsert, List.mem_append,
      mem_here r longer odd prev left (t::ts) vs y h ho hp]
    obtain ⟨hlt, hts⟩ := h
    have ht : 0 < t := by omega
    have htspar := bit_flip odd ts.length ho
    have htp : target longer odd t % 2 = parityBit (!!odd) := by
      simpa using bit_tgt longer odd t ht
    cases vs with
    | nil => split <;> simp [Linked, prefixTarget]
    | cons v vs =>
      have hout := ih (!odd) (target longer odd t) t vs hts htspar htp
      constructor
      · rintro (⟨hl, hc⟩ | hm)
        · exact ⟨hl, 0, Nat.zero_le _, hc⟩
        · split at hm
          · rename_i hprev
            obtain ⟨⟨ws, z⟩, hw, he⟩ := List.mem_map.mp hm
            simp only [prefixTarget, Prod.mk.injEq, List.cons.injEq] at he
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
            obtain ⟨hadj, hpar⟩ := (target_unique longer odd t _ ht).mpr rfl
            obtain ⟨hl, i, hi, hc⟩ := hout.mp hw
            refine ⟨⟨hadj, hl⟩, i+1, Nat.succ_le_succ hi, ?_⟩
            rw [List.insertIdx_succ_cons, cover_cons' prev _ _ _ odd hp]
            exact ⟨hprev, hpar, hc⟩
          · simp at hm
      · rintro ⟨hl, i, hi, hc⟩
        cases i with
        | zero => exact Or.inl ⟨hl, hc⟩
        | succ i =>
          rw [List.insertIdx_succ_cons, cover_cons' prev _ _ _ odd hp] at hc
          obtain ⟨hpv, hpar, hcov⟩ := hc
          obtain ⟨hadj, hrest⟩ := hl
          have he := (target_unique longer odd t v ht).mp ⟨hadj, hpar⟩
          subst v
          right
          rw [ite_eq_left hpv]
          exact List.mem_map.mpr ⟨(vs,y),
            hout.mpr ⟨hrest, i, Nat.le_of_succ_le_succ hi, hcov⟩, rfl⟩

/-- Each result consists of the targets of us, in source order, and the
    one additional target y supplied by the opposite odd line. -/
def activeRoutes (r : Nat) (longer : Bool) (us : List Nat) :
    List (List Nat × Nat) := routeInsert r longer true 0 us

theorem activeRoutes_length (r : Nat) (longer : Bool) (us : List Nat)
    (h : InBounds r 0 us) :
    (activeRoutes r longer us).length = (insertionSlots r longer us).sum :=
  routeInsert_length r longer true 0 0 us h

theorem activeRoutes_nodup (r : Nat) (longer : Bool) (us : List Nat)
    (h : InBounds r 0 us) : (activeRoutes r longer us).Nodup :=
  routeInsert_nodup r longer true 0 0 us h

theorem mem_activeRoutes (r : Nat) (longer : Bool) (us vs : List Nat) (y : Nat)
    (h : InBounds r 0 us) (ho : us.length%2 = 1) :
    (vs,y) ∈ activeRoutes r longer us ↔
    Linked longer us vs ∧ ∃ i, i ≤ vs.length ∧
      Cover 0 (lineSize r longer) (vs.insertIdx i y) :=
  mem_routeInsert r longer true 0 0 us vs y h ho rfl

end A403080

namespace A403080

/-- The first list goes to the middle of the active triple. Insert one
    mark from its opposite odd side. The complementary list goes to the
    other, inactive, even line, where there is no insertion. -/
def localWays (r : Nat) (longer : Bool) (xs : List Nat) : Nat :=
  ((oddPairs xs).map fun z =>
    (insertionSlots r longer z.1).sum * evenCount r (!longer) z.2).sum

theorem localWays_eq (r h : Nat) (longer : Bool) (xs : List Nat)
    (hlen : xs.length = 2*h+1) (hbd : InBounds r 0 xs)
    (hfirst : xs.headD 0 % 2 = 1) (hlast : xs.getLastD 0 % 2 = 1) :
    localWays r longer xs = 4^h * (if longer then r+1 else r-1) := by
  rw [← totalSlots r h longer xs hlen hbd hfirst hlast]
  rw [localWays, oddSplits, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  obtain ⟨hu, hv, hl, ho⟩ := oddPairs_sound hz
  have hev : z.2.length % 2 = 0 := by omega
  rw [insertionSlots_eq r longer z.1 (hbd.sublist hu) ho,
    evenCount_eq r (!longer) z.2 (hbd.sublist hv) hev, Nat.mul_one]
  rfl

/-- Ordinary active triple: choose the one mark on the shorter odd side,
    then count the legal placements of both edges using the same procedure. -/
def ordinary (s : Nat) : Nat :=
  ((List.range s).map (fun i => localWays s true [2*i+1])).sum

theorem ordinary_eq (s : Nat) : ordinary s = s*(s+1) := by
  have he : (List.range s).map (fun i => localWays s true [2*i+1]) =
      (List.range s).map (fun _ => s+1) := by
    apply List.map_congr_left
    intro i hi
    have hlt := List.mem_range.mp hi
    have hb : InBounds s 0 [2*i+1] := by simp only [InBounds]; omega
    have hp : (2*i+1) % 2 = 1 := by omega
    simpa using localWays_eq s 0 true [2*i+1] rfl hb hp hp
  rw [ordinary, he]
  have constant_sum (xs : List Nat) :
      (xs.map (fun _ => s+1)).sum = xs.length * (s+1) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul,
        Nat.add_comm]
  rw [constant_sum, List.length_range]

end A403080

/-! ## Enumerations and the product over ordinary triples -/

/-!
Finite choices with explicit labels. No decidable equality on the labels
or on the alternatives is needed.
-/

namespace A403080

universe u v
variable {α : Type u} {β : Type v}

/-- Attach each option to the label that produced it. -/
def tagBind (xs : List α) (ys : α → List β) : List (α × β) :=
  xs.flatMap fun x => (ys x).map (fun y => (x, y))

theorem mem_tagBind (p : α × β) (xs : List α) (ys : α → List β) :
    p ∈ tagBind xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys p.1 := by
  rw [tagBind, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain ⟨y, hmem, rfl⟩ := List.mem_map.mp hy
    exact ⟨hx, hmem⟩
  · rintro ⟨hx, hy⟩
    exact ⟨p.1, hx, List.mem_map.mpr ⟨p.2, hy, rfl⟩⟩

theorem tagBind_length (xs : List α) (ys : α → List β) :
    (tagBind xs ys).length = (xs.map fun x => (ys x).length).sum := by
  simp only [tagBind, List.length_flatMap, List.length_map]

theorem tagBind_nodup {xs : List α} {ys : α → List β}
    (hx : xs.Nodup) (hy : ∀ x ∈ xs, (ys x).Nodup) :
    (tagBind xs ys).Nodup := by
  induction xs with
  | nil => simp [tagBind]
  | cons x xs ih =>
    obtain ⟨hnot, hxs⟩ := List.nodup_cons.mp hx
    have hys := hy x (by simp)
    have ht := ih hxs (fun z hz => hy z (List.mem_cons_of_mem x hz))
    change ((ys x).map (fun y => (x, y)) ++ tagBind xs ys).Nodup
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr ?_, ht, ?_⟩
    · exact hys.imp (fun h he => h (Prod.mk.inj he).2)
    · intro p hp q hq
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
      intro he
      subst q
      exact hnot ((mem_tagBind _ _ _).mp hq).1

private theorem sum_constant (xs : List α) (n : Nat) :
    (xs.map fun _ => n).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, ih,
      Nat.succ_mul, Nat.add_comm]

/-- A configuration chooses exactly one element of each list in order. -/
inductive Fits : List α → List (List α) → Prop where
  | nil : Fits [] []
  | cons {e : α} {options es : List α} {choices : List (List α)}
      (he : e ∈ options) (ht : Fits es choices) :
      Fits (e::es) (options::choices)

theorem Fits.length_eq {es : List α} {choices : List (List α)}
    (h : Fits es choices) : es.length = choices.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- Cartesian product of the lists of choices in their given order. -/
def configurations : List (List α) → List (List α)
  | [] => [[]]
  | options :: choices =>
    (tagBind options (fun _ => configurations choices)).map
      (fun p => p.1 :: p.2)

theorem configurations_length (choices : List (List α)) :
    (configurations choices).length = (choices.map List.length).prod := by
  induction choices with
  | nil => rfl
  | cons options choices ih =>
    rw [configurations, List.length_map, tagBind_length,
      sum_constant, ih, List.map_cons, List.prod_cons]

theorem mem_configurations (es : List α) (choices : List (List α)) :
    es ∈ configurations choices ↔ Fits es choices := by
  induction choices generalizing es with
  | nil =>
    rw [configurations, List.mem_singleton]
    constructor
    · rintro rfl
      exact Fits.nil
    · intro h
      cases h
      rfl
  | cons options choices ih =>
    rw [configurations, List.mem_map]
    constructor
    · rintro ⟨⟨e, tail⟩, hp, rfl⟩
      obtain ⟨he, ht⟩ := (mem_tagBind _ _ _).mp hp
      exact Fits.cons he ((ih tail).mp ht)
    · intro h
      cases h with
      | @cons e _ tail _ he ht =>
        exact ⟨(e, tail), (mem_tagBind _ _ _).mpr ⟨he, (ih tail).mpr ht⟩, rfl⟩

theorem configurations_nodup {choices : List (List α)}
    (h : ∀ es ∈ choices, es.Nodup) : (configurations choices).Nodup := by
  induction choices with
  | nil => simp [configurations]
  | cons options choices ih =>
    have ht := ih (fun es he => h es (List.mem_cons_of_mem options he))
    have hx := h options (by simp)
    have hp := tagBind_nodup (ys := fun _ => configurations choices)
      hx (fun _ _ => ht)
    rw [configurations]
    apply List.pairwise_map.mpr
    apply hp.imp
    intro a b hne he
    obtain ⟨hf, hs⟩ := List.cons.inj he
    exact hne (Prod.ext hf hs)

end A403080

namespace A403080

/- The centers of the active triples have even lengths. We store half the
length, counting the two halves of the square in their geometric order. -/

def side (n : Nat) : List Nat :=
  (List.range (n / 2)).map (fun i => 2*i+1)

def centers (n : Nat) : List Nat :=
  side n ++ (if n%2 = 1 then [n] else []) ++ (side n).reverse

def factor (s : Nat) : Nat := s*(s+1)

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => factorial k * (k+1)

theorem factorial_succ (k : Nat) : factorial (k+1) = factorial k * (k+1) := rfl

theorem side_length (n : Nat) : (side n).length = n/2 := by
  simp [side]

theorem centers_length (n : Nat) : (centers n).length = n := by
  unfold centers
  split <;> simp only [List.length_append, List.length_reverse, side_length,
    List.length_cons, List.length_nil] <;> omega

private theorem side_index (n k : Nat) (hk : k < n/2) :
    (side n)[k]? = some (2*k+1) := by
  rw [side, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem centers_index (n k : Nat) (hk : k < n) :
    (centers n)[k]? = some (min (2*k+1) (2*n-(2*k+1))) := by
  let mid := if n%2 = 1 then [n] else []
  have hm : mid.length = n%2 := by
    unfold mid
    split <;> simp only [List.length_cons, List.length_nil] <;> omega
  have hs := side_length n
  have hp : (side n ++ mid).length = n/2 + n%2 := by
    rw [List.length_append, hs, hm]
  change (side n ++ mid ++ (side n).reverse)[k]? = _
  by_cases h : k < (side n ++ mid).length
  · rw [List.getElem?_append_left h]
    by_cases h' : k < (side n).length
    · rw [List.getElem?_append_left h', side_index n k (by omega)]
      congr 1
      omega
    · rw [List.getElem?_append_right (by omega), show k - (side n).length = 0 by omega]
      have odd : n%2 = 1 := by omega
      rw [show mid = [n] by simp [mid, odd], List.getElem?_cons_zero]
      congr 1
      omega
  · rw [List.getElem?_append_right (by omega), List.getElem?_reverse (by omega),
        side_index n _ (by omega)]
    congr 1
    omega

private theorem side_prod_aux (m : Nat) :
    (((List.range m).map (fun i => 2*i+1)).map factor).prod = factorial (2*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.map_append,
        List.map_singleton, List.prod_append, List.prod_singleton, ih]
    rw [show 2*m.succ = (2*m+1)+1 by omega, factorial_succ, factorial_succ (2*m)]
    exact (Nat.mul_assoc _ _ _).symm

theorem side_prod (n : Nat) :
    ((side n).map factor).prod = factorial (n-n%2) := by
  rw [side, side_prod_aux, show 2*(n/2) = n-n%2 by omega]

theorem centers_prod (n : Nat) :
    ((centers n).map factor).prod = factorial (n-n%2) * factorial (n+n%2) := by
  rw [centers, List.map_append, List.prod_append, List.map_reverse, List.prod_reverse,
      List.map_append, List.prod_append, side_prod]
  split
  · have h : n+n%2 = (n-n%2+1)+1 := by omega
    rw [h, factorial_succ, factorial_succ (n-n%2), List.map_singleton, List.prod_singleton,
        show n-n%2+1 = n by omega, factor]
    ac_rfl
  · have h : n%2 = 0 := by omega
    simp [h]

/- Each possible odd length 2r-1 occurs twice. -/

def rising (n : Nat) := (List.range n).map Nat.succ

def oddRanks (n : Nat) := rising n ++ (rising n).reverse

theorem rising_length (n : Nat) : (rising n).length = n := by
  simp [rising]

theorem oddRanks_length (n : Nat) : (oddRanks n).length = 2*n := by
  rw [oddRanks, List.length_append, List.length_reverse, rising_length]
  omega

private theorem rising_index (n i : Nat) (hi : i < n) : (rising n)[i]? = some (i+1) := by
  rw [rising, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem oddRanks_index (n i : Nat) (hi : i < 2*n) :
    (oddRanks n)[i]? = some (min (i+1) (2*n-i)) := by
  have h := rising_length n
  rw [oddRanks]
  by_cases hi' : i < n
  · rw [List.getElem?_append_left (by omega), rising_index n i hi']
    congr 1
    omega
  · rw [List.getElem?_append_right (by omega), List.getElem?_reverse (by omega),
        rising_index n _ (by omega)]
    congr 1
    omega

theorem mem_oddRanks {n r : Nat} : r ∈ oddRanks n ↔ 1 ≤ r ∧ r ≤ n := by
  simp only [oddRanks, List.mem_append, List.mem_reverse, or_self, rising, List.mem_map,
    List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨r-1, by omega, by omega⟩

private theorem sum_rising (n M : Nat) (L : Nat → Nat)
    (h : ∀ r : Nat, 1 ≤ r → r ≤ n → 3 * L r = 2 * (r*r-1) * M) :
    9 * ((rising n).map L).sum = n*(n-1)*(2*n+5)*M := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    have hlast := h (n+1) (by omega) (by omega)
    have hprev := ih (fun r hr hle => h r hr (by omega))
    rw [show rising (n+1) = rising n ++ [n+1] by
      rw [rising, rising, List.range_succ, List.map_append, List.map_singleton]]
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Nat.mul_add, hprev, show 9 * L (n+1) = 3 * (3 * L (n+1)) by omega, hlast]
    rw [show (n+1)*(n+1) = n*(n+2)+1 by grind, Nat.add_sub_cancel]
    cases n
    · simp
    · simp only [Nat.succ_sub_one]
      grind

theorem sum_oddRanks (n M : Nat) (L : Nat → Nat)
    (h : ∀ r : Nat, 1 ≤ r → r ≤ n → 3 * L r = 2 * (r*r-1) * M) :
    9 * ((oddRanks n).map L).sum = 2*n*(n-1)*(2*n+5)*M := by
  rw [oddRanks, List.map_append, List.sum_append, List.map_reverse,
      List.sum_reverse, Nat.mul_add, sum_rising n M L h]
  grind

/- Enumerate the marks themselves. A new even position gives all the pairs
ending there. A new odd position completes all pairs already present. -/

def markPairs : Nat → List (List Nat)
  | 0 => []
  | k+1 => markPairs k ++ (List.range (k+1)).map (fun i => [2*i+1, 2*(k+1)])

def triples : Nat → List (List Nat)
  | 0 => []
  | k+1 => triples k ++ (markPairs k).map (fun xs => xs ++ [2*k+1])

theorem mem_markPairs_iff {k : Nat} {xs : List Nat} :
    xs ∈ markPairs k ↔
      ∃ a b : Nat, 1 ≤ a ∧ a ≤ b ∧ b ≤ k ∧ xs = [2*a-1, 2*b] := by
  induction k with
  | zero =>
    constructor
    · simp [markPairs]
    · rintro ⟨a, b, ha, hab, hb, _⟩
      omega
  | succ k ih =>
    rw [markPairs, List.mem_append, ih, List.mem_map]
    constructor
    · rintro (⟨a, b, ha, hab, hb, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨a, b, ha, hab, by omega, rfl⟩
      · have hi' := List.mem_range.mp hi
        exact ⟨i+1, k+1, by omega, by omega, by omega, by simp; omega⟩
    · rintro ⟨a, b, ha, hab, hb, rfl⟩
      by_cases h : b ≤ k
      · exact Or.inl ⟨a, b, ha, hab, h, rfl⟩
      · exact Or.inr ⟨a-1, List.mem_range.mpr (by omega), by simp; omega⟩

theorem mem_triples_iff {r : Nat} {xs : List Nat} :
    xs ∈ triples r ↔
      ∃ a b c : Nat, 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ r ∧ xs = [2*a-1, 2*b, 2*c-1] := by
  induction r with
  | zero =>
    constructor
    · simp [triples]
    · rintro ⟨a, b, c, ha, hab, hbc, hc, _⟩
      omega
  | succ r ih =>
    rw [triples, List.mem_append, ih, List.mem_map]
    constructor
    · rintro (⟨a, b, c, ha, hab, hbc, hc, rfl⟩ | ⟨ys, hy, rfl⟩)
      · exact ⟨a, b, c, ha, hab, hbc, by omega, rfl⟩
      · obtain ⟨a, b, ha, hab, hb, rfl⟩ := mem_markPairs_iff.mp hy
        refine ⟨a, b, r+1, ha, hab, by omega, by omega, ?_⟩
        rw [show 2*(r+1)-1 = 2*r+1 by omega]
        rfl
    · rintro ⟨a, b, c, ha, hab, hbc, hc, rfl⟩
      by_cases h : c ≤ r
      · exact Or.inl ⟨a, b, c, ha, hab, hbc, h, rfl⟩
      · refine Or.inr ⟨[2*a-1, 2*b], mem_markPairs_iff.mpr ⟨a, b, ha, hab, by omega, rfl⟩, ?_⟩
        rw [show 2*c-1 = 2*r+1 by omega]
        rfl

theorem triples_valid {r : Nat} {xs : List Nat} (h : xs ∈ triples r) :
    InBounds r 0 xs ∧ xs.length = 3 ∧ xs.map (fun x => x%2) = [1,0,1] := by
  obtain ⟨a, b, c, ha, hab, hbc, hc, rfl⟩ := mem_triples_iff.mp h
  simp [InBounds]
  omega

theorem triples_complete {r : Nat} {xs : List Nat} (hb : InBounds r 0 xs)
    (hp : xs.map (fun x => x%2) = [1,0,1]) : xs ∈ triples r := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => simp at hp
    | cons y xs =>
      cases xs with
      | nil => simp at hp
      | cons z xs =>
        simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hp
        obtain ⟨hx, hy, hz, rfl⟩ := hp
        simp only [InBounds] at hb
        refine mem_triples_iff.mpr ⟨(x+1)/2, y/2, (z+1)/2, by omega, by omega,
          by omega, by omega, ?_⟩
        simp
        omega

private theorem nodup_map_of_inj {α β : Type} (xs : List α) (f : α → β)
    (hx : xs.Nodup) (hf : ∀ a b : α, f a = f b → a = b) :
    (xs.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun {a b} h he => h (hf a b he)) hx

theorem markPairs_nodup (k : Nat) : (markPairs k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [markPairs, List.nodup_append]
    refine ⟨ih, nodup_map_of_inj _ _ List.nodup_range ?_, ?_⟩
    · intro i j h
      simp only [List.cons.injEq] at h
      omega
    · intro xs hx ys hy
      obtain ⟨a, b, ha, hab, hb, rfl⟩ := mem_markPairs_iff.mp hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      intro h
      simp only [List.cons.injEq] at h
      omega

theorem triples_nodup (r : Nat) : (triples r).Nodup := by
  induction r with
  | zero => exact List.nodup_nil
  | succ r ih =>
    rw [triples, List.nodup_append]
    refine ⟨ih, nodup_map_of_inj _ _ (markPairs_nodup r)
      (fun _ _ he => List.append_cancel_right he), ?_⟩
    intro xs hx ys hy
    obtain ⟨a, b, c, ha, hab, hbc, hc, rfl⟩ := mem_triples_iff.mp hx
    obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, j, hi, hij, hj, rfl⟩ := mem_markPairs_iff.mp hz
    intro h
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    omega

theorem markPairs_length (k : Nat) : 2 * (markPairs k).length = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [markPairs, List.length_append, List.length_map, List.length_range, Nat.mul_add, ih]
    grind

theorem triples_length (r : Nat) :
    6 * (triples r).length = (r+1)*r*(r-1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [triples, List.length_append, List.length_map, Nat.mul_add, ih,
        show 6 * (markPairs r).length = 3 * (2 * (markPairs r).length) by omega,
        markPairs_length, Nat.succ_sub_one]
    cases r
    · rfl
    · rw [Nat.succ_sub_one]
      grind

private theorem uniform_sum (r M : Nat) (f : List Nat → Nat) (ts : List (List Nat))
    (hf : ∀ xs ∈ ts, r * f xs = 4 * M) :
    r * (ts.map f).sum = ts.length * (4*M) := by
  induction ts with
  | nil => simp
  | cons xs ts ih =>
    rw [List.map_cons, List.sum_cons, Nat.mul_add, hf xs (by simp),
        ih (fun ys hy => hf ys (by simp [hy])), List.length_cons, Nat.succ_mul ts.length]
    exact Nat.add_comm _ _

theorem triples_sum (r M : Nat) (hr : 1 ≤ r) (f : List Nat → Nat)
    (hf : ∀ xs ∈ triples r, r * f xs = 4 * M) :
    3 * ((triples r).map f).sum = 2*(r*r-1)*M := by
  apply Nat.mul_left_cancel (show 0 < r by omega)
  rw [Nat.mul_left_comm, uniform_sum r M f _ hf]
  calc
    3 * ((triples r).length * (4*M)) = 2 * (6 * (triples r).length) * M := by grind
    _ = r * (2*(r*r-1)*M) := by
      rw [triples_length]
      cases r with
      | zero => omega
      | succ k =>
        rw [Nat.succ_sub_one, show (k+1)*(k+1) = k*(k+2)+1 by grind,
            Nat.add_sub_cancel]
        grind

end A403080

namespace A403080

/- The final unmarked run has even length, so the last mark on an odd
line is odd. When no mark follows, use the previous boundary instead. -/
private theorem odd_gaps_tail {r left : Nat} {xs : List Nat}
    (hr : 0 < r) (hg : gaps left (2*r-1) xs) :
    InBounds r left xs ∧ xs.getLastD left % 2 = 1 := by
  induction xs generalizing left with
  | nil =>
    simp only [gaps, InBounds, List.getLastD_nil] at hg ⊢
    omega
  | cons x xs ih =>
    obtain ⟨hleft, _, htail⟩ := hg
    obtain ⟨hb, hlast⟩ := ih htail
    rw [List.getLastD_cons]
    exact ⟨⟨hleft, hb⟩, hlast⟩

theorem cover_odd_marks {r h : Nat} {xs : List Nat}
    (hc : Cover 0 (2*r-1) xs) (hlen : xs.length = 2*h+1) :
    InBounds r 0 xs ∧ xs.headD 0 % 2 = 1 ∧ xs.getLastD 0 % 2 = 1 := by
  have hp := cover_parity hc
  have hr : 0 < r := by omega
  have hg := (cover_iff _ _ _).mp hc
  obtain ⟨hb, hlast⟩ := odd_gaps_tail hr hg
  refine ⟨hb, ?_, hlast⟩
  cases xs with
  | nil => simp at hlen
  | cons x xs => simpa using hg.2.1

theorem cover_singleton_iff {r t : Nat} (hr : 0 < r) :
    Cover 0 (2*r-1) [t] ↔ 1 ≤ t ∧ t < 2*r ∧ t%2 = 1 := by
  rw [cover_iff]
  simp only [gaps]
  omega

theorem mem_triples_cover_iff {r : Nat} {xs : List Nat} :
    xs ∈ triples r ↔ Cover 0 (2*r-1) xs ∧ xs.length = 3 := by
  constructor
  · intro h
    obtain ⟨a, b, c, ha, hab, hbc, hc, rfl⟩ := mem_triples_iff.mp h
    refine ⟨?_, rfl⟩
    rw [cover_iff]
    simp only [gaps]
    omega
  · rintro ⟨hc, hlen⟩
    have hb := (cover_odd_marks (h := 1) hc hlen).1
    apply triples_complete hb
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      cases xs with
      | nil => simp at hlen
      | cons y xs =>
        obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp
          (show xs.length = 1 by simp only [List.length_cons] at hlen; omega)
        rw [cover_iff] at hc
        simp only [gaps] at hc
        simp
        omega

end A403080

namespace A403080

/-- A placement stores the two source lists, the targets on the active
    line together with its extra mark, and the inactive targets. -/
abbrev Placement := (List Nat × List Nat) × ((List Nat × Nat) × List Nat)

/-- The definition of validity does not assume any parity of the split.
    It only asks that the edges exist and the unused positions tile. -/
def Legal (r : Nat) (longer : Bool) (xs : List Nat) (p : Placement) : Prop :=
  Routing xs p.1.1 p.1.2 ∧
  Linked longer p.1.1 p.2.1.1 ∧
  (∃ i, i ≤ p.2.1.1.length ∧
    Cover 0 (lineSize r longer) (p.2.1.1.insertIdx i p.2.1.2)) ∧
  Linked (!longer) p.1.2 p.2.2 ∧
  Cover 0 (lineSize r (!longer)) p.2.2

/-- A duplicate-free enumeration of all assignments to both sides. -/
def placements (r : Nat) (longer : Bool) (xs : List Nat) : List Placement :=
  tagBind (oddPairs xs) fun z =>
    tagBind (activeRoutes r longer z.1) fun _ =>
      inactiveRoutes r (!longer) z.2

theorem Linked.length_eq {longer : Bool} {us vs : List Nat}
    (h : Linked longer us vs) : us.length = vs.length := by
  induction us generalizing vs with
  | nil => cases vs <;> simp [Linked] at *
  | cons u us ih =>
    cases vs with
    | nil => contradiction
    | cons v vs => exact congrArg Nat.succ (ih h.2)

private theorem source_bounds {r : Nat} {xs : List Nat}
    (h : Cover 0 (2*r-1) xs) (hr : 0 < r) : InBounds r 0 xs := by
  have hp := cover_parity h
  exact (cover_odd_marks (h := xs.length/2) h (by omega)).1

private theorem product_size {α β : Type} (xs : List α) (ys : List β) :
    (tagBind xs (fun _ => ys)).length = xs.length * ys.length := by
  rw [tagBind_length]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul,
        Nat.add_comm]

theorem placements_length (r : Nat) (longer : Bool) (xs : List Nat)
    (h : Cover 0 (2*r-1) xs) (hr : 0 < r) :
    (placements r longer xs).length = localWays r longer xs := by
  have hb := source_bounds h hr
  rw [placements, tagBind_length, localWays]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  obtain ⟨hu, hv, _⟩ := oddPairs_sound hz
  rw [product_size, activeRoutes_length r longer z.1 (hb.sublist hu),
    inactiveRoutes_length r (!longer) z.2 (hb.sublist hv)]

theorem placements_nodup (r : Nat) (longer : Bool) (xs : List Nat)
    (h : Cover 0 (2*r-1) xs) (hr : 0 < r) :
    (placements r longer xs).Nodup := by
  have hb := source_bounds h hr
  apply tagBind_nodup (oddPairs_nodup hb)
  intro z hz
  obtain ⟨hu, hv, _⟩ := oddPairs_sound hz
  exact tagBind_nodup (activeRoutes_nodup r longer z.1 (hb.sublist hu))
    (fun _ _ => inactiveRoutes_nodup r (!longer) z.2 (hb.sublist hv))

theorem mem_placements (r : Nat) (longer : Bool) (xs : List Nat) (p : Placement)
    (h : Cover 0 (2*r-1) xs) (hr : 0 < r) :
    p ∈ placements r longer xs ↔ Legal r longer xs p := by
  have hb := source_bounds h hr
  have hp := cover_parity h
  obtain ⟨⟨us, vs⟩, ⟨⟨as', y⟩, bs⟩⟩ := p
  rw [placements, mem_tagBind, mem_tagBind, Legal]
  simp only
  constructor
  · rintro ⟨hz, ha, hi⟩
    obtain ⟨hu, hv, hl, ho⟩ := oddPairs_sound hz
    simp only at hl ho
    have he : vs.length%2 = 0 := by omega
    obtain ⟨ha', hc⟩ := (mem_activeRoutes r longer us as' y
      (hb.sublist hu) ho).mp ha
    exact ⟨(oddPairs_iff.mp hz).1, ha', hc,
      (mem_inactiveRoutes r (!longer) vs bs (hb.sublist hv) he).mp hi⟩
  · rintro ⟨hz, ha, hc, hi, hcov⟩
    obtain ⟨hu, hv, hl⟩ := allSplits_sound (allSplits_iff.mpr hz)
    simp only at hl
    have hw := cover_parity hcov
    have he : vs.length%2 = 0 := by
      rw [hi.length_eq]
      cases longer <;> simp [lineSize] at hw <;> omega
    have ho : us.length%2 = 1 := by omega
    exact ⟨oddPairs_iff.mpr ⟨hz, ho⟩,
      (mem_activeRoutes r longer us as' y (hb.sublist hu) ho).mpr ⟨ha, hc⟩,
      (mem_inactiveRoutes r (!longer) vs bs (hb.sublist hv) he).mpr ⟨hi, hcov⟩⟩

end A403080

namespace A403080

/-- Number of unrestricted choices on all ordinary triples, using the
actual endpoint enumeration on the shorter odd side of each triple. -/
def maximumCount (n : Nat) := ((centers n).map ordinary).prod

theorem maximumCount_eq (n : Nat) :
    maximumCount n = factorial (n-n%2) * factorial (n+n%2) := by
  unfold maximumCount
  have ho : ordinary = factor := funext ordinary_eq
  rw [ho, centers_prod]

/-- Odd line i has index 2*i+1 and belongs to the triple with middle
index 4*(i/2)+2. The other neighboring line separates triples. -/
def rankAt (n i : Nat) := min (i+1) (2*n-i)
def midAt (n i : Nat) := min (2*(i/2)+1) (2*n-(2*(i/2)+1))
def grows (n i : Nat) : Bool := decide (rankAt n i = midAt n i)

theorem rankAt_bounds {n i : Nat} (hi : i < 2*n) :
    1 ≤ rankAt n i ∧ rankAt n i ≤ n := by
  unfold rankAt
  omega

theorem midAt_cases {n i : Nat} (hi : i < 2*n) :
    0 < midAt n i ∧ (rankAt n i = midAt n i ∨ rankAt n i = midAt n i+1) := by
  unfold rankAt midAt
  omega

theorem across_widths {n i : Nat} (hi : i < 2*n) :
    width n (4*(i/2)+2) = lineSize (rankAt n i) (grows n i) ∧
    width n (4*((i+1)/2)) = lineSize (rankAt n i) (!grows n i) := by
  by_cases h : rankAt n i = midAt n i
  · have hh : grows n i = true := by simp [grows, h]
    rw [hh]
    simp [lineSize, width, rankAt]
    unfold rankAt midAt at h
    omega
  · have hh : grows n i = false := by simp [grows, h]
    rw [hh]
    simp [lineSize, width, rankAt]
    unfold rankAt midAt at h
    omega

theorem remaining_product (xs : List Nat) (i s : Nat) (hi : xs[i]? = some s) :
    ((xs.eraseIdx i).map ordinary).prod * ordinary s = (xs.map ordinary).prod := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons t ts ih =>
    cases i with
    | zero =>
      simp at hi
      subst t
      simp [Nat.mul_comm]
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      simp only [List.eraseIdx_cons_succ, List.map_cons, List.prod_cons,
                 Nat.mul_assoc, ih i hi]

def others (n i : Nat) := (centers n).eraseIdx (i/2)

/-- Count the possible edge assignments with the specified marks xs
on odd line i. Free positions on every other odd line are summed out. -/
def prescribedCount (n i : Nat) (xs : List Nat) :=
  ((others n i).map ordinary).prod * localWays (rankAt n i) (grows n i) xs

theorem prescribedCount_eq (n i h : Nat) (xs : List Nat) (hi : i < 2*n)
    (hc : Cover 0 (width n (2*i+1)) xs) (hl : xs.length = 2*h+1) :
    rankAt n i * prescribedCount n i xs = 4^h * maximumCount n := by
  rw [odd_width hi] at hc
  obtain ⟨hb, hf, he⟩ := cover_odd_marks hc hl
  have hp : ((others n i).map ordinary).prod * ordinary (midAt n i) =
      maximumCount n := remaining_product _ _ _ (centers_index n (i/2) (by omega))
  have localIdent :
      rankAt n i * (if grows n i then rankAt n i+1 else rankAt n i-1) =
      ordinary (midAt n i) := by
    rw [ordinary_eq]
    have hh := midAt_cases hi
    simp only [grows, decide_eq_true_eq]
    split
    · rw [show rankAt n i = midAt n i by omega]
    · rw [show rankAt n i = midAt n i+1 by omega, Nat.add_sub_cancel, Nat.mul_comm]
  rw [prescribedCount, localWays_eq (rankAt n i) h _ _ hl hb hf he, ← hp, ← localIdent]
  ac_rfl

/-- Each summand uses one specific odd line, including the distinction
between the two diagonals of equal length on opposite sides of the center. -/
def byLine (n i : Nat) :=
  ((triples (rankAt n i)).map (prescribedCount n i)).sum

def penultimateCount (n : Nat) := ((List.range (2*n)).map (byLine n)).sum

theorem byLine_eq (n i : Nat) (hi : i < 2*n) :
    3 * byLine n i = 2 * (rankAt n i * rankAt n i - 1) * maximumCount n := by
  apply triples_sum (rankAt n i) (maximumCount n) (rankAt_bounds hi).1
  intro xs hx
  obtain ⟨hc, hl⟩ := mem_triples_cover_iff.mp hx
  rw [show 2 * rankAt n i - 1 = width n (2*i+1) from (odd_width hi).symm] at hc
  simpa using prescribedCount_eq n i 1 xs hi hc hl

theorem penultimateCount_eq (n : Nat) :
    9 * penultimateCount n = 2*n*(n-1)*(2*n+5)*maximumCount n := by
  let L : Nat → Nat := fun r => byLine n (r-1)
  have e (r : Nat) (hr : 1 ≤ r) (hr' : r ≤ n) :
      3 * L r = 2 * (r*r-1) * maximumCount n := by
    have eq := byLine_eq n (r-1) (by omega)
    rw [show rankAt n (r-1) = r by unfold rankAt; omega] at eq
    exact eq
  have eq : (List.range (2*n)).map (byLine n) = (oddRanks n).map L := by
    apply List.ext_getElem (by simp [oddRanks_length])
    intro i h1 h2
    have hi : i < 2*n := by simpa using h1
    have hidx := oddRanks_index n i hi
    simp only [List.getElem_map, List.getElem_range]
    have hri : (oddRanks n)[i]'(by rw [oddRanks_length]; exact hi) = rankAt n i :=
      (List.getElem?_eq_some_iff.mp hidx).choose_spec
    rw [hri]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
    rw [byLine_eq n i hi, e _ (rankAt_bounds hi).1 (rankAt_bounds hi).2]
  rw [penultimateCount, eq, sum_oddRanks n (maximumCount n) L e]

end A403080

namespace A403080

/-!
A certificate of a finite cardinality is a list enumerating a predicate
without duplicates. The predicate does not mention the enumeration.
The type need not have a computable equality or a pre-existing size.
-/
def Counts {α : Type} (P : α → Prop) (k : Nat) : Prop :=
  ∃ xs : List α, xs.Nodup ∧ (∀ a, a ∈ xs ↔ P a) ∧ xs.length = k

theorem Counts.unique {α : Type} {P : α → Prop} {k j : Nat}
    (h : Counts P k) (h' : Counts P j) : k = j := by
  obtain ⟨xs, hx, he, rfl⟩ := h
  obtain ⟨ys, hy, hf, rfl⟩ := h'
  exact ((List.perm_ext_iff_of_nodup hx hy).mpr fun x => (he x).trans (hf x).symm).length_eq

private theorem fixedSize {α : Type} (xs : List α) (n : Nat) :
    (xs.map fun _ => n).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, ih,
      Nat.succ_mul, Nat.add_comm]

def combine {α β : Type} (xs : List α) (ys : List β) :=
  tagBind xs (fun _ => ys)

theorem combine_length {α β : Type} (xs : List α) (ys : List β) :
    (combine xs ys).length = xs.length * ys.length := by
  rw [combine, tagBind_length, fixedSize]

theorem combine_nodup {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (combine xs ys).Nodup :=
  tagBind_nodup hx fun _ _ => hy

theorem mem_combine {α β : Type} (z : α × β) (xs : List α) (ys : List β) :
    z ∈ combine xs ys ↔ z.1 ∈ xs ∧ z.2 ∈ ys := mem_tagBind _ _ _

/-- An ordinary triple is stored by the unique mark on its shorter odd
line (index a denotes position 2a+1), the grid routes from that line,
and the target of the opposite odd line. When both sides are of equal
length, choose the earlier odd line. -/
abbrev Block := Nat × Placement

def ordinaryOptions (s : Nat) : List Block :=
  tagBind (List.range s) (fun a => placements s true [2*a+1])

theorem ordinaryOptions_length (s : Nat) :
    (ordinaryOptions s).length = ordinary s := by
  rw [ordinaryOptions, tagBind_length, ordinary]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have ha' := List.mem_range.mp ha
  exact placements_length _ _ _ ((cover_singleton_iff (by omega)).mpr
    ⟨by omega, by omega, by omega⟩) (by omega)

theorem ordinaryOptions_nodup (s : Nat) : (ordinaryOptions s).Nodup := by
  apply tagBind_nodup List.nodup_range
  intro a ha
  have ha' := List.mem_range.mp ha
  exact placements_nodup _ _ _ ((cover_singleton_iff (by omega)).mpr
    ⟨by omega, by omega, by omega⟩) (by omega)

def ordinaryLegal (s : Nat) (b : Block) : Prop :=
  Cover 0 (2*s-1) [2*b.1+1] ∧ Legal s true [2*b.1+1] b.2

theorem ordinary_mem (s : Nat) (b : Block) :
    b ∈ ordinaryOptions s ↔ ordinaryLegal s b := by
  rw [ordinaryOptions, mem_tagBind, List.mem_range, ordinaryLegal]
  by_cases hs : 0 < s
  · have eq : b.1 < s ↔ Cover 0 (2*s-1) [2*b.1+1] := by
      rw [cover_singleton_iff hs]
      omega
    rw [eq]
    exact and_congr_right (fun h => mem_placements s true _ _ h hs)
  · have he : s = 0 := by omega
    subst s
    simp [cover_iff, gaps]

/-- A legal list has one local matching per triple, in geometric order. -/
def ordinaryBoard : List Nat → List Block → Prop
  | [], [] => True
  | s::ss, b::bs => ordinaryLegal s b ∧ ordinaryBoard ss bs
  | _, _ => False

def ordinaryBoards (sizes : List Nat) :=
  configurations (sizes.map ordinaryOptions)

theorem ordinaryBoards_length (sizes : List Nat) :
    (ordinaryBoards sizes).length = (sizes.map ordinary).prod := by
  rw [ordinaryBoards, configurations_length, List.map_map]
  have ho : List.length ∘ ordinaryOptions = ordinary := funext ordinaryOptions_length
  rw [ho]

theorem ordinaryBoards_nodup (sizes : List Nat) :
    (ordinaryBoards sizes).Nodup := by
  apply configurations_nodup
  intro es he
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
  exact ordinaryOptions_nodup s

theorem ordinaryBoards_mem (sizes : List Nat) (bs : List Block) :
    bs ∈ ordinaryBoards sizes ↔ ordinaryBoard sizes bs := by
  induction sizes generalizing bs with
  | nil => cases bs <;> simp [ordinaryBoards, configurations, ordinaryBoard]
  | cons s ss ih =>
    cases bs with
    | nil => simp [ordinaryBoards, configurations, ordinaryBoard]
    | cons b bs =>
      rw [ordinaryBoard, ← ordinary_mem, ← ih]
      simp only [ordinaryBoards, List.map_cons, mem_configurations]
      constructor
      · intro h
        cases h with
        | cons he ht => exact ⟨he, ht⟩
      · rintro ⟨he, ht⟩
        exact Fits.cons he ht

/-- One designated odd line in place of the ordinary triple at index i/2.
Both adjacent even lines are tested for legal grid links and diagonal fills.
The opposite odd line contributes the unique neighbor of the inserted mark. -/
abbrev MarkedBoard := Placement × List Block

def prescribed (n i : Nat) (xs : List Nat) (z : MarkedBoard) : Prop :=
  i < 2*n ∧ Cover 0 (width n (2*i+1)) xs ∧
  Legal (rankAt n i) (grows n i) xs z.1 ∧ ordinaryBoard (others n i) z.2

def prescribedBoards (n i : Nat) (xs : List Nat) : List MarkedBoard :=
  combine (placements (rankAt n i) (grows n i) xs) (ordinaryBoards (others n i))

theorem prescribedBoards_spec {n i : Nat} {xs : List Nat} (hi : i < 2*n)
    (hc : Cover 0 (width n (2*i+1)) xs) :
    (prescribedBoards n i xs).Nodup ∧
    (∀ z, z ∈ prescribedBoards n i xs ↔ prescribed n i xs z) ∧
    (prescribedBoards n i xs).length = prescribedCount n i xs := by
  have hcov : Cover 0 (2*rankAt n i - 1) xs := by
    rw [odd_width hi] at hc
    exact hc
  have hr := (rankAt_bounds hi).1
  refine ⟨combine_nodup (placements_nodup _ _ _ hcov hr) (ordinaryBoards_nodup _),
    fun z => ?_, ?_⟩
  · rw [prescribedBoards, mem_combine, prescribed, mem_placements _ _ _ _ hcov hr,
        ordinaryBoards_mem]
    simp only [hi, hc, true_and]
  · rw [prescribedBoards, combine_length, placements_length _ _ _ hcov hr,
        ordinaryBoards_length, prescribedCount, Nat.mul_comm]

/-- The exceptional line label, its positions, and all remaining choices. -/
abbrev NearBoard := Nat × List Nat × MarkedBoard

def twoBelow (n : Nat) (z : NearBoard) : Prop :=
  z.2.1.length = 3 ∧ prescribed n z.1 z.2.1 z.2.2

def nearBoards (n : Nat) : List NearBoard :=
  tagBind (List.range (2*n)) fun i =>
    tagBind (triples (rankAt n i)) (prescribedBoards n i)

theorem nearBoards_spec (n : Nat) :
    (nearBoards n).Nodup ∧
    (∀ z, z ∈ nearBoards n ↔ twoBelow n z) ∧
    (nearBoards n).length = penultimateCount n := by
  refine ⟨?_, ?_, ?_⟩
  · apply tagBind_nodup List.nodup_range
    intro i hi
    have hi' := List.mem_range.mp hi
    apply tagBind_nodup (triples_nodup _)
    intro xs hx
    have hc := (mem_triples_cover_iff.mp hx).1
    exact (prescribedBoards_spec hi' (by rw [odd_width hi']; exact hc)).1
  · rintro ⟨i,xs,z⟩
    simp only [nearBoards, mem_tagBind, List.mem_range, mem_triples_cover_iff, twoBelow]
    constructor
    · rintro ⟨hi, ⟨hc, hl⟩, hz⟩
      refine ⟨hl, ?_⟩
      have he : Cover 0 (width n (2*i+1)) xs := by rw [odd_width hi]; exact hc
      exact ((prescribedBoards_spec hi he).2.1 z).mp hz
    · rintro ⟨hl, hz⟩
      have hi := hz.1
      have hc := hz.2.1
      refine ⟨hi, ⟨?_,hl⟩, ((prescribedBoards_spec hi hc).2.1 z).mpr hz⟩
      rw [odd_width hi] at hc
      exact hc
  · rw [nearBoards, tagBind_length, penultimateCount]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [tagBind_length, byLine]
    apply congrArg List.sum
    apply List.map_congr_left
    intro xs hx
    have hc := (mem_triples_cover_iff.mp hx).1
    exact (prescribedBoards_spec hi' (by rw [odd_width hi']; exact hc)).2.2

/-- The three cardinality certificates concern explicit, duplicate-free
lists of matches encoded by ordered grid edges on the diagonal lines. -/
theorem maximum_matchings (n : Nat) :
    Counts (ordinaryBoard (centers n)) (factorial (n-n%2) * factorial (n+n%2)) :=
  ⟨ordinaryBoards (centers n), ordinaryBoards_nodup _, ordinaryBoards_mem _,
    (ordinaryBoards_length _).trans (maximumCount_eq n)⟩

theorem uniform_matchings (n i h : Nat) (xs : List Nat) (hi : i < 2*n)
    (hc : Cover 0 (width n (2*i+1)) xs) (hl : xs.length = 2*h+1) :
    ∃ k, Counts (prescribed n i xs) k ∧
      rankAt n i * k = 4^h * (factorial (n-n%2) * factorial (n+n%2)) := by
  obtain ⟨hn, hm, he⟩ := prescribedBoards_spec hi hc
  exact ⟨_, ⟨_, hn, hm, he⟩, (prescribedCount_eq n i h xs hi hc hl).trans
    (by rw [maximumCount_eq])⟩

theorem penultimate_matchings (n : Nat) :
    ∃ k, Counts (twoBelow n) k ∧
      9*k = 2*n*(n-1)*(2*n+5) * (factorial (n-n%2) * factorial (n+n%2)) := by
  obtain ⟨hn, hm, he⟩ := nearBoards_spec n
  exact ⟨_, ⟨_, hn, hm, he⟩, (penultimateCount_eq n).trans (by rw [maximumCount_eq])⟩

end A403080

/-! ## From line ranks to grid edges -/

namespace A403080

/- The index i of an odd line starts at zero. The geometric line number
2*i+1 and each position on a line start at one. The inactive neighbor
at an extreme of the square is an empty boundary line. -/

def activeAt (i : Nat) := 4*(i/2)+2
def inactiveAt (i : Nat) := 4*((i+1)/2)
def oppositeAt (i : Nat) := if i%2 = 0 then 2*i+3 else 2*i-1

/-- Horizontal or vertical adjacency in either direction. -/
def acrossAt (n d t e q : Nat) : Prop :=
  stepAcross (vertex n d t) (vertex n e q) ∨
  stepAcross (vertex n e q) (vertex n d t)

theorem block_widths {n k : Nat} (hk : k < n) :
    let d := 4*k+2
    let s := min (2*k+1) (2*n-(2*k+1))
    0 < s ∧ width n d = 2*s ∧
      ((width n (d-1) = 2*s-1 ∧ width n (d-2) = 2*s-2 ∧
        (width n (d+1) = 2*s-1 ∨ width n (d+1) = 2*s+1)) ∨
       (width n (d+1) = 2*s-1 ∧ width n (d+2) = 2*s-2 ∧
        (width n (d-1) = 2*s-1 ∨ width n (d-1) = 2*s+1))) := by
  simp only [width]
  omega

/-- Use the odd side nearer the boundary. Either choice is valid at the
central triple, where the two odd sides have equal widths. -/
def shortIndex (n k : Nat) := if 4*k+2 ≤ 2*n then 2*k else 2*k+1

theorem shortIndex_geometry {n k : Nat} (hk : k < n) :
    let i := shortIndex n k
    let s := min (2*k+1) (2*n-(2*k+1))
    i < 2*n ∧ i/2 = k ∧ rankAt n i = s ∧ grows n i = true ∧
      activeAt i = 4*k+2 ∧ width n (2*i+1) = 2*s-1 ∧
      width n (inactiveAt i) = 2*s-2 := by
  have hg : grows n (shortIndex n k) = true := by
    unfold grows
    apply decide_eq_true
    simp only [rankAt, midAt, shortIndex]
    split <;> omega
  simp only [hg, true_and]
  simp only [shortIndex, activeAt, inactiveAt, rankAt, width]
  split <;> omega

theorem opposite_width {n i : Nat} (hi : i < 2*n) :
    1 ≤ oppositeAt i ∧ oppositeAt i < 4*n ∧
    (activeAt i+1 = oppositeAt i ∨ oppositeAt i+1 = activeAt i) ∧
    width n (activeAt i) = 2*midAt n i ∧
    (width n (oppositeAt i) = 2*midAt n i-1 ∨
     width n (oppositeAt i) = 2*midAt n i+1) := by
  simp only [oppositeAt, activeAt, width, midAt]
  split <;> omega

private theorem across_by_width {n d e t q : Nat} (longer : Bool)
    (hd : d ≤ 4*n) (he : e ≤ 4*n) (ha : d+1 = e ∨ e+1 = d)
    (ht : 1 ≤ t)
    (hw : width n e = if longer then width n d+1 else width n d-1) :
    acrossAt n d t e q ↔ q = t ∨ q = shifted longer t := by
  rw [acrossAt, across_iff, across_iff]
  cases longer <;> simp only [width, shifted, Bool.false_eq_true, ite_false, ite_true] at hw ⊢ <;>
    split <;> split <;> omega

theorem active_across_iff {n i t q : Nat} (hi : i < 2*n) (ht : 1 ≤ t) :
    acrossAt n (2*i+1) t (activeAt i) q ↔ q = t ∨ q = shifted (grows n i) t := by
  apply across_by_width _ (by omega) (by unfold activeAt; omega)
    (by unfold activeAt; omega) ht
  rw [activeAt, (across_widths hi).1, odd_width hi]
  have h := (rankAt_bounds hi).1
  change lineSize (rankAt n i) (grows n i) =
    if grows n i then 2*rankAt n i-1+1 else 2*rankAt n i-1-1
  unfold lineSize
  split <;> omega

theorem inactive_across_iff {n i t q : Nat} (hi : i < 2*n) (ht : 1 ≤ t) :
    acrossAt n (2*i+1) t (inactiveAt i) q ↔ q = t ∨ q = shifted (!grows n i) t := by
  apply across_by_width _ (by omega) (by unfold inactiveAt; omega)
    (by unfold inactiveAt; omega) ht
  rw [inactiveAt, (across_widths hi).2, odd_width hi]
  have h := (rankAt_bounds hi).1
  change lineSize (rankAt n i) (!grows n i) =
    if !grows n i then 2*rankAt n i-1+1 else 2*rankAt n i-1-1
  unfold lineSize
  split <;> omega

/-- The free mark on the opposite odd line is fixed by the insertion
position y on the even line. Its remaining vertices have a cover. -/
theorem opposite_unique {n i y : Nat} (hi : i < 2*n)
    (hy : 1 ≤ y) (hb : y ≤ width n (activeAt i)) :
    ∃ x : Nat, (Cover 0 (width n (oppositeAt i)) [x] ∧
      acrossAt n (activeAt i) y (oppositeAt i) x) ∧
      ∀ z : Nat, Cover 0 (width n (oppositeAt i)) [z] →
        acrossAt n (activeAt i) y (oppositeAt i) z → z = x := by
  obtain ⟨hlo, hhi, hadj, hm, hw⟩ := opposite_width hi
  let short := decide (width n (oppositeAt i) = 2*midAt n i-1)
  have hs : width n (oppositeAt i) =
      if short then 2*midAt n i-1 else 2*midAt n i+1 := by
    simp only [short, decide_eq_true_eq]
    split <;> omega
  have hu (x : Nat) : Cover 0 (width n (oppositeAt i)) [x] ↔
      1 ≤ x ∧ x ≤ (if short then 2*midAt n i-1 else 2*midAt n i+1) ∧ x%2=1 := by
    rw [cover_iff, hs]
    simp only [gaps]
    split <;> omega
  have he (x : Nat) : acrossAt n (activeAt i) y (oppositeAt i) x ↔
      (if short then y=x ∨ y=x+1 else x=y ∨ x=y+1) := by
    have hlen : width n (oppositeAt i) =
        if !short then width n (activeAt i)+1 else width n (activeAt i)-1 := by
      rw [hs, hm]
      cases short <;> rfl
    rw [across_by_width (!short) (by unfold activeAt; omega) (by omega) hadj hy hlen]
    cases short <;> simp [shifted] <;> omega
  rw [hm] at hb
  obtain ⟨x, ⟨hx, hx', hxodd, hxy⟩, huniq⟩ := one_neighbor hy hb short
  refine ⟨x, ⟨(hu x).mpr ⟨hx, hx', hxodd⟩, (he x).mpr hxy⟩, ?_⟩
  intro z hz hez
  obtain ⟨hz₁, hz₂, hz₃⟩ := (hu z).mp hz
  exact huniq z hz₁ hz₂ hz₃ ((he z).mp hez)

end A403080

namespace A403080

/-- Match the two ordered lists using horizontal or vertical board edges. -/
def EdgeLinks (n d e : Nat) (us vs : List Nat) : Prop :=
  us.length = vs.length ∧ ∀ z ∈ us.zip vs, acrossAt n d z.1 e z.2

/-- A local placement in board coordinates. The insertion mark on the
active line must attach to the single mark on the other odd line. -/
def GeomLegal (n i : Nat) (xs : List Nat) (p : Placement) : Prop :=
  Routing xs p.1.1 p.1.2 ∧
  EdgeLinks n (2*i+1) (activeAt i) p.1.1 p.2.1.1 ∧
  (∃ j, j ≤ p.2.1.1.length ∧
    Cover 0 (width n (activeAt i)) (p.2.1.1.insertIdx j p.2.1.2)) ∧
  EdgeLinks n (2*i+1) (inactiveAt i) p.1.2 p.2.2 ∧
  Cover 0 (width n (inactiveAt i)) p.2.2 ∧
  ∃ x : Nat, Cover 0 (width n (oppositeAt i)) [x] ∧
    acrossAt n (activeAt i) p.2.1.2 (oppositeAt i) x

/-- The same incidence conditions with the opposite endpoint retained. -/
def GeomLegalAt (n i : Nat) (xs : List Nat) (p : Placement) (x : Nat) : Prop :=
  Routing xs p.1.1 p.1.2 ∧
  EdgeLinks n (2*i+1) (activeAt i) p.1.1 p.2.1.1 ∧
  (∃ j, j ≤ p.2.1.1.length ∧
    Cover 0 (width n (activeAt i)) (p.2.1.1.insertIdx j p.2.1.2)) ∧
  EdgeLinks n (2*i+1) (inactiveAt i) p.1.2 p.2.2 ∧
  Cover 0 (width n (inactiveAt i)) p.2.2 ∧
  Cover 0 (width n (oppositeAt i)) [x] ∧
  acrossAt n (activeAt i) p.2.1.2 (oppositeAt i) x

private theorem links_iff_linked {n d e : Nat} {us vs : List Nat} {longer : Bool}
    (hu : ∀ t ∈ us, 1 ≤ t)
    (hedge : ∀ t q, 1 ≤ t → (acrossAt n d t e q ↔ q = t ∨ q = shifted longer t)) :
    EdgeLinks n d e us vs ↔ Linked longer us vs := by
  induction us generalizing vs with
  | nil => cases vs <;> simp [EdgeLinks, Linked]
  | cons t ts ih =>
    cases vs with
    | nil => simp [EdgeLinks, Linked]
    | cons q qs =>
      have rest := ih (vs := qs) (fun z hz => hu z (List.mem_cons_of_mem _ hz))
      have ht := hu t (List.mem_cons.mpr (Or.inl rfl))
      rw [Linked, ← rest, ← hedge t q ht]
      simp only [EdgeLinks, List.length_cons, Nat.succ.injEq, List.zip_cons_cons,
        List.forall_mem_cons]
      exact and_left_comm

private theorem insertion_bounds {w y : Nat} {ys : List Nat}
    (h : ∃ j, j ≤ ys.length ∧ Cover 0 w (ys.insertIdx j y)) :
    1 ≤ y ∧ y ≤ w := by
  obtain ⟨j, hj, hc⟩ := h
  obtain ⟨_, _, _, _, ht, _⟩ := hc.tiling
  exact ht.mark_bounds ((List.mem_insertIdx hj).mpr (Or.inl rfl))

theorem geometric_iff {n i : Nat} {xs : List Nat} {p : Placement}
    (hi : i < 2*n) (hc : Cover 0 (width n (2*i+1)) xs) :
    GeomLegal n i xs p ↔ Legal (rankAt n i) (grows n i) xs p := by
  have hw : width n (activeAt i) = lineSize (rankAt n i) (grows n i) :=
    (across_widths hi).1
  have hf : width n (inactiveAt i) = lineSize (rankAt n i) (!grows n i) :=
    (across_widths hi).2
  unfold GeomLegal Legal
  rw [← hw, ← hf]
  apply and_congr_right
  intro hroute
  obtain ⟨ha, hb, _⟩ := allSplits_sound (allSplits_iff.mpr hroute)
  obtain ⟨_, _, _, _, ht, _⟩ := hc.tiling
  have he : EdgeLinks n (2*i+1) (activeAt i) p.1.1 p.2.1.1 ↔
      Linked (grows n i) p.1.1 p.2.1.1 :=
    links_iff_linked (fun t h => (ht.mark_bounds (ha.subset h)).1)
      (fun _ _ h => active_across_iff hi h)
  have hg : EdgeLinks n (2*i+1) (inactiveAt i) p.1.2 p.2.2 ↔
      Linked (!grows n i) p.1.2 p.2.2 :=
    links_iff_linked (fun t h => (ht.mark_bounds (hb.subset h)).1)
      (fun _ _ h => inactive_across_iff hi h)
  rw [he, hg]
  constructor
  · rintro ⟨he', hins, hg', hcov, _⟩
    exact ⟨he', hins, hg', hcov⟩
  · rintro ⟨he', hins, hg', hcov⟩
    obtain ⟨hlo, hhi⟩ := insertion_bounds hins
    obtain ⟨x, hx, _⟩ := opposite_unique hi hlo hhi
    exact ⟨he', hins, hg', hcov, x, hx⟩

theorem GeomLegalAt.forget {n i x : Nat} {xs : List Nat} {p : Placement}
    (h : GeomLegalAt n i xs p x) : GeomLegal n i xs p := by
  obtain ⟨hr, he, hi, hf, hc, hx⟩ := h
  exact ⟨hr, he, hi, hf, hc, x, hx⟩

theorem GeomLegalAt.unique {n i x z : Nat} {xs : List Nat} {p : Placement}
    (hi : i < 2*n) (hx : GeomLegalAt n i xs p x) (hz : GeomLegalAt n i xs p z) :
    x = z := by
  obtain ⟨_, _, hins, _, _, hxc, hxe⟩ := hx
  obtain ⟨_, _, _, _, _, hzc, hze⟩ := hz
  obtain ⟨hlo, hhi⟩ := insertion_bounds hins
  obtain ⟨_, _, huniq⟩ := opposite_unique hi hlo hhi
  exact (huniq x hxc hxe).trans (huniq z hzc hze).symm

theorem GeomLegal.with_opposite {n i : Nat} {xs : List Nat} {p : Placement}
    (h : GeomLegal n i xs p) (hi : i < 2*n) :
    ∃ x : Nat, GeomLegalAt n i xs p x ∧ ∀ z, GeomLegalAt n i xs p z → z = x := by
  obtain ⟨hr, he, hins, hf, hc, x, hx⟩ := h
  have hg : GeomLegalAt n i xs p x := ⟨hr, he, hins, hf, hc, hx⟩
  exact ⟨x, hg, fun _ hz => GeomLegalAt.unique hi hz hg⟩

theorem mem_geometric_placements {n i : Nat} {xs : List Nat} {p : Placement}
    (hi : i < 2*n) (hc : Cover 0 (width n (2*i+1)) xs) :
    p ∈ placements (rankAt n i) (grows n i) xs ↔
      ∃ x : Nat, GeomLegalAt n i xs p x ∧ ∀ z, GeomLegalAt n i xs p z → z = x := by
  have hodd : Cover 0 (2*rankAt n i-1) xs := by
    rw [odd_width hi] at hc
    exact hc
  rw [mem_placements _ _ _ _ hodd (rankAt_bounds hi).1, ← geometric_iff hi hc]
  constructor
  · exact fun h => h.with_opposite hi
  · rintro ⟨_, hg, _⟩
    exact hg.forget

end A403080

namespace A403080

/-- The list of ordinary blocks omits block e. Taking e = n omits
nothing. This lookup is used only for k < n and k different from e. -/
def atBlock (e : Nat) (bs : List Block) (k : Nat) : Block :=
  bs[if k < e then k else k-1]?.getD default

private theorem ordinary_indexed (ss : List Nat) (bs : List Block) :
    ordinaryBoard ss bs ↔ bs.length = ss.length ∧
      ∀ j s : Nat, ss[j]? = some s → ordinaryLegal s (bs[j]?.getD default) := by
  induction ss generalizing bs with
  | nil => cases bs <;> simp [ordinaryBoard]
  | cons s ss ih =>
    cases bs with
    | nil => simp [ordinaryBoard]
    | cons b bs =>
      rw [ordinaryBoard, ih, List.length_cons, List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨h, hl, hrest⟩
        refine ⟨hl, ?_⟩
        intro j s' hs'
        cases j with
        | zero =>
          simp at hs'
          subst s'
          exact h
        | succ j =>
          rw [List.getElem?_cons_succ]
          exact hrest j s' hs'
      · rintro ⟨hl, hall⟩
        exact ⟨hall 0 s rfl, hl, fun j t ht => hall (j+1) t ht⟩

private theorem legal_on_short {n k : Nat} (hk : k < n) (b : Block) :
    ordinaryLegal (min (2*k+1) (2*n-(2*k+1))) b ↔
      Cover 0 (width n (2*shortIndex n k+1)) [2*b.1+1] ∧
      GeomLegal n (shortIndex n k) [2*b.1+1] b.2 := by
  obtain ⟨hi, _, hr, hg, _, hw, _⟩ := shortIndex_geometry hk
  rw [ordinaryLegal, ← hw]
  apply and_congr_right
  intro hc
  rw [geometric_iff hi hc, hr, hg]

private theorem block_lookup {n e k : Nat} (hk : k < n) (he : k ≠ e) :
    ((centers n).eraseIdx e)[if k < e then k else k-1]? =
      some (min (2*k+1) (2*n-(2*k+1))) := by
  split
  · rw [List.getElem?_eraseIdx_of_lt (by omega), centers_index n k hk]
  · rw [List.getElem?_eraseIdx_of_ge (by omega), show k-1+1 = k by omega,
      centers_index n k hk]

private theorem block_index_exists {n e j : Nat} (hj : j < ((centers n).eraseIdx e).length) :
    ∃ k : Nat, k < n ∧ k ≠ e ∧ (if k < e then k else k-1) = j := by
  rw [List.length_eraseIdx, centers_length] at hj
  by_cases h : j < e
  · exact ⟨j, by split at hj <;> omega, by omega, ite_eq_left h⟩
  · exact ⟨j+1, by split at hj <;> omega, by omega, by split <;> omega⟩

theorem indexed_iff (n e : Nat) (bs : List Block) :
    ordinaryBoard ((centers n).eraseIdx e) bs ↔
      bs.length = ((centers n).eraseIdx e).length ∧
      ∀ k, k < n → k ≠ e →
        Cover 0 (width n (2*shortIndex n k+1)) [2*(atBlock e bs k).1+1] ∧
        GeomLegal n (shortIndex n k) [2*(atBlock e bs k).1+1] (atBlock e bs k).2 := by
  rw [ordinary_indexed]
  apply and_congr_right
  intro _
  constructor
  · intro hall k hk he
    exact (legal_on_short hk _).mp (hall _ _ (block_lookup hk he))
  · intro hall j s hs
    have hj := (List.getElem?_eq_some_iff.mp hs).choose
    obtain ⟨k, hk, he, heq⟩ := block_index_exists hj
    have ht := block_lookup hk he
    rw [heq, hs] at ht
    have hl := (legal_on_short hk _).mpr (hall k hk he)
    rw [Option.some.inj ht]
    unfold atBlock at hl
    rw [heq] at hl
    exact hl

theorem indexed_ext {n e : Nat} {bs cs : List Block}
    (hb : ordinaryBoard ((centers n).eraseIdx e) bs)
    (hc : ordinaryBoard ((centers n).eraseIdx e) cs)
    (he : ∀ k, k < n → k ≠ e → atBlock e bs k = atBlock e cs k) :
    bs = cs := by
  have hbl := ((indexed_iff n e bs).mp hb).1
  have hcl := ((indexed_iff n e cs).mp hc).1
  apply List.ext_getElem (hbl.trans hcl.symm)
  intro j hj hj'
  obtain ⟨k, hk, hk', heq⟩ := block_index_exists
    (show j < ((centers n).eraseIdx e).length by omega)
  have h := he k hk hk'
  unfold atBlock at h
  rw [heq, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at h
  exact h

theorem indexed_exists (n e : Nat) (f : Nat → Block) :
    ∃ bs : List Block, bs.length = ((centers n).eraseIdx e).length ∧
      ∀ k, k < n → k ≠ e → atBlock e bs k = f k := by
  refine ⟨(List.range ((centers n).eraseIdx e).length).map
    (fun j => f (if j < e then j else j+1)), by simp, ?_⟩
  intro k hk he
  have hj := (List.getElem?_eq_some_iff.mp (block_lookup hk he)).choose
  rw [atBlock, List.getElem?_map, List.getElem?_range hj, Option.map_some]
  change f (if (if k < e then k else k-1) < e then
      (if k < e then k else k-1) else (if k < e then k else k-1) + 1) = f k
  apply congrArg f
  split
  · rfl
  · split <;> omega

end A403080

namespace A403080

/-- The cut on the far side of the inactive even line next to index i.
    At the boundary this index denotes an empty cut. -/
def farCut (i : Nat) : Nat := if i%2 = 0 then 2*i-1 else 2*i+2

namespace Board

variable {n : Nat} (b : Board n)

/-- The endpoints on the lower-numbered and higher-numbered lines of a cut. -/
def lo (d : Nat) := (b.across d).map Prod.fst
def hi (d : Nat) := (b.across d).map Prod.snd

def extract (i : Nat) : Placement :=
  if i%2 = 0 then
    ((b.lo (2*i+1), b.hi (2*i)), ((b.hi (2*i+1), (b.lo (2*i+2)).headD 0), b.lo (2*i)))
  else
    ((b.hi (2*i), b.lo (2*i+1)), ((b.lo (2*i), (b.hi (2*i-1)).headD 0), b.hi (2*i+1)))

def mate (i : Nat) : Nat :=
  if i%2 = 0 then (b.hi (2*i+2)).headD 0 else (b.lo (2*i-1)).headD 0

theorem lo_order (d : Nat) : (b.lo d).Pairwise (· < ·) :=
  List.pairwise_map.mpr (b.across_order d)

theorem hi_order (d : Nat) : (b.hi d).Pairwise (· < ·) :=
  List.pairwise_map.mpr (b.target_order d)

theorem lo_zip_hi (d : Nat) : (b.lo d).zip (b.hi d) = b.across d := by
  rw [lo, hi, List.zip_map']
  exact List.map_id _

theorem hi_zip_lo (d : Nat) : (b.hi d).zip (b.lo d) = (b.across d).map Prod.swap := by
  rw [lo, hi, List.zip_map']
  rfl

theorem links_up (d : Nat) : EdgeLinks n d (d+1) (b.lo d) (b.hi d) := by
  constructor
  · simp [lo, hi]
  · rw [b.lo_zip_hi]
    exact fun z hz => Or.inl (b.adjacent d z hz)

theorem links_down (d : Nat) : EdgeLinks n (d+1) d (b.hi d) (b.lo d) := by
  constructor
  · simp [lo, hi]
  · rw [b.hi_zip_lo]
    intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact Or.inr (b.adjacent d w hw)

theorem route_marks (d : Nat) :
    Routing (b.marks d) (b.hi (d-1)) (b.lo d) :=
  Routing.of_perm (b.marks_order d) (b.hi_order _) (b.lo_order _) (b.marks_perm d)

theorem route_marks_rev (d : Nat) :
    Routing (b.marks d) (b.lo d) (b.hi (d-1)) :=
  Routing.of_perm (b.marks_order d) (b.lo_order _) (b.hi_order _)
    ((b.marks_perm d).trans List.perm_append_comm)

theorem cover_lo (d : Nat) (h : b.across (d-1) = []) :
    Cover 0 (width n d) (b.lo d) := by
  have eh : b.hi (d-1) = [] := by simp [hi, h]
  have hr := b.route_marks_rev d
  rw [eh] at hr
  rw [← hr.left_only]
  exact b.cover _

theorem cover_hi (d : Nat) (h : b.across (d+1) = []) :
    Cover 0 (width n (d+1)) (b.hi d) := by
  have el : b.lo (d+1) = [] := by simp [lo, h]
  have hr := b.route_marks (d+1)
  rw [el, Nat.add_sub_cancel] at hr
  rw [← hr.left_only]
  exact b.cover _

theorem singleton_load (i : Nat) (hi : i < 2*n)
    (hm : (b.marks (2*i+1)).length = 1) :
    if i%2 = 0 then b.across (2*i) = [] ∧ (b.across (2*i+1)).length = 1
    else (b.across (2*i)).length = 1 ∧ b.across (2*i+1) = [] := by
  have hh := b.toCutData.active_unique hi hm
  split <;> rename_i he <;>
    simpa only [toCutData, he, ite_true, ite_false, Prod.mk.injEq,
      List.length_eq_zero_iff] using hh

theorem singleton_ends (d : Nat) (hl : (b.across d).length = 1) :
    b.lo d = [(b.lo d).headD 0] ∧ b.hi d = [(b.hi d).headD 0] ∧
    stepAcross (vertex n d ((b.lo d).headD 0))
      (vertex n (d+1) ((b.hi d).headD 0)) := by
  obtain ⟨⟨v,w⟩, he⟩ := List.length_eq_one_iff.mp hl
  have ha := b.adjacent d (v,w) (by simp [he])
  simp [lo, hi, he, ha]

private theorem cover_empty_even (n d : Nat) (hd : d%2 = 0) :
    Cover 0 (width n d) [] := by
  rw [cover_iff, gaps]
  unfold width
  omega

/-- Read a complete geometric placement off a board. If the chosen line
    is ordinary, it sends no edges to the inactive side, so the remote
    cut there is irrelevant. Otherwise the remote cut must be empty. -/
theorem extract_geom_at (i : Nat) (hi : i < 2*n)
    (hop : (b.marks (oppositeAt i)).length = 1)
    (hf : (b.marks (2*i+1)).length = 1 ∨ b.across (farCut i) = []) :
    GeomLegalAt n i (b.marks (2*i+1)) (b.extract i) (b.mate i) := by
  by_cases he : i%2 = 0
  · have ha : activeAt i = 2*i+2 := by unfold activeAt; omega
    have hin : inactiveAt i = 2*i := by unfold inactiveAt; omega
    have ho : oppositeAt i = 2*i+3 := by simp [oppositeAt, he]
    have hlen : (b.marks (2*(i+1)+1)).length = 1 := by
      rw [Nat.mul_succ]
      rw [ho] at hop
      exact hop
    have hs := b.singleton_load (i+1) (by omega) hlen
    rw [ite_eq_right (by omega), Nat.mul_succ] at hs
    obtain ⟨hl, hb⟩ := hs
    obtain ⟨hlo, hhi, hadj⟩ := b.singleton_ends (2*i+2) hl
    simp only [GeomLegalAt, extract, mate, he, ite_true, ha, hin, ho]
    refine ⟨b.route_marks_rev (2*i+1), b.links_up (2*i+1), ?_,
      b.links_down (2*i), ?_, ?_, Or.inl hadj⟩
    · have hr := b.route_marks (2*i+2)
      rw [hlo, show 2*i+2-1 = 2*i+1 by omega] at hr
      obtain ⟨j, hj, heq⟩ := hr.one_extra
      exact ⟨j, hj, heq ▸ b.cover (2*i+2)⟩
    · rcases hf with hm | hfar
      · have hx := b.singleton_load i hi hm
        rw [ite_eq_left he] at hx
        have hem : b.lo (2*i) = [] := by simp [lo, hx.1]
        rw [hem]
        exact cover_empty_even _ _ (by omega)
      · rw [farCut, ite_eq_left he] at hfar
        exact b.cover_lo (2*i) hfar
    · have hc := b.cover_hi (2*i+2) hb
      rw [hhi] at hc
      exact hc
  · have ha : activeAt i = 2*i := by unfold activeAt; omega
    have hin : inactiveAt i = 2*i+2 := by unfold inactiveAt; omega
    have ho : oppositeAt i = 2*i-1 := by simp [oppositeAt, he]
    have hlen : (b.marks (2*(i-1)+1)).length = 1 := by
      rw [show 2*(i-1)+1 = oppositeAt i by omega]
      exact hop
    have hs := b.singleton_load (i-1) (by omega) hlen
    rw [ite_eq_left (by omega), show 2*(i-1)+1 = 2*i-1 by omega,
        show 2*(i-1) = 2*i-1-1 by omega] at hs
    obtain ⟨hb, hl⟩ := hs
    obtain ⟨hlo, hhi, hadj⟩ := b.singleton_ends (2*i-1) hl
    rw [show 2*i-1+1 = 2*i by omega] at hadj
    simp only [GeomLegalAt, extract, mate, he, ite_false, ha, hin, ho]
    refine ⟨b.route_marks (2*i+1), b.links_down (2*i), ?_,
      b.links_up (2*i+1), ?_, ?_, Or.inr hadj⟩
    · have hr := b.route_marks_rev (2*i)
      rw [hhi] at hr
      obtain ⟨j, hj, heq⟩ := hr.one_extra
      exact ⟨j, hj, heq ▸ b.cover (2*i)⟩
    · rcases hf with hm | hfar
      · have hx := b.singleton_load i hi hm
        rw [ite_eq_right he] at hx
        have hem : b.hi (2*i+1) = [] := by simp [Board.hi, hx.2]
        rw [hem]
        exact cover_empty_even _ _ (by omega)
      · rw [farCut, ite_eq_right he] at hfar
        exact b.cover_hi (2*i+1) hfar
    · have hc := b.cover_lo (2*i-1) hb
      rw [hlo] at hc
      exact hc

theorem extract_geom (i : Nat) (hi : i < 2*n)
    (hop : (b.marks (oppositeAt i)).length = 1)
    (hf : (b.marks (2*i+1)).length = 1 ∨ b.across (farCut i) = []) :
    GeomLegal n i (b.marks (2*i+1)) (b.extract i) :=
  (b.extract_geom_at i hi hop hf).forget

theorem opposite_single (i : Nat) (hi : i < 2*n)
    (ho : ∀ j, j < 2*n → j ≠ i → (b.marks (2*j+1)).length = 1) :
    (b.marks (oppositeAt i)).length = 1 := by
  rw [oppositeAt]
  split
  · have h := ho (i+1) (by omega) (by omega)
    rw [Nat.mul_succ] at h
    exact h
  · rw [show 2*i-1 = 2*(i-1)+1 by omega]
    exact ho (i-1) (by omega) (by omega)

theorem far_empty (i : Nat) (hi : i < 2*n)
    (ho : ∀ j, j < 2*n → j ≠ i → (b.marks (2*j+1)).length = 1) :
    b.across (farCut i) = [] := by
  rw [farCut]
  split
  · by_cases hz : i = 0
    · exact b.exterior_across _ (Or.inl (by omega))
    · have hx := b.singleton_load (i-1) (by omega) (ho _ (by omega) (by omega))
      rw [ite_eq_right (by omega), show 2*(i-1)+1 = 2*i-1 by omega] at hx
      exact hx.2
  · by_cases hb : i+1 < 2*n
    · have hx := b.singleton_load (i+1) hb (ho _ hb (by omega))
      rw [ite_eq_left (by omega), Nat.mul_succ] at hx
      exact hx.1
    · exact b.exterior_across _ (Or.inr (by omega))

theorem extract_exception (i : Nat) (hi : i < 2*n)
    (ho : ∀ j, j < 2*n → j ≠ i → (b.marks (2*j+1)).length = 1) :
    GeomLegal n i (b.marks (2*i+1)) (b.extract i) :=
  b.extract_geom i hi (b.opposite_single i hi ho) (Or.inr (b.far_empty i hi ho))

/-- The singleton across the active middle line determines the entire
    opposite half of the triple, even if a remote cut is occupied. -/
theorem opposite_data (i : Nat) (hi : i < 2*n)
    (hop : (b.marks (oppositeAt i)).length = 1) :
    let y := (b.extract i).2.1.2
    1 ≤ y ∧ y ≤ width n (activeAt i) ∧
    Cover 0 (width n (oppositeAt i)) [b.mate i] ∧
    acrossAt n (activeAt i) y (oppositeAt i) (b.mate i) ∧
    (if i%2 = 0 then
       b.across (2*i+2) = [(y, b.mate i)] ∧ b.across (2*i+3) = []
     else
       b.across (2*i-1) = [(b.mate i, y)] ∧ b.across (2*i-2) = []) := by
  by_cases he : i%2 = 0
  · have ha : activeAt i = 2*i+2 := by unfold activeAt; omega
    have ho : oppositeAt i = 2*i+3 := by simp [oppositeAt, he]
    have hlen : (b.marks (2*(i+1)+1)).length = 1 := by
      rw [Nat.mul_succ]
      rw [ho] at hop
      exact hop
    have hs := b.singleton_load (i+1) (by omega) hlen
    rw [ite_eq_right (by omega), Nat.mul_succ] at hs
    obtain ⟨hl, hb⟩ := hs
    obtain ⟨⟨y,x⟩, heq⟩ := List.length_eq_one_iff.mp hl
    have hm : (y,x) ∈ b.across (2*i+2) := by simp [heq]
    have hbnd := b.across_bounds _ hm
    have hadj := b.adjacent _ _ hm
    have hc := b.cover_hi (2*i+2) hb
    simp only [Board.hi, heq, List.map_cons, List.map_nil] at hc
    simp only [extract, mate, he, ite_true, ha, ho, lo, Board.hi, heq, List.map_cons,
      List.map_nil, List.headD_cons]
    exact ⟨hbnd.1, hbnd.2.1, hc, Or.inl hadj, True.intro, hb⟩
  · have ha : activeAt i = 2*i := by unfold activeAt; omega
    have ho : oppositeAt i = 2*i-1 := by simp [oppositeAt, he]
    have hlen : (b.marks (2*(i-1)+1)).length = 1 := by
      rw [show 2*(i-1)+1 = oppositeAt i by omega]
      exact hop
    have hs := b.singleton_load (i-1) (by omega) hlen
    rw [ite_eq_left (by omega), show 2*(i-1)+1 = 2*i-1 by omega,
        show 2*(i-1) = 2*i-2 by omega] at hs
    obtain ⟨hb, hl⟩ := hs
    obtain ⟨⟨x,y⟩, heq⟩ := List.length_eq_one_iff.mp hl
    have hm : (x,y) ∈ b.across (2*i-1) := by simp [heq]
    have hbnd := b.across_bounds _ hm
    have hadj := b.adjacent _ _ hm
    rw [show 2*i-1+1 = 2*i by omega] at hbnd hadj
    have hc := b.cover_lo (2*i-1) hb
    simp only [lo, heq, List.map_cons, List.map_nil] at hc
    simp only [extract, mate, he, ite_false, ha, ho, lo, Board.hi, heq, List.map_cons,
      List.map_nil, List.headD_cons]
    exact ⟨hbnd.2.2.1, hbnd.2.2.2, hc, Or.inr hadj, True.intro, hb⟩

theorem extract_block (c : Board n) (i k : Nat) (hk : k < n) (hi : i/2 = k)
    (hb : (b.marks (oppositeAt i)).length = 1)
    (hc : (c.marks (oppositeAt i)).length = 1) (he : b.extract i = c.extract i) :
    b.across (4*k) = c.across (4*k) ∧
    b.across (4*k+1) = c.across (4*k+1) ∧
    b.across (4*k+2) = c.across (4*k+2) ∧
    b.across (4*k+3) = c.across (4*k+3) := by
  have hii : i < 2*n := by omega
  obtain ⟨hy, hy', hxb, hab, hcb⟩ := b.opposite_data i hii hb
  obtain ⟨_, _, hxc, hac, hcc⟩ := c.opposite_data i hii hc
  rw [he] at hy hy' hab hcb
  obtain ⟨x, _, hu⟩ := opposite_unique hii hy hy'
  have hmate : b.mate i = c.mate i :=
    (hu _ hxb hab).trans (hu _ hxc hac).symm
  rw [hmate] at hcb
  have hacross (d : Nat) (hl : b.lo d = c.lo d) (hh : b.hi d = c.hi d) :
      b.across d = c.across d := by
    rw [← b.lo_zip_hi d, ← c.lo_zip_hi d, hl, hh]
  by_cases hmod : i%2 = 0
  · rw [ite_eq_left hmod] at hcb hcc
    simp only [extract, hmod, ite_true, Prod.mk.injEq] at he
    rw [show 4*k = 2*i by omega]
    exact ⟨hacross _ he.2.2 he.1.2, hacross _ he.1.1 he.2.1.1,
      hcb.1.trans hcc.1.symm, hcb.2.trans hcc.2.symm⟩
  · rw [ite_eq_right hmod] at hcb hcc
    simp only [extract, hmod, ite_false, Prod.mk.injEq] at he
    rw [show 4*k+3 = 2*i+1 by omega, show 4*k+2 = 2*i by omega,
        show 4*k+1 = 2*i-1 by omega, show 4*k = 2*i-2 by omega]
    exact ⟨hcb.2.trans hcc.2.symm, hcb.1.trans hcc.1.symm,
      hacross _ he.2.1.1 he.1.1, hacross _ he.1.2 he.2.2⟩

/-- The selected placements determine every crossing edge. All diagonal
    edges then follow from uniqueness of the residual path tilings. -/
theorem extract_inj (c : Board n) (I : Nat → Nat) (hi : ∀ k, k < n → I k / 2 = k)
    (hb : ∀ k, k < n → (b.marks (oppositeAt (I k))).length = 1)
    (hc : ∀ k, k < n → (c.marks (oppositeAt (I k))).length = 1)
    (he : ∀ k, k < n → b.extract (I k) = c.extract (I k)) : b = c := by
  apply ext_across
  funext d
  by_cases hd : d < 4*n
  · have hk : d/4 < n := by omega
    obtain ⟨h₀,h₁,h₂,h₃⟩ := b.extract_block c _ _ hk (hi _ hk) (hb _ hk)
      (hc _ hk) (he _ hk)
    rcases (show 4*(d/4) = d ∨ 4*(d/4)+1 = d ∨ 4*(d/4)+2 = d ∨ 4*(d/4)+3 = d
      by omega) with hd₀ | hd₁ | hd₂ | hd₃
    · rw [hd₀] at h₀; exact h₀
    · rw [hd₁] at h₁; exact h₁
    · rw [hd₂] at h₂; exact h₂
    · rw [hd₃] at h₃; exact h₃
  · rw [b.exterior_across d (Or.inr (by omega)), c.exterior_across d (Or.inr (by omega))]

end Board
end A403080

namespace A403080

/-- Validity of the four cuts of one triple, including the local endpoints
on its two separating lines. -/
structure GoodBlock (n k : Nat) (f : Nat → List (Nat × Nat)) : Prop where
  order : ∀ d, 4*k ≤ d → d < 4*k+4 → (f d).Pairwise (fun a b => a.1 < b.1)
  adj : ∀ d, 4*k ≤ d → d < 4*k+4 → ∀ p ∈ f d,
    stepAcross (vertex n d p.1) (vertex n (d+1) p.2)
  internal : ∀ d, 4*k < d → d < 4*k+4 →
    Cover 0 (width n d) (cutMarks f d).mergeSort
  left : Cover 0 (width n (4*k)) ((f (4*k)).map Prod.fst)
  right : Cover 0 (width n (4*k+4)) ((f (4*k+3)).map Prod.snd)

theorem stitch_blocks (n i : Nat) (f : Nat → List (Nat × Nat))
    (good : ∀ k, k < n → GoodBlock n k f)
    (external : ∀ d, 4*n ≤ d → f d = [])
    (hreg : ∀ k, k < n → k ≠ i → f (4*k) = [] ∧ f (4*k+3) = []) :
    ∃ b : Board n, b.across = f := by
  apply board_of_cuts
  · intro d
    by_cases h : d < 4*n
    · exact (good (d/4) (by omega)).order d (by omega) (by omega)
    · rw [external d (by omega)]
      simp
  · intro d p hp
    by_cases h : d < 4*n
    · exact (good (d/4) (by omega)).adj d (by omega) (by omega) p hp
    · rw [external d (by omega)] at hp
      contradiction
  · intro d
    by_cases hext : 4*n < d
    · have hw : width n d = 0 := by unfold width; omega
      simp [cutMarks, external d (by omega), external (d-1) (by omega), hw, Cover.done]
    by_cases hmid : 4*(d/4) < d
    · exact (good (d/4) (by omega)).internal d hmid (by omega)
    obtain ⟨k, hk, rfl⟩ : ∃ k, k ≤ n ∧ d = 4*k := ⟨d/4, by omega, by omega⟩
    cases k with
    | zero =>
      have hf : f 0 = [] := by
        by_cases hn : 0 < n
        · have h := (good 0 hn).left
          have h0 : width n 0 = 0 := by simp [width]
          rw [h0] at h
          have hl := h.tiling
          obtain ⟨_, _, ds, _, _, he⟩ := hl
          simp at he
          exact he.1
        · exact external 0 (by omega)
      simp [cutMarks, hf, width, Cover.done]
    | succ k =>
      have hr := (good k (by omega)).right
      rw [show 4*(k+1) = 4*k+4 by omega, cutMarks,
        show 4*k+4-1 = 4*k+3 by omega]
      by_cases hw : f (4*k+4) = []
      · rw [hw, List.map_nil, List.append_nil, mergeSort_eq_of_cover hr (List.Perm.refl _)]
        exact hr
      · have hk' : k+1 < n := Nat.lt_of_not_ge (fun h => hw (external _ (by omega)))
        have hi : k ≠ i := by
          intro he
          apply hw
          rw [← show 4*(k+1) = 4*k+4 by omega]
          exact (hreg (k+1) hk' (by omega)).1
        have hl := (good (k+1) hk').left
        rw [show 4*(k+1) = 4*k+4 by omega] at hl
        rw [(hreg k (by omega) hi).2, List.map_nil, List.nil_append,
          mergeSort_eq_of_cover hl (List.Perm.refl _)]
        exact hl

namespace Stitch

private abbrev Cut := List (Nat × Nat)

private def cutOK (n d : Nat) (es : Cut) : Prop :=
  es.Pairwise (fun a b => a.1 < b.1) ∧ ∀ p ∈ es,
    stepAcross (vertex n d p.1) (vertex n (d+1) p.2)

private theorem valid_increasing {n d : Nat} {us vs : List Nat}
    (hs : us.Pairwise (· < ·)) (hl : EdgeLinks n d (d+1) us vs) :
    cutOK n d (us.zip vs) := by
  constructor
  · apply (List.pairwise_map (f := Prod.fst) (R := (· < ·))).mp
    rw [List.map_fst_zip (Nat.le_of_eq hl.1)]
    exact hs
  · intro p hp
    rcases hl.2 p hp with hf | hb
    · exact hf
    · have := (across_iff.mp hb).1
      omega

private theorem zip_swap (us vs : List Nat) :
    vs.zip us = (us.zip vs).map Prod.swap := by
  induction us generalizing vs with
  | nil => simp
  | cons x xs ih =>
    cases vs with
    | nil => simp
    | cons y ys => simp [ih]

private theorem valid_decreasing {n d : Nat} {us vs : List Nat}
    (hs : vs.Pairwise (· < ·)) (hl : EdgeLinks n (d+1) d us vs) :
    cutOK n d (vs.zip us) := by
  constructor
  · apply (List.pairwise_map (f := Prod.fst) (R := (· < ·))).mp
    rw [List.map_fst_zip (Nat.le_of_eq hl.1.symm)]
    exact hs
  · rw [zip_swap us vs]
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rcases hl.2 q hq with hf | hb
    · have := (across_iff.mp hf).1
      omega
    · exact hb

private theorem valid_single {n d v w : Nat} (h : acrossAt n d v (d+1) w) :
    cutOK n d [(v,w)] := by
  refine ⟨by simp, ?_⟩
  intro p hp
  rw [List.mem_singleton] at hp
  subst p
  rcases h with hf | hb
  · exact hf
  · have := (across_iff.mp hb).1
    omega

private theorem valid_empty (n d : Nat) : cutOK n d [] :=
  ⟨by simp, by simp⟩

private theorem empty_cover (n k : Nat) : Cover 0 (width n (4*k)) [] := by
  rw [cover_iff, gaps, width]
  omega

private theorem sorted_cover {w : Nat} {xs es : List Nat}
    (hc : Cover 0 w xs) (hp : xs.Perm es) : Cover 0 w es.mergeSort := by
  rw [mergeSort_eq_of_cover hc hp]
  exact hc

private theorem four_cuts {n k : Nat} {f : Nat → Cut}
    (h₀ : cutOK n (4*k) (f (4*k)))
    (h₁ : cutOK n (4*k+1) (f (4*k+1)))
    (h₂ : cutOK n (4*k+2) (f (4*k+2)))
    (h₃ : cutOK n (4*k+3) (f (4*k+3)))
    (c₀ : Cover 0 (width n (4*k)) ((f (4*k)).map Prod.fst))
    (c₁ : Cover 0 (width n (4*k+1)) (cutMarks f (4*k+1)).mergeSort)
    (c₂ : Cover 0 (width n (4*k+2)) (cutMarks f (4*k+2)).mergeSort)
    (c₃ : Cover 0 (width n (4*k+3)) (cutMarks f (4*k+3)).mergeSort)
    (c₄ : Cover 0 (width n (4*k+4)) ((f (4*k+3)).map Prod.snd)) :
    GoodBlock n k f := by
  have ha (d : Nat) (hl : 4*k ≤ d) (hh : d < 4*k+4) : cutOK n d (f d) := by
    have : d = 4*k ∨ d = 4*k+1 ∨ d = 4*k+2 ∨ d = 4*k+3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  refine ⟨fun d hl hh => (ha d hl hh).1, fun d hl hh => (ha d hl hh).2, ?_, c₀, c₄⟩
  intro d hl hh
  have : d = 4*k+1 ∨ d = 4*k+2 ∨ d = 4*k+3 := by omega
  rcases this with rfl | rfl | rfl
  · exact c₁
  · exact c₂
  · exact c₃

/-- The four cuts of an ordinary or exceptional block, recorded from the
lower-numbered to the higher-numbered line. -/
private def bundle (i : Nat) (p : Placement) (x : Nat) (j : Nat) : Cut :=
  if i%2 = 0 then
    match j with
    | 0 => p.2.2.zip p.1.2
    | 1 => p.1.1.zip p.2.1.1
    | 2 => [(p.2.1.2, x)]
    | _ => []
  else
    match j with
    | 0 => []
    | 1 => [(x, p.2.1.2)]
    | 2 => p.2.1.1.zip p.1.1
    | _ => p.1.2.zip p.2.2

private def agrees (k i : Nat) (p : Placement) (x : Nat) (f : Nat → Cut) :=
  ∀ j, j < 4 → f (4*k+j) = bundle i p x j

private theorem ordinary_empty {n i x : Nat} {xs : List Nat} {p : Placement}
    (hg : GeomLegalAt n i xs p x) (hl : xs.length = 1) :
    p.1.2 = [] ∧ p.2.2 = [] := by
  obtain ⟨hr, _, _, hf, hc, _⟩ := hg
  have hlen := hr.perm.length_eq
  rw [List.length_append] at hlen
  have hp := cover_parity hc
  simp only [width, inactiveAt] at hp
  have he := hf.1
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff]
  omega

private theorem valid_block {n k i x : Nat} {xs : List Nat} {p : Placement}
    {f : Nat → Cut}
    (hi : i/2 = k) (hc : Cover 0 (width n (2*i+1)) xs)
    (hg : GeomLegalAt n i xs p x) (hf : agrees k i p x f) :
    GoodBlock n k f := by
  have h₀ : f (4*k) = bundle i p x 0 := hf 0 (by decide)
  have h₁ := hf 1 (by decide)
  have h₂ := hf 2 (by decide)
  have h₃ := hf 3 (by decide)
  obtain ⟨hr, he, ⟨j,hj,hm⟩, hv, hvcover, hx, hy⟩ := hg
  obtain ⟨hul, hvl, _⟩ := allSplits_sound (allSplits_iff.mpr hr)
  have huord := hc.tiling.2.1.sublist hul
  have hvord := hc.tiling.2.1.sublist hvl
  have hroute := Routing.insert_extra p.2.1.1 p.2.1.2 j hj
  have hact := hm.tiling.2.1.sublist (allSplits_sound (allSplits_iff.mpr hroute)).1
  have hmid : activeAt i = 4*k+2 := by unfold activeAt; omega
  rw [hmid] at hm he hy
  by_cases hpar : i%2 = 0
  · simp only [bundle, hpar, ite_true] at h₀ h₁ h₂ h₃
    have ha : 2*i+1 = 4*k+1 := by omega
    have hb : inactiveAt i = 4*k := by unfold inactiveAt; omega
    have ho : oppositeAt i = 4*k+3 := by simp [oppositeAt, hpar]; omega
    rw [ha] at hc he hv
    rw [hb] at hv hvcover
    rw [ho] at hx hy
    apply four_cuts
    · rw [h₀]
      exact valid_decreasing hvcover.tiling.2.1 hv
    · rw [h₁]
      exact valid_increasing huord he
    · rw [h₂]
      exact valid_single hy
    · rw [h₃]
      exact valid_empty _ _
    · rw [h₀, List.map_fst_zip (Nat.le_of_eq hv.1.symm)]
      exact hvcover
    · rw [cutMarks, Nat.add_sub_cancel, h₀, h₁, List.map_snd_zip (Nat.le_of_eq hv.1),
        List.map_fst_zip (Nat.le_of_eq he.1)]
      exact sorted_cover hc (hr.perm.trans List.perm_append_comm)
    · rw [cutMarks, show 4*k+2-1 = 4*k+1 by omega, h₁, h₂,
        List.map_snd_zip (Nat.le_of_eq he.1.symm)]
      exact sorted_cover hm hroute.perm
    · rw [cutMarks, show 4*k+3-1 = 4*k+2 by omega, h₂, h₃]
      exact sorted_cover hx (List.Perm.refl _)
    · rw [h₃, show 4*k+4 = 4*(k+1) by omega]
      exact empty_cover n (k+1)
  · simp only [bundle, hpar, ite_false] at h₀ h₁ h₂ h₃
    have ha : 2*i+1 = 4*k+3 := by omega
    have hb : inactiveAt i = 4*k+4 := by unfold inactiveAt; omega
    have ho : oppositeAt i = 4*k+1 := by simp [oppositeAt, hpar]; omega
    rw [ha] at hc he hv
    rw [hb] at hv hvcover
    rw [ho] at hx hy
    apply four_cuts
    · rw [h₀]
      exact valid_empty _ _
    · rw [h₁]
      exact valid_single (Or.symm hy)
    · rw [h₂]
      exact valid_decreasing hact he
    · rw [h₃]
      exact valid_increasing hvord hv
    · rw [h₀]
      exact empty_cover n k
    · rw [cutMarks, Nat.add_sub_cancel, h₀, h₁]
      exact sorted_cover hx (List.Perm.refl _)
    · rw [cutMarks, show 4*k+2-1 = 4*k+1 by omega, h₁, h₂,
        List.map_fst_zip (Nat.le_of_eq he.1.symm)]
      exact sorted_cover hm (hroute.perm.trans List.perm_append_comm)
    · rw [cutMarks, show 4*k+3-1 = 4*k+2 by omega, h₂, h₃,
        List.map_snd_zip (Nat.le_of_eq he.1), List.map_fst_zip (Nat.le_of_eq hv.1)]
      exact sorted_cover hc hr.perm
    · rw [h₃, List.map_snd_zip (Nat.le_of_eq hv.1.symm)]
      exact hvcover

private theorem recover {n k i x : Nat} {xs : List Nat} {p : Placement}
    {b : Board n} (hi : i/2 = k) (hc : Cover 0 (width n (2*i+1)) xs)
    (hg : GeomLegalAt n i xs p x) (hf : agrees k i p x b.across) :
    b.marks (2*i+1) = xs ∧ b.extract i = p ∧
    (b.marks (oppositeAt i)).length = 1 := by
  have h₀ : b.across (4*k) = bundle i p x 0 := hf 0 (by decide)
  have h₁ := hf 1 (by decide)
  have h₂ := hf 2 (by decide)
  have h₃ := hf 3 (by decide)
  obtain ⟨hr, he, _, hv, _, _⟩ := hg
  by_cases hpar : i%2 = 0
  · simp only [bundle, hpar, ite_true] at h₀ h₁ h₂ h₃
    have ha : 2*i+1 = 4*k+1 := by omega
    have ho : oppositeAt i = 4*k+3 := by simp [oppositeAt, hpar]; omega
    refine ⟨b.marks_eq_of_perm _ hc.tiling.2.1 ?_, ?_, ?_⟩
    · rw [ha, cutMarks, Nat.add_sub_cancel, h₀, h₁,
        List.map_snd_zip (Nat.le_of_eq hv.1), List.map_fst_zip (Nat.le_of_eq he.1)]
      exact hr.perm.trans List.perm_append_comm
    · rw [Board.extract, ite_eq_left hpar]
      simp only [Board.lo, Board.hi, show 2*i = 4*k by omega, h₀, h₁, h₂,
        List.map_fst_zip (Nat.le_of_eq he.1), List.map_snd_zip (Nat.le_of_eq he.1.symm),
        List.map_fst_zip (Nat.le_of_eq hv.1.symm), List.map_snd_zip (Nat.le_of_eq hv.1)]
      rfl
    · rw [ho, b.marks_length, show 4*k+3-1 = 4*k+2 by omega, h₂, h₃]
      rfl
  · simp only [bundle, hpar, ite_false] at h₀ h₁ h₂ h₃
    have ha : 2*i+1 = 4*k+3 := by omega
    have ho : oppositeAt i = 4*k+1 := by simp [oppositeAt, hpar]; omega
    refine ⟨b.marks_eq_of_perm _ hc.tiling.2.1 ?_, ?_, ?_⟩
    · rw [ha, cutMarks, show 4*k+3-1 = 4*k+2 by omega, h₂, h₃,
        List.map_snd_zip (Nat.le_of_eq he.1), List.map_fst_zip (Nat.le_of_eq hv.1)]
      exact hr.perm
    · rw [Board.extract, ite_eq_right hpar]
      simp only [Board.lo, Board.hi, show 2*i = 4*k+2 by omega, show 4*k+2-1 = 4*k+1 by omega, h₁, h₂, h₃,
        List.map_fst_zip (Nat.le_of_eq he.1.symm), List.map_snd_zip (Nat.le_of_eq he.1),
        List.map_fst_zip (Nat.le_of_eq hv.1), List.map_snd_zip (Nat.le_of_eq hv.1.symm)]
      rfl
    · rw [ho, b.marks_length, Nat.add_sub_cancel, h₀, h₁]
      rfl

private theorem regular_ends {n k i x : Nat} {xs : List Nat} {p : Placement}
    {f : Nat → Cut} (hg : GeomLegalAt n i xs p x) (hl : xs.length = 1)
    (hf : agrees k i p x f) :
    f (4*k) = [] ∧ f (4*k+3) = [] := by
  obtain ⟨ha, hb⟩ := ordinary_empty hg hl
  have h₀ : f (4*k) = bundle i p x 0 := hf 0 (by decide)
  have h₃ := hf 3 (by decide)
  rw [h₀, h₃]
  simp [bundle, ha, hb]

private def cutList (n : Nat) (I : Nat → Nat) (P : Nat → Placement)
    (Y : Nat → Nat) (d : Nat) : Cut :=
  if d/4 < n then bundle (I (d/4)) (P (d/4)) (Y (d/4)) (d%4) else []

private theorem cutList_agrees (n : Nat) (I : Nat → Nat) (P : Nat → Placement)
    (Y : Nat → Nat) (k : Nat) (hk : k < n) :
    agrees k (I k) (P k) (Y k) (cutList n I P Y) := by
  intro j hj
  rw [cutList, show (4*k+j)/4 = k by omega, show (4*k+j)%4 = j by omega,
    ite_eq_left hk]

end Stitch

open Stitch

/-- Realize all the local choices on the same board. Only the distinguished
block may use an outside cut, so two blocks never compete for marks on
their shared separating line. The extraction identities recover the
prescribed positions and the chosen placement on every block. -/
theorem realize {n : Nat} (I : Nat → Nat) (X : Nat → List Nat) (P : Nat → Placement)
    (hi : ∀ k, k < n → I k / 2 = k)
    (hc : ∀ k, k < n → Cover 0 (width n (2*I k+1)) (X k))
    (hg : ∀ k, k < n → GeomLegal n (I k) (X k) (P k))
    (e : Nat) (ho : ∀ k, k < n → k ≠ e → (X k).length = 1) :
    ∃ b : Board n, ∀ k, k < n →
      b.marks (2*I k+1) = X k ∧ b.extract (I k) = P k ∧
      (b.marks (oppositeAt (I k))).length = 1 := by
  have opp (k : Nat) : ∃ x, k < n → GeomLegalAt n (I k) (X k) (P k) x := by
    by_cases hk : k < n
    · have hie := hi k hk
      obtain ⟨x, hx, _⟩ := (hg k hk).with_opposite (by omega)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => False.elim (hk h)⟩
  let Y := fun k => Classical.choose (opp k)
  have hx (k : Nat) (hk : k < n) : GeomLegalAt n (I k) (X k) (P k) (Y k) :=
    Classical.choose_spec (opp k) hk
  let f := cutList n I P Y
  have ha (k : Nat) (hk : k < n) : agrees k (I k) (P k) (Y k) f :=
    cutList_agrees n I P Y k hk
  have hgood (k : Nat) (hk : k < n) : GoodBlock n k f :=
    valid_block (hi k hk) (hc k hk) (hx k hk) (ha k hk)
  have hext (d : Nat) (hd : 4*n ≤ d) : f d = [] := by
    unfold f cutList
    rw [ite_eq_right (by omega)]
  have hreg (k : Nat) (hk : k < n) (hne : k ≠ e) :
      f (4*k) = [] ∧ f (4*k+3) = [] :=
    regular_ends (hx k hk) (ho k hk hne) (ha k hk)
  obtain ⟨b, hb⟩ := stitch_blocks n e f hgood hext hreg
  refine ⟨b, ?_⟩
  intro k hk
  exact recover (hi k hk) (hc k hk) (hx k hk) (by rw [hb]; exact ha k hk)

end A403080

/-! ## Bijections and finite cardinalities -/

namespace A403080

/-- A bijection between predicates. Keeping the graph as a relation avoids
choosing any default board for invalid data. -/
structure Corresponds {α β : Type} (P : α → Prop) (Q : β → Prop) (R : α → β → Prop) : Prop where
  realize : ∀ a, P a → ∃ b, Q b ∧ R a b
  read : ∀ b, Q b → ∃ a, P a ∧ R a b
  board_eq : ∀ a b c, P a → Q b → Q c → R a b → R a c → b = c
  data_eq : ∀ a d b, P a → P d → Q b → R a b → R d b → a = d

theorem Counts.transport {α β : Type} {P : α → Prop} {Q : β → Prop} {R : α → β → Prop}
    {k : Nat} (h : Counts P k) (e : Corresponds P Q R) : Counts Q k := by
  obtain ⟨xs, hn, hm, hl⟩ := h
  have hchoose (a : {x // x ∈ xs}) := e.realize a.1 ((hm _).mp a.2)
  let f (a : {x // x ∈ xs}) := Classical.choose (hchoose a)
  have hf (a : {x // x ∈ xs}) : Q (f a) ∧ R a.1 (f a) := Classical.choose_spec (hchoose a)
  refine ⟨xs.attach.map f, ?_, ?_, by rw [List.length_map, List.length_attach, hl]⟩
  · have hp : (xs.attach.map Subtype.val).Nodup := by simpa using hn
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp hp).imp
    intro a d hne he
    have hd := (hf d).2
    rw [← he] at hd
    exact hne (e.data_eq _ _ _ ((hm _).mp a.2) ((hm _).mp d.2) (hf a).1 (hf a).2 hd)
  · intro b
    constructor
    · intro hb
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
      exact (hf a).1
    · intro hb
      obtain ⟨x, hx, hr⟩ := e.read b hb
      let a : {x // x ∈ xs} := ⟨x, (hm x).mpr hx⟩
      exact List.mem_map.mpr ⟨a, List.mem_attach xs a,
        e.board_eq x (f a) b hx (hf a).1 hb (hf a).2 hr⟩

namespace Board

variable {n : Nat} (b : Board n)

def PrescribedMarks (i : Nat) (xs : List Nat) : Prop :=
  b.marks (2*i+1) = xs ∧
    ∀ j, j < 2*n → j ≠ i → (b.marks (2*j+1)).length = 1

private theorem unit_sum (f : Nat → Nat) (m : Nat) (hf : ∀ j, j < m → f j = 1) :
    ((List.range m).map f).sum = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih (fun j hj => hf j (by omega)), hf m (by omega)]

theorem maximum_of_marks (hm : ∀ j, j < 2*n → (b.marks (2*j+1)).length = 1) :
    b.diagonalCount = 2*n*(n-1) :=
  b.maximum_iff.mpr (unit_sum _ _ hm)

private theorem one_exception_sum (f : Nat → Nat) (i m : Nat)
    (hi : i < m) (hf : ∀ j, j < m → j ≠ i → f j = 1) :
    ((List.range m).map f).sum + 1 = m + f i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases he : i = m
    · rw [unit_sum f m (fun j hj => hf j (by omega) (by omega)), he]
      omega
    · have hp := ih (by omega) (fun j hj => hf j (by omega))
      have hq := hf m (by omega) (by omega)
      omega

theorem grid_of_marks {i : Nat} {xs : List Nat} (hi : i < 2*n)
    (hm : b.PrescribedMarks i xs) : b.gridCount + 1 = 2*n + xs.length := by
  have h := one_exception_sum (fun j => (b.marks (2*j+1)).length) i (2*n) hi hm.2
  rw [hm.1] at h
  rw [← b.loads_eq_gridCount]
  exact h

theorem penultimate_of_marks {i : Nat} {xs : List Nat} (hi : i < 2*n)
    (hm : b.PrescribedMarks i xs) (hl : xs.length = 3) :
    b.diagonalCount + 2 = 2*n*(n-1) := by
  rw [b.penultimate_iff, b.loads_eq_gridCount]
  have he := b.grid_of_marks hi hm
  omega

end Board
end A403080

namespace A403080

/- Each block k contains the odd lines with indices 2k and 2k+1.
The distinguished line i selects its own block. Taking i = 2*n places
this index outside the board, so every block is ordinary. -/
def pivot (n i k : Nat) := if k = i/2 then i else shortIndex n k

theorem pivot_index (n i k : Nat) (hk : k < n) : pivot n i k / 2 = k := by
  unfold pivot
  split
  · omega
  · exact (shortIndex_geometry hk).2.1

namespace Board

variable {n : Nat} (b : Board n)

def Outside (i : Nat) : Prop :=
  ∀ j, j < 2*n → j/2 ≠ i/2 → (b.marks (2*j+1)).length = 1

/-- The ordinary data record the short-side mark and all choices in
the remaining blocks, in increasing order of their line numbers. -/
def Reads (i : Nat) (bs : List Block) : Prop :=
  ∀ k, k < n → k ≠ i/2 →
    b.marks (2*shortIndex n k+1) = [2*(atBlock (i/2) bs k).1+1] ∧
    b.extract (shortIndex n k) = (atBlock (i/2) bs k).2

theorem Reads.unique {i : Nat} {bs cs : List Block}
    (hb : ordinaryBoard (others n i) bs) (hc : ordinaryBoard (others n i) cs)
    (hr : b.Reads i bs) (hs : b.Reads i cs) : bs = cs := by
  apply indexed_ext hb hc
  intro k hk hne
  have he := (hr k hk hne).1.symm.trans (hs k hk hne).1
  apply Prod.ext
  · simp only [List.cons.injEq, and_true] at he
    omega
  · exact (hr k hk hne).2.symm.trans (hs k hk hne).2

private theorem opposite_outside {i j : Nat} (ho : b.Outside i)
    (hj : j < 2*n) (hne : j/2 ≠ i/2) : (b.marks (oppositeAt j)).length = 1 := by
  unfold oppositeAt
  split
  · rw [show 2*j+3 = 2*(j+1)+1 by omega]
    exact ho _ (by omega) (by omega)
  · rw [show 2*j-1 = 2*(j-1)+1 by omega]
    exact ho _ (by omega) (by omega)

theorem read_ordinary {i : Nat} (ho : b.Outside i) :
    ∃ bs : List Block, ordinaryBoard (others n i) bs ∧ b.Reads i bs := by
  let f (k : Nat) : Block :=
    ((b.marks (2*shortIndex n k+1)).headD 0 / 2, b.extract (shortIndex n k))
  obtain ⟨bs, hlen, hf⟩ := indexed_exists n (i/2) f
  have hr : b.Reads i bs := by
    intro k hk hne
    rw [hf k hk hne]
    obtain ⟨hj, he, _⟩ := shortIndex_geometry hk
    have hl := ho _ hj (by omega)
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
    have hcov := b.cover (2*shortIndex n k+1)
    rw [hx, cover_iff] at hcov
    simp only [gaps] at hcov
    simp only [f, hx, List.headD_cons, List.cons.injEq, and_true]
    omega
  refine ⟨bs, (indexed_iff _ _ _).mpr ⟨hlen, ?_⟩, hr⟩
  intro k hk hne
  obtain ⟨hj, he, _⟩ := shortIndex_geometry hk
  obtain ⟨hm, hx⟩ := hr k hk hne
  rw [← hm, ← hx]
  exact ⟨b.cover _, b.extract_geom _ hj (b.opposite_outside ho hj (by omega))
    (Or.inl (ho _ hj (by omega)))⟩

theorem determined (c : Board n) {i : Nat} {bs : List Block}
    (hb : ∀ j, j < 2*n → j ≠ i → (b.marks (2*j+1)).length = 1)
    (hc : ∀ j, j < 2*n → j ≠ i → (c.marks (2*j+1)).length = 1)
    (hr : b.Reads i bs) (hs : c.Reads i bs)
    (he : i < 2*n → b.extract i = c.extract i) : b = c := by
  have hp (a : Board n)
      (ha : ∀ j, j < 2*n → j ≠ i → (a.marks (2*j+1)).length = 1) :
      ∀ k, k < n → (a.marks (oppositeAt (pivot n i k))).length = 1 := by
    intro k hk
    have hg := (shortIndex_geometry hk).2.1
    unfold pivot
    split
    · exact a.opposite_single i (by omega) ha
    · exact a.opposite_outside (i := i) (fun j hj hj' => ha j hj (by omega))
        (by omega) (by omega)
  apply b.extract_inj c (pivot n i) (pivot_index n i) (hp b hb) (hp c hc)
  intro k hk
  unfold pivot
  split
  · exact he (by omega)
  · rename_i hne
    exact (hr k hk hne).2.trans (hs k hk hne).2.symm

end Board
end A403080

namespace A403080

/-- Build the board block by block, with i = 2*n allowed as a sentinel
when no line is distinguished. -/
private theorem assemble {n i : Nat} {bs : List Block} (xs : List Nat) (p : Placement)
    (hb : ordinaryBoard (others n i) bs)
    (hp : i < 2*n → Cover 0 (width n (2*i+1)) xs ∧ GeomLegal n i xs p) :
    ∃ b : Board n, b.Reads i bs ∧
      (∀ j, j < 2*n → j ≠ i → (b.marks (2*j+1)).length = 1) ∧
      (i < 2*n → b.marks (2*i+1) = xs ∧ b.extract i = p) := by
  let X (k : Nat) := if k = i/2 then xs else [2*(atBlock (i/2) bs k).1+1]
  let P (k : Nat) := if k = i/2 then p else (atBlock (i/2) bs k).2
  have hg (k : Nat) (hk : k < n) :
      Cover 0 (width n (2*pivot n i k+1)) (X k) ∧ GeomLegal n (pivot n i k) (X k) (P k) := by
    by_cases he : k = i/2
    · simpa only [pivot, X, P, he, ite_true] using hp (by omega)
    · simpa only [pivot, X, P, he, ite_false] using ((indexed_iff _ _ _).mp hb).2 k hk he
  have hone (k : Nat) (_ : k < n) (he : k ≠ i/2) : (X k).length = 1 := by
    simp [X, he]
  obtain ⟨b, hf⟩ := realize (pivot n i) X P (pivot_index n i)
    (fun k hk => (hg k hk).1) (fun k hk => (hg k hk).2) (i/2) hone
  refine ⟨b, ?_, ?_, ?_⟩
  · intro k hk he
    have ha := hf k hk
    simpa only [pivot, X, P, he, ite_false] using And.intro ha.1 ha.2.1
  · intro j hj hne
    have hk : j/2 < n := by omega
    have hind := pivot_index n i (j/2) hk
    have ha := hf (j/2) hk
    by_cases he : j = pivot n i (j/2)
    · have hd : j/2 ≠ i/2 := by
        intro hh
        rw [pivot, ite_eq_left hh] at he
        contradiction
      rw [← he] at ha
      rw [ha.1]
      exact hone _ hk hd
    · have hd : 2*j+1 = oppositeAt (pivot n i (j/2)) := by
        unfold oppositeAt
        split <;> omega
      rw [hd]
      exact ha.2.2
  · intro hi
    have ha := hf (i/2) (by omega)
    simpa only [pivot, X, P, ite_true] using And.intro ha.1 ha.2.1

private theorem all_centers (n : Nat) : others n (2*n) = centers n := by
  rw [others, List.eraseIdx_of_length_le (by rw [centers_length]; omega)]

theorem maximum_corresponds (n : Nat) :
    Corresponds (ordinaryBoard (centers n))
      (fun b : Board n => b.diagonalCount = 2*n*(n-1))
      (fun bs b => b.Reads (2*n) bs) := by
  constructor
  · intro bs hb
    rw [← all_centers n] at hb
    obtain ⟨b, hr, ho, _⟩ := assemble [] default hb (fun h => False.elim (Nat.lt_irrefl _ h))
    exact ⟨b, b.maximum_of_marks (fun j hj => ho j hj (by omega)), hr⟩
  · intro b hb
    obtain ⟨bs, hbs, hr⟩ := b.read_ordinary (i := 2*n) (fun j hj _ => b.maximum_marks hb j hj)
    rw [all_centers] at hbs
    exact ⟨bs, hbs, hr⟩
  · intro bs b c _ hb hc hr hs
    exact b.determined c (fun j hj _ => b.maximum_marks hb j hj)
      (fun j hj _ => c.maximum_marks hc j hj) hr hs (fun h => False.elim (Nat.lt_irrefl _ h))
  · intro bs cs b hb hc _ hr hs
    rw [← all_centers n] at hb hc
    exact Board.Reads.unique b hb hc hr hs

def markRelation {n : Nat} (i : Nat) (_ : List Nat) (z : MarkedBoard) (b : Board n) :=
  b.extract i = z.1 ∧ b.Reads i z.2

theorem prescribed_corresponds {n : Nat} (i : Nat) (xs : List Nat)
    (hi : i < 2*n) (hc : Cover 0 (width n (2*i+1)) xs) :
    Corresponds (prescribed n i xs)
      (fun b : Board n => b.PrescribedMarks i xs) (markRelation i xs) := by
  constructor
  · intro z hz
    obtain ⟨b, hr, ho, he⟩ := assemble xs z.1 hz.2.2.2
      (fun _ => ⟨hc, (geometric_iff hi hc).mpr hz.2.2.1⟩)
    exact ⟨b, ⟨(he hi).1, ho⟩, (he hi).2, hr⟩
  · intro b hb
    obtain ⟨bs, hbs, hr⟩ := b.read_ordinary (i := i) (fun j hj he => hb.2 j hj (by omega))
    have hg := b.extract_exception i hi hb.2
    rw [hb.1] at hg
    exact ⟨(b.extract i, bs), ⟨hi, hc, (geometric_iff hi hc).mp hg, hbs⟩, rfl, hr⟩
  · intro z b c _ hb hd hr hs
    exact b.determined c hb.2 hd.2 hr.2 hs.2 (fun _ => hr.1.trans hs.1.symm)
  · intro z w b hz hw _ hr hs
    exact Prod.ext (hr.1.symm.trans hs.1)
      (Board.Reads.unique b hz.2.2.2 hw.2.2.2 hr.2 hs.2)

end A403080

namespace A403080

/-- Transport the disjoint union over all exceptional lines and triples
    of positions. A board at this level recovers its unique exceptional
    line from its marks, so different labels cannot give the same board. -/
theorem penultimate_corresponds (n : Nat)
    (R : Nat → List Nat → MarkedBoard → Board n → Prop)
    (hr : ∀ i xs, i < 2*n → Cover 0 (width n (2*i+1)) xs →
      Corresponds (prescribed n i xs)
        (fun b : Board n => b.PrescribedMarks i xs) (R i xs)) :
    Corresponds (twoBelow n) (fun b : Board n => b.diagonalCount + 2 = 2*n*(n-1))
      (fun z b => b.PrescribedMarks z.1 z.2.1 ∧ R z.1 z.2.1 z.2.2 b) := by
  constructor
  · rintro ⟨i, xs, a⟩ ⟨hl, hp⟩
    obtain ⟨b, hm, he⟩ := (hr i xs hp.1 hp.2.1).realize a hp
    exact ⟨b, b.penultimate_of_marks hp.1 hm hl, hm, he⟩
  · intro b hb
    obtain ⟨i, hi, hl, ho⟩ := b.penultimate_marks hb
    have hm : b.PrescribedMarks i (b.marks (2*i+1)) := ⟨rfl, ho⟩
    obtain ⟨a, hp, he⟩ := (hr i _ hi (b.cover _)).read b hm
    exact ⟨(i, b.marks (2*i+1), a), ⟨hl, hp⟩, hm, he⟩
  · rintro ⟨i, xs, a⟩ b c ⟨_, hp⟩ _ _ ⟨hm, he⟩ ⟨hm', he'⟩
    exact (hr i xs hp.1 hp.2.1).board_eq a b c hp hm hm' he he'
  · rintro ⟨i, xs, a⟩ ⟨j, ys, d⟩ b ⟨hl, hp⟩ ⟨_, hp'⟩ _ ⟨hm, he⟩ ⟨hm', he'⟩
    simp only at hl hp hp' hm he hm' he'
    have hi : i = j := by
      by_cases hne : i = j
      · exact hne
      have hone := hm'.2 i hp.1 hne
      rw [hm.1, hl] at hone
      contradiction
    subst j
    have hx : xs = ys := hm.1.symm.trans hm'.1
    subst ys
    have ha := (hr i xs hp.1 hp.2.1).data_eq a d b hp hp' hm he he'
    subst d
    rfl

private theorem factorial_positive (k : Nat) : 0 < factorial k := by
  induction k with
  | zero => exact Nat.zero_lt_succ _
  | succ k ih => exact Nat.mul_pos ih (Nat.zero_lt_succ _)

/-- The extremal count is positive for every size, including zero. -/
theorem attain_bound (n : Nat)
    (h : Counts (fun b : Board n => b.diagonalCount = 2*n*(n-1))
      (factorial (n-n%2) * factorial (n+n%2))) :
    ∃ b : Board n, b.diagonalCount = 2*n*(n-1) := by
  obtain ⟨bs, _, hm, hl⟩ := h
  cases bs with
  | nil =>
    have hp := Nat.mul_pos (factorial_positive (n-n%2)) (factorial_positive (n+n%2))
    rw [← hl] at hp
    exact False.elim (Nat.lt_irrefl _ hp)
  | cons b bs => exact ⟨b, (hm b).mp (List.mem_cons.mpr (Or.inl rfl))⟩

/-- For n ≥ 2 there is a matching exactly two diagonal edges below the
    upper bound. Together with parity this identifies the second level. -/
theorem attain_second (n : Nat) (hn : 2 ≤ n)
    (h : ∃ k, Counts (fun b : Board n => b.diagonalCount + 2 = 2*n*(n-1)) k ∧
      9*k = 2*n*(n-1)*(2*n+5) * (factorial (n-n%2) * factorial (n+n%2))) :
    ∃ b : Board n, b.diagonalCount + 2 = 2*n*(n-1) := by
  obtain ⟨k, ⟨bs, _, hm, hl⟩, hk⟩ := h
  cases bs with
  | nil =>
    have hp : 0 < 9*k := by
      rw [hk]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
        (Nat.mul_pos (factorial_positive _) (factorial_positive _))
    simp only [List.length_nil] at hl
    omega
  | cons b bs => exact ⟨b, (hm b).mp (List.mem_cons.mpr (Or.inl rfl))⟩

end A403080

namespace A403080

/-! ## Counts of the actual perfect matchings

The index k in T(n,k) is half the number of diagonal edges. We use a
relation for the entries, so there is no need to posit a counting
function. Counts.unique proves that the value is unique. -/

def Entry (n k count : Nat) : Prop :=
  Counts (fun b : Board n => b.diagonalCount = 2*k) count

def M (n : Nat) := factorial (n-n%2) * factorial (n+n%2)

/-- The original maximum-diagonal formula. -/
theorem maximum (n : Nat) : Entry n (n*(n-1)) (M n) := by
  rw [Entry, ← Nat.mul_assoc]
  exact (maximum_matchings n).transport (maximum_corresponds n)

theorem maximum_attained (n : Nat) :
    ∃ b : Board n, b.diagonalCount = 2*n*(n-1) := by
  have h := maximum n
  rw [Entry, ← Nat.mul_assoc] at h
  exact attain_bound n h

/-- The number of matches for an admissible set of 2h+1 marks depends
only on the rank r of the chosen odd line and on h. The exact product
identity also proves divisibility. -/
theorem uniform_exact (n i h : Nat) (xs : List Nat) (hi : i < 2*n)
    (hl : xs.length = 2*h+1) (ha : Admissible (width n (2*i+1)) xs) :
    ∃ c, Counts (fun b : Board n => b.PrescribedMarks i xs) c ∧
      rankAt n i * c = 4^h * M n := by
  have hw : width n (2*i+1) % 2 = 1 := by rw [odd_width hi]; omega
  have hc := (admissible_iff hw (by omega : xs.length%2 = 1)).mp ha
  obtain ⟨c, hcount, he⟩ := uniform_matchings n i h xs hi hc hl
  exact ⟨c, hcount.transport (prescribed_corresponds i xs hi hc), he⟩

theorem uniform (n i h : Nat) (xs : List Nat) (hi : i < 2*n)
    (hl : xs.length = 2*h+1) (ha : Admissible (width n (2*i+1)) xs) :
    Counts (fun b : Board n => b.PrescribedMarks i xs) (4^h * M n / rankAt n i) := by
  obtain ⟨c, hcount, he⟩ := uniform_exact n i h xs hi hl ha
  rw [← he, Nat.mul_div_cancel_left c (rankAt_bounds hi).1]
  exact hcount

/-- Disjoint union over the unique three-mark line and its positions.
This version also gives zero on the two degenerate sizes n = 0, 1. -/
theorem penultimate_exact (n : Nat) :
    ∃ c, Counts (fun b : Board n => b.diagonalCount + 2 = 2*n*(n-1)) c ∧
      9*c = 2*n*(n-1)*(2*n+5) * M n := by
  obtain ⟨c, hcount, he⟩ := penultimate_matchings n
  exact ⟨c, hcount.transport (penultimate_corresponds n markRelation prescribed_corresponds), he⟩

theorem penultimate_attained (n : Nat) (hn : 2 ≤ n) :
    ∃ b : Board n, b.diagonalCount + 2 = 2*n*(n-1) :=
  attain_second n hn (penultimate_exact n)

/-- The penultimate entry of row n of OEIS A403080. -/
theorem penultimate (n : Nat) (hn : 2 ≤ n) :
    Entry n (n*(n-1)-1) (2*n*(n-1)*(2*n+5) * M n / 9) := by
  obtain ⟨c, hcount, he⟩ := penultimate_exact n
  rw [Entry, ← he, Nat.mul_div_cancel_left c (by decide : 0 < 9)]
  have hp : 1 ≤ n*(n-1) := Nat.mul_pos (by omega) (by omega)
  have eq : (fun b : Board n => b.diagonalCount = 2*(n*(n-1)-1)) =
      (fun b : Board n => b.diagonalCount + 2 = 2*n*(n-1)) := by
    funext b
    apply propext
    rw [Nat.mul_assoc]
    omega
  rw [eq]
  exact hcount

#print axioms Board.maximum_bound
#print axioms Board.diagonalCount_even
#print axioms Board.next_below
#print axioms maximum_attained
#print axioms maximum
#print axioms uniform_exact
#print axioms uniform
#print axioms penultimate_attained
#print axioms penultimate_exact
#print axioms penultimate

end A403080
