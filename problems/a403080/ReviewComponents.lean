import ReviewReachability
import ComponentResults
import RunGrid

/-!
# Checking the component statistics in the reviewer model

A group is a set of matchings reachable from one prescribed matching.
Walk is the reviewer definition using the actual crossing and diagonal
edges at every step. Both cardinalities below refer to complete boards.
The right sides use the original cut lists and the dimensions of the grid.
These are checks of the statements of the same proofs.
-/

namespace Review403080.Components
open Reachability

variable {n i h : Nat} {xs : List Nat}

/-- Reachable matchings as a predicate on all boards of side 2n. -/
def group (a : Eligible n i xs) (m : Matching n) : Prop :=
  ∃ hm : prescribed i xs m, Walk a ⟨m,hm⟩

def numberOfGroups (n i : Nat) (xs : List Nat) (k : Nat) : Prop :=
  ∃ cs : List (Matching n → Prop), cs.Nodup ∧
    (∀ C, C ∈ cs ↔ ∃ a : Eligible n i xs, C = group a) ∧ cs.length = k

/-- Use the raw marked positions to test the exceptional run of length two.
Here t and t+1 are marked and u,w are the two surrounding prefix parities. -/
def locked (xs : List Nat) (d y t u w : Nat) : Prop :=
  t-1 ∉ xs ∧ t+2 ∉ xs ∧ u = 1-d ∧ w = d ∧
    ((t%2 = 1 ∧ y ≤ t-d) ∨ (t%2 = 0 ∧ t-d+2 ≤ y))

def allowed (n i : Nat) (s : Nat → Nat) (z : Nat) : Prop :=
  1 ≤ z ∧ z ≤ size n i ∧ (z + s (z+delta n i-1)) % 2 = 1

def piece (n i : Nat) (s : Nat → Nat) (x y : Nat) : Prop :=
  allowed n i s y ∧ ∀ q, ¬ allowed n i s q → ¬ allowed n i s (q+1) →
    (q+1 < x ↔ q+1 < y)

/-- Each pair of consecutive marks contributes a bit unless its prefix
is required by the landing position or the exceptional run. -/
noncomputable def choices (len d : Nat) (xs : List Nat) (s : Nat → Nat) (y : Nat) : Nat := by
  classical
  exact ((List.range len).filter fun t => decide
    (t ∈ xs ∧ t+1 ∈ xs ∧ t ≠ y+d-1 ∧ ¬ locked xs d y t (s (t-1)) (s (t+1)))).length

noncomputable def slice (i : Nat) (xs : List Nat) (a : Matching n) (y : Nat) : Nat := by
  classical
  let s := standard i xs a
  exact if piece n i s (landing i a) y
    then 2 ^ choices (min (2*i+1) (4*n-(2*i+1))) (delta n i) xs s y
    else 0

def multiplier (n i : Nat) : Nat :=
  let widths := (List.range n).map (fun k => min (2*k+1) (2*n-(2*k+1)))
  ((widths.eraseIdx (i/2)).map (fun r => r*(r+1))).prod

noncomputable def members (i : Nat) (xs : List Nat) (a : Matching n) : Nat :=
  ((List.range (size n i)).map (fun j => slice i xs a (j+1))).sum * multiplier n i

/-- A first landing y must be legal, and neither of the previous two
positive positions may be legal. Check each when its prefix bit is read. -/
def firstAt (d y t v : Nat) : Prop :=
  ∀ z, 1 ≤ z → z ≤ y → y ≤ z+2 → z+d-1 = t → ((z+v)%2 = 1 ↔ z = y)

def nextBit (xs : List Nat) (d y t u v w : Nat) : Prop :=
  firstAt d y t v ∧ (t+1 ∈ xs ∨ w = v) ∧
  (t ∈ xs ∧ t+1 ∈ xs → v = (t-d)%2 ∨ locked xs d y t u w)

noncomputable def scan (xs : List Nat) (d y : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, t, _, v => by
    classical
    exact if v = 1 ∧ firstAt d y t v then 1 else 0
  | l+1, t, u, v => by
    classical
    exact (if nextBit xs d y t u v 0 then scan xs d y l (t+1) v 0 else 0) +
          (if nextBit xs d y t u v 1 then scan xs d y l (t+1) v 1 else 0)

noncomputable def groups (n i : Nat) (xs : List Nat) : Nat :=
  ((List.range (size n i)).map fun j =>
    scan xs (delta n i) (j+1) (min (2*i+1) (4*n-(2*i+1))) 0 0 0).sum

open A403080
open A403080.Reach hiding Eligible

private def encode (a : Eligible n i xs) : Reach.Eligible n i xs :=
  ⟨writeBoard a.val, a.property⟩

private def decode (b : Reach.Eligible n i xs) : Eligible n i xs :=
  ⟨readBoard b.val, b.property⟩

private theorem walks (p : Switch.Pattern n i h xs) (a b : Eligible n i xs) :
    Walk a b ↔ Connected (encode a) (encode b) :=
  (cycle_check n i h xs p.index p.len p.valid a b).2.trans
    (canReach_correct n i h xs p.index p.len p.valid (encode a) (encode b))

private theorem dimensions (p : Switch.Pattern n i h xs) :
    size n i = (spec p).N ∧ delta n i = (spec p).d := by
  have hE := (across_widths p.index).1
  have hn : size n i = (spec p).N := by
    change size n i = lineSize (rankAt n i) (grows n i)
    rw [← hE]
    unfold size width
    split <;> dsimp <;> omega
  have hl := spec_len p
  unfold Len width at hl
  have hd := (spec p).bit
  have hs := (spec p).size
  refine ⟨hn,?_⟩
  unfold delta
  rw [hn]
  split <;> omega

private theorem raw (p : Switch.Pattern n i h xs) (a : Eligible n i xs) :
    parity i a.val = (profile p (encode a)).s ∧
      landing i a.val = (profile p (encode a)).y := by
  rw [(profile_eq p _).1,(profile_eq p _).2]
  unfold landing parity Board.extract
  split <;> exact ⟨rfl,rfl⟩

private theorem standard_eq (p : Switch.Pattern n i h xs) (a : Eligible n i xs) :
    standard i xs a.val = normal (profile p (encode a)) := by
  funext t
  have hm (j : Nat) : (spec p).mark j ↔ j ∈ xs := Iff.rfl
  simp only [standard, normal, Two, Internal, Blocked, hm, (dimensions p).2, (raw p a).1,
    (raw p a).2]
  by_cases h : t ∈ xs ∧ t+1 ∈ xs
  · have tpos := ((spec p).bounds _ h.1).1
    simp only [Nat.sub_add_cancel tpos, h.1,h.2,true_and,and_true,not_and,
      ite_true]
    split <;> split <;> first | rfl | grind
  · simp only [h,false_and,ite_false]

private theorem multiplier_eq (n i : Nat) :
    multiplier n i = ((others n i).map ordinary).prod := by
  have he : (List.range n).map (fun k => min (2*k+1) (2*n-(2*k+1))) = centers n := by
    apply List.ext_getElem
    · simp [centers_length]
    intro k _ hk
    have h := centers_index n k (by simpa [centers_length] using hk)
    rw [List.getElem?_eq_getElem hk] at h
    rw [List.getElem_map, List.getElem_range]
    exact (Option.some.inj h).symm
  simp only [multiplier, he, others, funext ordinary_eq]

private theorem choices_eq (p : Switch.Pattern n i h xs) (s : Nat → Nat) (y : Nat) :
    choices (min (2*i+1) (4*n-(2*i+1))) (delta n i) xs s y =
      (freeIndices (spec p) s y).length := by
  have hm (j : Nat) : (spec p).mark j ↔ j ∈ xs := Iff.rfl
  change choices (width n (2*i+1)) _ _ _ _ = _
  rw [← spec_len p, (dimensions p).2]
  apply congrArg List.length
  apply List.filter_congr
  intro t _
  apply decide_eq_decide.mpr
  simp only [FreeAt, Two, Internal, hm, locked]
  by_cases h : t ∈ xs ∧ t+1 ∈ xs
  · have tpos := ((spec p).bounds _ h.1).1
    rw [Nat.sub_add_cancel tpos]
    grind
  · grind

private theorem next_eq (p : Switch.Pattern n i h xs) (y t u v w : Nat) :
    nextBit xs (delta n i) y t u v w ↔ Transfer.Transition (spec p) y t u v w := by
  have hm (j : Nat) : (spec p).mark j ↔ j ∈ xs := Iff.rfl
  simp only [nextBit, Transfer.Transition, (dimensions p).2, Two, Internal, hm, locked]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · by_cases h : t+1 ∈ xs <;> simp [h, eq_comm]
  · apply imp_congr_right
    intro h
    have tpos := ((spec p).bounds _ h.1).1
    simp only [Nat.sub_add_cancel tpos, h.1, h.2, true_and, and_true, and_assoc]

private theorem scan_eq (p : Switch.Pattern n i h xs) (y l k u v : Nat) :
    scan xs (delta n i) y l k u v = Transfer.transfer (spec p) y l k u v := by
  classical
  induction l generalizing k u v with
  | zero =>
    rw [scan, Transfer.transfer, (dimensions p).2]
    rfl
  | succ l ih =>
    rw [scan, Transfer.transfer, ih, ih]
    congr 1
    · exact ite_congr (propext (next_eq p y k u v 0)) (fun _ => rfl) (fun _ => rfl)
    · exact ite_congr (propext (next_eq p y k u v 1)) (fun _ => rfl) (fun _ => rfl)

private theorem groups_eq (p : Switch.Pattern n i h xs) :
    groups n i xs = componentCount (spec p) := by
  unfold groups componentCount
  rw [(dimensions p).1]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  change scan xs _ _ (width n (2*i+1)) _ _ _ = _
  rw [← spec_len p, scan_eq p]

private theorem slice_eq (p : Switch.Pattern n i h xs) (a : Eligible n i xs) (y : Nat) :
    slice i xs a.val y = attachmentWeight (profile p (encode a)) y := by
  classical
  unfold slice attachmentWeight
  dsimp only
  rw [standard_eq p, (raw p a).2, choices_eq p]
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  unfold piece allowed
  rw [(dimensions p).1, (dimensions p).2]
  rfl

private theorem members_eq (p : Switch.Pattern n i h xs) (a : Eligible n i xs) :
    members i xs a.val =
      componentSize (profile p (encode a)) * ((others n i).map ordinary).prod := by
  unfold members componentSize
  rw [(dimensions p).1, multiplier_eq]
  exact congrArg (· * _) (congrArg List.sum (List.map_congr_left fun j _ => slice_eq p a (j+1)))

/-- Extend a set of eligible boards to all matchings, excluding those
that violate the prescribed marks. -/
private def extend (C : Reach.Eligible n i xs → Prop) (m : Matching n) : Prop :=
  ∃ hm : prescribed i xs m, C (encode ⟨m,hm⟩)

private theorem extend_eq (p : Switch.Pattern n i h xs) (a : Reach.Eligible n i xs) :
    extend (Connected a) = group (decode a) := by
  funext m
  apply propext
  exact exists_congr fun hm => (walks p (decode a) ⟨m,hm⟩).symm

private theorem extend_inj (S T : Reach.Eligible n i xs → Prop) (he : extend S = extend T) :
    S = T := by
  funext a
  apply propext
  have at_a (C : Reach.Eligible n i xs → Prop) : extend C (decode a).val ↔ C a :=
    ⟨fun ⟨_,h⟩ => h, fun h => ⟨(decode a).property,h⟩⟩
  rw [← at_a S, ← at_a T, he]

/-- The distinct sets obtainable by walks are counted by a scan of the
prescribed diagonal for each possible first landing. -/
theorem component_count (n i h : Nat) (xs : List Nat)
    (hi : i < 2*n) (hl : xs.length = 2*h+1) (hv : valid n i xs) :
    numberOfGroups n i xs (groups n i xs) := by
  let p : Switch.Pattern n i h xs := ⟨hi,hl,hv⟩
  rw [groups_eq p]
  change Counts (fun C : Matching n → Prop => ∃ a : Eligible n i xs, C = group a) _
  apply (grid_component_count p).transport (R := fun S C => C = extend S)
  constructor
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,⟨decode a,extend_eq p a⟩,rfl⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,⟨encode a,rfl⟩,(extend_eq p (encode a)).symm⟩
  · exact fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂.symm
  · exact fun S T _ _ _ _ h₁ h₂ => extend_inj S T (h₁.symm.trans h₂)

/-- Count the actual matchings reachable by walks from any given
eligible matching. The number of free choices is read from its cuts. -/
theorem component_size (n i h : Nat) (xs : List Nat)
    (hi : i < 2*n) (hl : xs.length = 2*h+1) (hv : valid n i xs)
    (a : Eligible n i xs) :
    cardinal (group a) (members i xs a.val) := by
  let p : Switch.Pattern n i h xs := ⟨hi,hl,hv⟩
  rw [members_eq p a]
  change Counts (group a) _
  apply (grid_component_size p (encode a)).transport (R := fun b m => m = (decode b).val)
  constructor
  · intro b hb
    exact ⟨_,⟨(decode b).property,(walks p a (decode b)).mpr hb⟩,rfl⟩
  · rintro m ⟨hm,hw⟩
    exact ⟨encode ⟨m,hm⟩,(walks p a ⟨m,hm⟩).mp hw,rfl⟩
  · exact fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂.symm
  · intro b c _ _ _ _ h₁ h₂
    exact Subtype.ext (congrArg writeBoard (h₁.symm.trans h₂))

/-- Read the line length and direction from the raw board dimensions.
The group predicate is expressed entirely in terms of walks on matchings. -/
def fourCounters (n i : Nat) (xs : List Nat) : Nat :=
  let short := decide (delta n i = 1)
  RunCount.count short (short && decide (1 ∈ xs))
    (short && decide (min (2*i+1) (4*n-(2*i+1)) ∈ xs))
    (Fast.lengths (Fast.blocks short xs))

theorem fast_component_count (n i h : Nat) (xs : List Nat)
    (hi : i < 2*n) (hl : xs.length = 2*h+1) (hv : valid n i xs) :
    numberOfGroups n i xs (fourCounters n i xs) := by
  let p : Switch.Pattern n i h xs := ⟨hi,hl,hv⟩
  have old := component_count n i h xs hi hl hv
  rw [groups_eq p,← fast_eq_transfer p] at old
  unfold fourCounters
  rw [(dimensions p).2,Fast.short_flag p]
  exact old

/-- The endpoint correction uses the two original physical endpoints. -/
theorem isolated_component_count (n i h : Nat) (xs : List Nat)
    (hi : i < 2*n) (hl : xs.length = 2*h+1) (hv : valid n i xs)
    (sep : ∀ t ∈ xs, t+1 ∉ xs) (hm : 3 ≤ xs.length) :
    let e := if delta n i = 1 then
        (decide (1 ∉ xs)).toNat + (decide (min (2*i+1) (4*n-(2*i+1)) ∉ xs)).toNat
      else 0
    numberOfGroups n i xs ((xs.length+2+2*e)*2^(xs.length-3)) := by
  let p : Switch.Pattern n i h xs := ⟨hi,hl,hv⟩
  have old := component_count n i h xs hi hl hv
  rw [groups_eq p,← fast_eq_transfer p,fast_isolated p sep hm] at old
  have eq : delta n i = 1 ↔ grows n i = false := by
    rw [(dimensions p).2]
    change (if grows n i then 0 else 1 : Nat) = 1 ↔ _
    cases grows n i <;> decide
  dsimp only
  simp only [eq]
  unfold openEnds width at old
  cases hg : grows n i <;> rw [hg] at old <;> exact old

end Review403080.Components

#print axioms Review403080.Components.component_count
#print axioms Review403080.Components.component_size
#print axioms Review403080.Components.fast_component_count
#print axioms Review403080.Components.isolated_component_count
