import Review403080
import ReachExamples

/-!
A second specification of the theorem. A walk here can only start at
a vertex and append a legal step. Its step test reads the two original
edge sets. The label test reads the raw cuts, computes the neighboring
line lengths directly, and compares which side of each break contains
the two attachments. This is a statement check of the same proof.
-/
namespace Review403080.Reachability

variable {n i h : Nat} {xs : List Nat}

abbrev Eligible (n i : Nat) (xs : List Nat) := {m : Matching n // prescribed i xs m}
abbrev Edge := Sum (Nat × Nat × Nat) (Nat × Nat)

def containsEdge (m : Matching n) : Edge → Prop
  | .inl (d,t,u) => (t,u) ∈ m.cross d
  | .inr (d,t) => t ∈ m.diag d

def Step (a b : Eligible n i xs) : Prop :=
  a.val ≠ b.val ∧ ∃ es : List Edge, es.length ≤ 6 ∧
    ∀ e, ¬ (containsEdge a.val e ↔ containsEdge b.val e) → e ∈ es

inductive Walk : Eligible n i xs → Eligible n i xs → Prop where
  | start (a) : Walk a a
  | append {a b c} : Walk a b → Step b c → Walk a c

def size (n i : Nat) : Nat :=
  let e := if i%2 = 0 then 2*i+2 else 2*i
  min e (4*n-e)

def delta (n i : Nat) : Nat :=
  if min (2*i+1) (4*n-(2*i+1)) < size n i then 0 else 1

def landing (i : Nat) (m : Matching n) : Nat :=
  if i%2 = 0 then ((m.cross (2*i+2)).map Prod.fst).headD 0
  else ((m.cross (2*i-1)).map Prod.snd).headD 0

def parity (i : Nat) (m : Matching n) (t : Nat) : Nat :=
  let active := if i%2 = 0 then (m.cross (2*i+1)).map Prod.fst
    else (m.cross (2*i)).map Prod.snd
  (active.filter (fun u => decide (u ≤ t))).length % 2

def standard (i : Nat) (xs : List Nat) (m : Matching n) (t : Nat) : Nat :=
  let d := delta n i
  let y := landing i m
  let s := parity i m
  if t ∈ xs ∧ t+1 ∈ xs then
    if t-1 ∉ xs ∧ t+2 ∉ xs ∧ s (t-1) = 1-d ∧ s (t+1) = d ∧
      ((t%2 = 1 ∧ y ≤ t-d) ∨ (t%2 = 0 ∧ t-d+2 ≤ y))
    then s t else (t-d)%2
  else s t

def criterion (i : Nat) (xs : List Nat) (a b : Matching n) : Prop :=
  let u := standard i xs a
  let v := standard i xs b
  let allowed := fun z => 1 ≤ z ∧ z ≤ size n i ∧ (z + u (z+delta n i-1)) % 2 = 1
  (∀ t, u t = v t) ∧ ∀ q, ¬ allowed q → ¬ allowed (q+1) →
    (q+1 < landing i a ↔ q+1 < landing i b)

open A403080.Reach in
private def convert (a : Eligible n i xs) : A403080.Reach.Eligible n i xs :=
  ⟨writeBoard a.val,a.property⟩

private def revertBoard (a : A403080.Reach.Eligible n i xs) : Eligible n i xs :=
  ⟨readBoard a.val,a.property⟩

private theorem Walk.chain {a b c : Eligible n i xs} (h : Walk a b)
    (k : Walk b c) : Walk a c := by
  induction k with
  | start => exact h
  | append _ he ih => exact .append ih he

private theorem Walk.back {a b : Eligible n i xs} (h : Walk a b) : Walk b a := by
  induction h with
  | start => exact .start _
  | append _ he ih =>
    obtain ⟨hne,l,hl,ht⟩ := he
    exact Walk.chain (.append (.start _) ⟨Ne.symm hne,l,hl,
      fun e h' => ht e fun g => h' g.symm⟩) ih

private theorem step_agrees (a b : Eligible n i xs) :
    Step a b ↔ A403080.Reach.Flip (writeBoard a.val) (writeBoard b.val) := by
  have he (m : Matching n) : containsEdge m = A403080.Reach.present (writeBoard m) := by
    funext e
    rcases e with ⟨d,t,u⟩ | ⟨d,t⟩ <;> rfl
  unfold Step
  rw [he, he]
  exact and_congr_left fun _ =>
    ⟨fun h eq => h (congrArg readBoard eq), fun h eq => h (congrArg writeBoard eq)⟩

private theorem walk_agrees (a b : Eligible n i xs) :
    Walk a b ↔ A403080.Reach.Reachable (convert a) (convert b) := by
  constructor
  · intro path
    induction path with
    | start => exact .refl _
    | append _ he ih => exact ih.trans (.step ((step_agrees _ _).mp he))
  · suffices ∀ x y : A403080.Reach.Eligible n i xs,
        A403080.Reach.Reachable x y → Walk (revertBoard x) (revertBoard y) from
      this (convert a) (convert b)
    intro x y path
    induction path with
    | refl => exact .start _
    | @step a b he =>
      exact .append (.start _) ((step_agrees (revertBoard a) (revertBoard b)).mpr he)
    | symm _ ih => exact ih.back
    | trans _ _ ih hj => exact ih.chain hj

open A403080 A403080.Reach

private theorem dims (p : Switch.Pattern n i h xs) :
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
    parity i a.val = (profile p (convert a)).s ∧
      landing i a.val = (profile p (convert a)).y := by
  rw [(profile_eq p _).1,(profile_eq p _).2]
  unfold landing parity Board.extract
  split <;> exact ⟨rfl,rfl⟩

private theorem standard_eq (p : Switch.Pattern n i h xs) (a : Eligible n i xs) :
    standard i xs a.val = normal (profile p (convert a)) := by
  funext t
  have hm (j : Nat) : (spec p).mark j ↔ j ∈ xs := Iff.rfl
  simp only [standard, normal, Two, Internal, Blocked, hm, (dims p).2, (raw p a).1,
    (raw p a).2]
  by_cases h : t ∈ xs ∧ t+1 ∈ xs
  · have tpos := ((spec p).bounds _ h.1).1
    simp only [Nat.sub_add_cancel tpos, h.1,h.2,true_and,and_true,not_and,
      ite_true]
    split <;> split <;> first | rfl | grind
  · simp only [h,false_and,ite_false]

theorem reachability (n i h : Nat) (xs : List Nat)
    (hi : i < 2*n) (hl : xs.length = 2*h+1) (hv : valid n i xs)
    (a b : Eligible n i xs) :
    Walk a b ↔ criterion i xs a.val b.val := by
  let p : Switch.Pattern n i h xs := ⟨hi,hl,hv⟩
  rw [walk_agrees, same_label p]
  simp only [criterion, standard_eq p a, standard_eq p b, (raw p a).2,
    (raw p b).2, (dims p).1, (dims p).2]
  exact and_congr (funext_iff) Iff.rfl

/-- The main cycle theorem and the independently specified walk and test
give the same answer on every pair, with the original admissibility rules. -/
theorem cycle_check (n i h : Nat) (xs : List Nat)
    (hi : i < 2*n) (hl : xs.length = 2*h+1) (hv : valid n i xs)
    (a b : Eligible n i xs) :
    (Connected (convert a) (convert b) ↔ criterion i xs a.val b.val) ∧
    (Walk a b ↔ canReach (convert a) (convert b) = true) := by
  have eq := (walk_agrees a b).trans (connected_iff _ _).symm
  exact ⟨eq.symm.trans (reachability n i h xs hi hl hv a b),
    eq.trans (canReach_correct n i h xs hi hl hv _ _).symm⟩

end Review403080.Reachability

-- Same standard route on either side of a two-position gap. The second
-- coordinate must distinguish the two pieces in the 10 × 10 example.
example :
    let key := A403080.Reach.rawLabel 10 0 (fun t => t ∈ [1,4,7])
      (fun t => A403080.Reach.cnt [4] t % 2)
    (key 3).1 = (key 6).1 ∧ (key 3).2 = 0 ∧ (key 6).2 = 4 := by
  decide +kernel

-- Both end-to-end theorems and their main proof obligations.
#print axioms A403080.Reach.state_onto
#print axioms A403080.Reach.state_inj
#print axioms A403080.Reach.state_toE
#print axioms A403080.Reach.spec_noHole
#print axioms A403080.Reach.diag_link
#print axioms A403080.Reach.shared_iff
#print axioms A403080.Reach.grid_lines
#print axioms A403080.Reach.ordinary_lines
#print axioms A403080.Reach.local_diff
#print axioms A403080.Reach.other_edges
#print axioms A403080.Reach.cross_index
#print axioms A403080.Reach.diagonal_index
#print axioms A403080.Reach.indexed
#print axioms A403080.Reach.board_neighbors
#print axioms A403080.Reach.has_loss
#print axioms A403080.Reach.flip_iff_cycle
#print axioms A403080.Reach.upper_label
#print axioms A403080.Reach.lower_path
#print axioms A403080.Reach.lower_short
#print axioms A403080.Reach.short_upper
#print axioms A403080.Reach.ordinary_path
#print axioms A403080.Reach.rest_connected
#print axioms A403080.Reach.lift_iff
#print axioms A403080.Reach.finiteLabel_iff
#print axioms A403080.Reach.classification
#print axioms A403080.Reach.complete_reachability
#print axioms A403080.Reach.canReach_correct
#print axioms Review403080.Reachability.reachability
#print axioms Review403080.Reachability.cycle_check
#print axioms A403080.Reach.Examples.illustrated_routes
#print axioms A403080.Reach.Examples.three_moves
#print axioms A403080.Reach.Examples.detour
#print axioms A403080.Reach.Examples.obstruction
