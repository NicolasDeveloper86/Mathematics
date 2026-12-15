import RunLayout
import RunDecode
import RunEquality
import IsolatedCount

/-!
# Four counters count components of the actual matching graph

Feasible words are in bijection with the first normal representatives
of the short-flip components. Different gap witnesses for the same word
are allowed. The conclusion counts distinct reachable sets of complete
boards and has only the original one-line hypotheses.
-/
namespace A403080.Reach

namespace Fast
open RunCount

variable {P : Spec} {bs : List Block}

/-- Both directions of the correspondence, including uniqueness on both
sides. Choosing the first landing makes the inverse single-valued. -/
theorem words_first (h : Layout P bs) :
    Corresponds (Accept P bs) (@First P) (fun w a => encode a bs = w) := by
  constructor
  · intro w hw
    obtain ⟨a,ha,ea⟩ := realize_word h hw
    obtain ⟨b,⟨hb,lab⟩,_⟩ := first_representative a
    exact ⟨b,hb,((encode_iff h b a hb.1 ha).mpr lab.symm).trans ea⟩
  · intro a ha
    exact ⟨encode a bs,accepts h a ha.1,rfl⟩
  · intro w a b _ ha hb ea eb
    have ab := (encode_iff h a b ha.1 hb.1).mp (ea.trans eb.symm)
    obtain ⟨_,_,uniq⟩ := first_representative a
    exact (uniq a ⟨ha,sameLabel_refl a⟩).trans (uniq b ⟨hb,ab⟩).symm
  · intro _ _ _ _ _ _ e f
    exact e.symm.trans f

variable {n i h : Nat} {xs : List Nat}

theorem short_flag (p : Switch.Pattern n i h xs) :
    decide ((spec p).d = 1) = !grows n i := by
  change decide ((if grows n i then 0 else 1 : Nat) = 1) = _
  cases grows n i <;> rfl

end Fast
open Fast

/-- Executable from the side 2n, zero-based index i among the odd lines
and strictly increasing list xs of one-based marked positions. -/
def fastCount (n i : Nat) (xs : List Nat) : Nat :=
  let d := !grows n i
  RunCount.count d (d && decide (1 ∈ xs)) (d && decide (width n (2*i+1) ∈ xs))
    (lengths (blocks d xs))

variable {n i h : Nat} {xs : List Nat}

/-- This is the formal connection from the run recurrence to the
canonical physical representatives on the strip. -/
theorem fast_count_first (p : Switch.Pattern n i h xs) :
    Counts (@First (spec p)) (fastCount n i xs) := by
  have lift := words_first (blocks_layout p)
  apply Counts.transport _ lift
  unfold Accept Closed fastCount
  have flags (t : Nat) : decide ((spec p).d = 1 ∧ t ∈ xs) =
      (!grows n i && decide (t ∈ xs)) := by
    rw [← short_flag p]
    exact Bool.eq_iff_iff.mpr (by simp)
  simp only [blocks_runs, actual_skipL p, actual_skipR p]
  simp only [flags, short_flag p]
  exact RunCount.count_correct _ _ _ _

/-- For every admissible one-line pattern the four-counter result is
the number of distinct connected components of full board matchings. -/
theorem grid_fast_count (p : Switch.Pattern n i h xs) :
    Counts (fun C : Eligible n i xs → Prop => ∃ a, C = Connected a)
      (fastCount n i xs) :=
  lift_component_count p (fast_count_first p) first_representative

/-- The two counting algorithms agree for every admissible input. -/
theorem fast_eq_transfer (p : Switch.Pattern n i h xs) :
    fastCount n i xs = componentCount (spec p) :=
  (fast_count_first p).unique (count_first _)

/-- The endpoint term in the formula for isolated marks. -/
def openEnds (n i : Nat) (xs : List Nat) : Nat :=
  if grows n i then 0
  else (decide (1 ∉ xs)).toNat + (decide (width n (2*i+1) ∉ xs)).toNat

theorem fast_isolated (p : Switch.Pattern n i h xs)
    (sep : ∀ t ∈ xs, t+1 ∉ xs) (hm : 3 ≤ xs.length) :
    fastCount n i xs = (xs.length+2+2*openEnds n i xs)*2^(xs.length-3) := by
  have runs := isolated_lengths p sep
  rw [short_flag p] at runs
  unfold fastCount
  dsimp only
  rw [runs,RunCount.isolated_count _ _ _ _ hm (pat_odd p)]
  unfold openEnds
  cases grows n i <;> simp

/-- The isolated-mark closed form counts reachable sets on actual boards. -/
theorem grid_isolated_count (p : Switch.Pattern n i h xs)
    (sep : ∀ t ∈ xs, t+1 ∉ xs) (hm : 3 ≤ xs.length) :
    Counts (fun C : Eligible n i xs → Prop => ∃ a, C = Connected a)
      ((xs.length+2+2*openEnds n i xs)*2^(xs.length-3)) := by
  rw [← fast_isolated p sep hm]
  exact grid_fast_count p

/-- Gap independence for actual counts. Even the board sizes may differ.
Endpoint contacts matter only when the active neighbor is shorter. -/
theorem grid_gap_independence {n' i' h' : Nat} {ys : List Nat}
    (a : Switch.Pattern n i h xs) (b : Switch.Pattern n' i' h' ys)
    (direction : grows n i = grows n' i')
    (runs : lengths (blocks (!grows n i) xs) = lengths (blocks (!grows n' i') ys))
    (ends : grows n i = false →
      (1 ∈ xs ↔ 1 ∈ ys) ∧ (width n (2*i+1) ∈ xs ↔ width n' (2*i'+1) ∈ ys)) :
    ∃ k, Counts (fun C : Eligible n i xs → Prop => ∃ x, C = Connected x) k ∧
      Counts (fun C : Eligible n' i' ys → Prop => ∃ x, C = Connected x) k := by
  refine ⟨_,grid_fast_count a,?_⟩
  suffices e : fastCount n i xs = fastCount n' i' ys by rw [e]; exact grid_fast_count b
  unfold fastCount
  dsimp only
  rw [runs,← direction]
  cases hg : grows n i with
  | true => simp
  | false => simp only [(ends hg).1,(ends hg).2]

end A403080.Reach
