import Review403080
import Switches

/-!
A statement check against Review403080.Matching, whose degree condition,
edge lists and prescribed mark predicate are specified separately from Board.
Use only edge lists and actual diagonal lengths in the target below. This
is a second specification for the same proof, not a second proof.
-/

namespace Review403080.Switches
variable {n i h : Nat} {xs : List Nat}

abbrev Eligible (n i : Nat) (xs : List Nat) := {m : Matching n // prescribed i xs m}
abbrev Code (n i h : Nat) (xs : List Nat) :=
  Eligible n i [xs.headD 0] × (Fin (2*h) → Bool)

/-- Direction toward the active neighbor at each prescribed position,
followed by the position where the far line attaches to that neighbor. -/
def readEdges (i : Nat) (xs : List Nat) (m : Matching n) : List Bool × Nat :=
  let active := if i%2 = 0 then (m.cross (2*i+1)).map Prod.fst
                else (m.cross (2*i)).map Prod.snd
  let y := if i%2 = 0 then ((m.cross (2*i+2)).map Prod.fst).headD 0
           else ((m.cross (2*i-1)).map Prod.snd).headD 0
  (xs.map (fun t => decide (t ∈ active)), y)

def wider (n i : Nat) : Bool :=
  let len := fun d => min d (4*n-d)
  let neighbor := if i%2 = 0 then 2*i+2 else 2*i
  decide (len (2*i+1) < len neighbor)

/-- The three cases in SWITCHES.md. In the middle interval, round to
the even member of the pair and record whether this moved the attachment. -/
def expected (i : Nat) (xs : List Nat) (m : Matching n) : (List Bool × Nat) × List Bool :=
  let z := readEdges i xs m
  if xs.length ≤ 1 then (z, []) else
    let delta := if wider n i then 0 else 1
    let lo := xs.headD 0 - delta
    let hi := xs.getLastD 0 - delta
    let y := z.2
    let pair :=
      if y ≤ lo then (y, z.1.headD false)
      else if hi < y then (y, z.1.getLastD false)
      else if y%2 = 0 then (y, false)
      else (if y%2 = lo%2 then y-1 else y+1, true)
    (([true], pair.1), z.1.tail.dropLast ++ [pair.2])

/-- The changed crossing edges can only lie between four consecutive
diagonals. The changed diagonal edges must lie on those same lines. -/
def localChange (i : Nat) (a b : Matching n) : Prop :=
  let d₀ := if i%2 = 0 then 2*i else 2*i-1
  (∀ d, d < d₀ ∨ d₀+2 < d → a.cross d = b.cross d) ∧
  (∀ d, d < d₀ ∨ d₀+3 < d → a.diag d = b.diag d)

private theorem agree_edges (m : Matching n) :
    readEdges i xs m = A403080.Switch.observed i xs (writeBoard m) := by
  unfold readEdges A403080.Switch.observed A403080.Switch.observe A403080.Board.extract
  by_cases he : i%2 = 0
  · simp only [he, ite_true]; rfl
  · simp only [he, ite_false]; rfl

private theorem agree_width (hi : i < 2*n) : wider n i = A403080.grows n i := by
  unfold wider A403080.grows A403080.rankAt A403080.midAt
  apply decide_eq_decide.mpr
  split <;> dsimp only <;> omega

private theorem agree_code (hi : i < 2*n) (m : Matching n) :
    expected i xs m =
      A403080.Switch.encode (A403080.grows n i) xs
        (A403080.Switch.observed i xs (writeBoard m)) := by
  unfold expected
  rw [agree_edges, agree_width hi]
  rfl

/-- Quantify over all actual matchings, and every possible setting of
the 2h switches on every eligible single-mark matching. -/
theorem switches (n i h : Nat) (xs : List Nat) (hi : i < 2*n)
    (hl : xs.length = 2*h+1) (hv : valid n i xs) :
    ∃ pack : Eligible n i xs → Code n i h xs,
    ∃ unpack : Code n i h xs → Eligible n i xs,
      (∀ x, unpack (pack x) = x) ∧ (∀ w, pack (unpack w) = w) ∧
      ∀ x, expected i xs x.val =
          (readEdges i [xs.headD 0] (pack x).1.val, List.ofFn (pack x).2) ∧
        localChange i x.val (pack x).1.val := by
  have p : A403080.Switch.Pattern n i h xs := ⟨hi, hl, hv⟩
  let into := fun x : Eligible n i xs =>
    (⟨writeBoard x.val, x.property⟩ : A403080.Switch.Matching n i xs)
  let out := fun b : A403080.Switch.Matching n i xs =>
    (⟨readBoard b.val, b.property⟩ : Eligible n i xs)
  let code := fun w : A403080.Switch.Settings n i h xs =>
    ((⟨readBoard w.1.val, w.1.property⟩, w.2) : Code n i h xs)
  let data := fun w : Code n i h xs =>
    ((⟨writeBoard w.1.val, w.1.property⟩, w.2) : A403080.Switch.Settings n i h xs)
  refine ⟨fun x => code (p.pack (into x)), fun w => out (p.unpack (data w)), ?_, ?_, ?_⟩
  · intro x
    exact congrArg out (p.unpack_pack (into x))
  · intro w
    exact congrArg code (p.pack_unpack (data w))
  · intro x
    have he := p.pack_spec (into x)
    constructor
    · rw [agree_code hi, agree_edges]
      exact he.1
    · exact ⟨A403080.Switch.outside_across_interval hi (into x).property
        (p.pack (into x)).1.property he.2,
        A403080.Switch.outside_along_interval hi (into x).property
        (p.pack (into x)).1.property he.2⟩

/- The example from the research note. The five-dot diagonal just
below the main diagonal has index 2 in the 6 × 6 grid. -/
example : A403080.Counts (fun b : A403080.Board 3 => b.PrescribedMarks 2 [1,2,3]) 64 := by
  apply A403080.Switch.switch_count 3 2 1 [1,2,3] (by decide) rfl
  constructor
  · decide
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      simp [A403080.width]

/-- Two of the answers have identical direction lists and distinct attachments. -/
example :
    [[false,false], [false,true], [true,false], [true,true]].map
      (fun bs => A403080.Switch.decode true [1,2,3] (([true],2), bs)) =
    [([true,false,false],2), ([false,false,true],3),
     ([true,true,true],2), ([true,true,true],3)] := by decide

end Review403080.Switches

-- The runner checks these reports in a fresh build directory.
#print axioms A403080.Switch.active_spec
#print axioms A403080.Switch.placement_chart
#print axioms A403080.Switch.encode_ok
#print axioms A403080.Switch.decode_ok
#print axioms A403080.Switch.route_bijection
#print axioms A403080.Switch.interior_flip
#print axioms A403080.Switch.last_flip
#print axioms A403080.Switch.lift_routes
#print axioms A403080.Switch.outside_across_interval
#print axioms A403080.Switch.outside_along_interval
#print axioms A403080.Switch.switch_bijection
#print axioms A403080.Switch.singleton_identity
#print axioms A403080.Switch.family_count
#print axioms A403080.Switch.scaled_count
#print axioms A403080.Switch.switch_count
#print axioms A403080.Switch.Pattern.pack_spec
#print axioms A403080.Switch.Pattern.unpack_spec
#print axioms A403080.Switch.Pattern.unpack_pack
#print axioms A403080.Switch.Pattern.pack_unpack
#print axioms A403080.Switch.Pattern.pack_act
#print axioms A403080.Switch.Pattern.act_outside
#print axioms A403080.Switch.Pattern.act_local
#print axioms A403080.Switch.Pattern.act_zero
#print axioms A403080.Switch.Pattern.act_xor
#print axioms A403080.Switch.Pattern.act_free
#print axioms A403080.Switch.Pattern.orbit_iff
#print axioms A403080.Switch.Pattern.flip_at
#print axioms A403080.Switch.Pattern.flip_twice
#print axioms A403080.Switch.Pattern.flip_comm
#print axioms A403080.Switch.Pattern.flip_ne
#print axioms Review403080.Switches.switches
