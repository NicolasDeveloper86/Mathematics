import Reachability

/-!
# Four counters for the number of distinct feasible run labels

The input is a list of lengths of maximal marked runs, a flag for a shorter
active neighbor and two flags excluding the exterior gaps. The geometric
reduction to run labels is in COMPONENT_COUNT.md and EDGE_TESTS.md.
Here we prove the counting recurrence at the level of these labels.

Each run contributes the parity *before* the run and one test bit. The
parity after the last run is one. We store runs and labels in reverse
order, so the last run is the head. A bit with no test is always false.
-/
namespace A403080.Reach.RunCount

structure Run where
  rank : Nat
  len : Nat
  shorter : Bool

def runs (shorter : Bool) (lengths : List Nat) : List Run :=
  (lengths.foldl (fun (acc : Nat × List Run) len =>
    (acc.1 + len, ⟨acc.1, len, shorter⟩ :: acc.2)) (1, [])).2

inductive Mode where
  | plain
  | barrier
  | evenDouble
  | oddDouble

/-- Only singletons and eligible double runs can carry nonconstant tests. -/
def mode (x : Run) (p r : Bool) : Mode :=
  let d := x.shorter.toNat
  if x.len = 2 ∧ p.toNat = 1-d ∧ r.toNat = d then
    if x.rank % 2 = 0 then .evenDouble else .oddDouble
  else if x.len = 1 ∧ p ≠ r ∧ p.toNat = (x.rank-d) % 2 then .barrier
  else .plain

/-- True on the first argument means the run lies to the left of the gap.
A barrier tests whether the attachment lies before the singleton. -/
def Mode.ok : Mode → Bool → Bool → Bool
  | .plain, _, b => !b
  | .barrier, left, b => b != left
  | .evenDouble, left, b => left || !b
  | .oddDouble, left, b => !left || !b

abbrev Word := List (Bool × Bool)

/-- A string of runs all on one side, starting and ending at fixed parities. -/
def Side (left entry : Bool) : List Run → Bool → Word → Prop
  | [], r, w => r = entry ∧ w = []
  | _ :: _, _, [] => False
  | x :: xs, r, (p,b) :: w =>
    (mode x p r).ok left b = true ∧ Side left entry xs p w

/-- There is some retained gap witnessing the label. The cut is existential,
so even if there are several legal cuts the word itself occurs just once. -/
def AtGap (skipFirst skipLast : Bool) (xs : List Run) (r : Bool) (w : Word) : Prop :=
  ∃ (ls rs : List Run) (u v : Word) (q : Bool),
    xs = rs ++ ls ∧ w = v ++ u ∧
    (skipFirst = true → ls ≠ []) ∧ (skipLast = true → rs ≠ []) ∧
    Side true false ls q u ∧ Side false q rs r v

/-- Number of choices for a run lying on the left of the gap. -/
def Mode.L : Mode → Nat
  | .evenDouble => 2
  | _ => 1

/-- Number of choices for a run lying on the right of the gap. -/
def Mode.R : Mode → Nat
  | .oddDouble => 2
  | _ => 1

/-- Number of choices that work on both sides of this run. -/
def Mode.C : Mode → Nat
  | .barrier => 0
  | _ => 1

/-- Increment at this gap, discounting choices already counted to its left. -/
def Mode.D (m : Mode) (first clipped : Bool) : Nat :=
  if clipped then 0 else if first then m.L else m.L - m.C

abbrev Row := Nat × Nat

def get (a : Row) (p : Bool) : Nat := if p then a.2 else a.1

def row (f : Bool → Nat) : Row := (f false, f true)

private theorem get_row (f : Bool → Nat) (r : Bool) : get (row f) r = f r := by
  cases r <;> rfl

structure Four where
  pending : Row
  seen : Row

def addBoth (f : Bool → Nat) : Nat := f false + f true

def step (a : Four) (x : Run) (first clipped : Bool) : Four where
  pending := row fun r => addBoth fun p => get a.pending p * (mode x p r).L
  seen := row fun r => addBoth fun p =>
    get a.seen p * (mode x p r).R + get a.pending p * (mode x p r).D first clipped

def scan (skipFirst : Bool) : Bool → List Run → Four
  | skipLast, [] =>
    ⟨(1,0), (if skipFirst || skipLast then 0 else 1, 0)⟩
  | skipLast, x :: xs =>
    step (scan skipFirst false xs) x (skipFirst && xs.isEmpty) skipLast

/-! Counting disjoint alternatives. -/

private theorem replace {α : Type} {P Q : α → Prop} {k : Nat}
    (h : Counts P k) (e : ∀ a, P a ↔ Q a) : Counts Q k := by
  rw [show Q = P from funext fun x => propext (e x).symm]
  exact h

private theorem singleton {α : Type} (x : α) : Counts (fun a => a = x) 1 :=
  ⟨[x], by simp, by simp, rfl⟩

private theorem enable {α : Type} {P : α → Prop} {k : Nat}
    (h : Counts P k) (g : Bool) : Counts (fun x => g = true ∧ P x) (if g then k else 0) := by
  cases g
  · exact ⟨[], by simp, by simp, rfl⟩
  · simpa using h

private theorem combine {α : Type} {P Q : α → Prop} {k j : Nat}
    (hp : Counts P k) (hq : Counts Q j) (h : ∀ x, P x → Q x → False) :
    Counts (fun x => P x ∨ Q x) (k+j) := by
  obtain ⟨xs,hx,ex,rfl⟩ := hp
  obtain ⟨ys,hy,ey,rfl⟩ := hq
  refine ⟨xs ++ ys, List.nodup_append.mpr ⟨hx,hy,?_⟩, ?_, List.length_append⟩
  · rintro a ha b hb rfl
    exact h a ((ex a).mp ha) ((ey a).mp hb)
  · intro a
    simp only [List.mem_append, ex, ey]

private def tag (t : Bool × Bool) (P : Word → Prop) (w : Word) : Prop :=
  ∃ v, w = t :: v ∧ P v

private theorem tagged {P : Word → Prop} {k : Nat} (h : Counts P k) (t : Bool × Bool) :
    Counts (tag t P) k := by
  obtain ⟨xs,hx,ex,rfl⟩ := h
  refine ⟨xs.map (t :: ·), ?_, ?_, by simp⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).2) hx
  · intro w
    simp only [List.mem_map, tag, ex]
    exact exists_congr fun v => by rw [and_comm, eq_comm]

private def head (F : Bool → Bool → Word → Prop) : Word → Prop
  | [] => False
  | (p,b) :: w => F p b w

private theorem next {F : Bool → Bool → Word → Prop} {n : Bool → Bool → Nat}
    (h : ∀ p b, Counts (F p b) (n p b)) :
    Counts (head F) (addBoth fun p => addBoth (n p)) := by
  have pair (p : Bool) : Counts (fun w =>
      tag (p,false) (F p false) w ∨ tag (p,true) (F p true) w) (addBoth (n p)) := by
    apply combine (tagged (h p false) (p,false)) (tagged (h p true) (p,true))
    rintro _ ⟨u,rfl,_⟩ ⟨v,hv,_⟩
    cases hv
  have disj (w : Word) :
      (tag (false,false) (F false false) w ∨ tag (false,true) (F false true) w) →
      (tag (true,false) (F true false) w ∨ tag (true,true) (F true true) w) → False := by
    rintro (⟨_,rfl,_⟩ | ⟨_,rfl,_⟩) (⟨_,h',_⟩ | ⟨_,h',_⟩) <;> cases h'
  refine replace (combine (pair false) (pair true) disj) ?_
  rintro (_ | ⟨⟨p,b⟩,w⟩)
  · simp [head, tag]
  · cases p <;> cases b <;> simp [head, tag]

private theorem head_iff (F : Bool → Bool → Word → Prop) (w : Word) :
    head F w ↔ ∃ p b u, w = (p,b) :: u ∧ F p b u := by
  cases w with
  | nil => simp [head]
  | cons a u =>
    obtain ⟨p,b⟩ := a
    cases p <;> cases b <;> simp [head]

/-! A witness either lies at the current end or has a last run on its right. -/
private theorem at_nil (s e r : Bool) (w : Word) :
    AtGap s e [] r w ↔ (s || e) = false ∧ r = false ∧ w = [] := by
  constructor
  · rintro ⟨ls,rs,u,v,q,hx,hw,hl,hr,h1,h2⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hx.symm
    obtain ⟨rfl,rfl⟩ := h1
    obtain ⟨rfl,rfl⟩ := h2
    cases s <;> cases e <;> simp_all
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨[],[],[],[],false,rfl,rfl,by simp_all,by simp_all,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

private theorem prev_gap (s : Bool) (xs : List Run) (r : Bool) (w : Word)
    (hw : Side true false xs r w) :
    AtGap s false xs r w ↔ (s && xs.isEmpty) = false := by
  cases xs with
  | nil =>
    obtain ⟨rfl,rfl⟩ := hw
    simp [at_nil]
  | cons x xs =>
    suffices AtGap s false (x::xs) r w by simp [this]
    exact ⟨x::xs, [], w, [], r, rfl, rfl, by simp, by simp, hw, ⟨rfl,rfl⟩⟩

private theorem at_cons (s e : Bool) (x : Run) (xs : List Run) (r : Bool) (w : Word) :
    AtGap s e (x::xs) r w ↔
    head (fun p b u =>
      ((mode x p r).ok false b = true ∧ AtGap s false xs p u) ∨
      (e = false ∧ (mode x p r).ok true b = true ∧ Side true false xs p u)) w := by
  rw [head_iff]
  constructor
  · rintro ⟨ls,rs,u,v,q,hx,hw,hl,hr,h1,h2⟩
    cases rs with
    | nil =>
      obtain ⟨rfl,rfl⟩ := h2
      simp only [List.nil_append] at hx hw
      subst ls w
      cases u with
      | nil => contradiction
      | cons a u =>
        obtain ⟨p,b⟩ := a
        obtain ⟨h,h'⟩ := h1
        exact ⟨p,b,u,rfl,.inr ⟨by simp_all,h,h'⟩⟩
    | cons z zs =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj hx
      cases v with
      | nil => contradiction
      | cons a v =>
        obtain ⟨p,b⟩ := a
        obtain ⟨h,h'⟩ := h2
        exact ⟨p,b,v ++ u,hw,.inl ⟨h,ls,zs,u,v,q,rfl,rfl,hl,by simp,h1,h'⟩⟩
  · rintro ⟨p,b,u,rfl,(⟨h,ls,rs,t,v,q,hx,hw,hl,_,h1,h2⟩ | ⟨he,h,h'⟩)⟩
    · exact ⟨ls,x::rs,t,(p,b)::v,q,by simp [hx],by simp [hw],hl,by simp,h1,⟨h,h2⟩⟩
    · exact ⟨x::xs,[],(p,b)::u,[],r,rfl,rfl,by simp,by simp [he],⟨h,h'⟩,⟨rfl,rfl⟩⟩

/-- An option newly seen at the end must work on the left. Unless this
is the first retained gap, the same choice on the right would make the
word feasible one gap earlier. -/
private def extra (m : Mode) (first clipped b : Bool) : Bool :=
  !clipped && m.ok true b && (first || !m.ok false b)

private theorem local_count {P Q : Word → Prop} {A B : Nat}
    (hA : Counts P A) (hB : Counts Q B)
    (m : Mode) (first clipped b : Bool)
    (earlier : ∀ w, P w → (Q w ↔ first = false)) :
    Counts (fun w =>
      (m.ok false b = true ∧ Q w) ∨
      (clipped = false ∧ m.ok true b = true ∧ P w))
      ((if m.ok false b then B else 0) + if extra m first clipped b then A else 0) := by
  refine replace (combine (enable hB (m.ok false b))
    (enable hA (extra m first clipped b)) ?_) ?_
  · rintro w ⟨hr,hq⟩ ⟨he,hp⟩
    have hf := (earlier w hp).mp hq
    simp [extra,hr,hf] at he
  · intro w
    by_cases h : P w
    · rw [earlier w h]
      cases first <;> cases ht : m.ok false b <;> simp [extra,h,ht]
    · simp [h]

private theorem left_arith (m : Mode) (A : Nat) :
    addBoth (fun b => if m.ok true b then A else 0) = A * m.L := by
  cases m <;> simp [Mode.L,Mode.ok,addBoth,Nat.mul_two]

private theorem seen_arith (m : Mode) (first clipped : Bool) (A B : Nat) :
    addBoth (fun b => (if m.ok false b then B else 0) +
        if extra m first clipped b then A else 0) =
      B * m.R + A * m.D first clipped := by
  cases m <;> cases first <;> cases clipped <;>
    simp [Mode.L,Mode.R,Mode.C,Mode.D,Mode.ok,addBoth,extra,Nat.mul_two] <;> omega

/-- The pending and seen rows count distinct prefixes ending in each parity.
A label with several possible attachment gaps is counted only once. -/
theorem scan_correct (s e : Bool) (xs : List Run) (r : Bool) :
    Counts (Side true false xs r) (get (scan s e xs).pending r) ∧
    Counts (AtGap s e xs r) (get (scan s e xs).seen r) := by
  induction xs generalizing e r with
  | nil =>
    constructor
    · have ha : get (scan s e []).pending r = (if !r then 1 else 0) := by
        cases r <;> rfl
      rw [ha]
      refine replace (enable (singleton ([] : Word)) (!r)) ?_
      simp [Side]
    · have he : get (scan s e []).seen r = (if !(s || e) && !r then 1 else 0) := by
        cases s <;> cases e <;> cases r <;> rfl
      rw [he]
      refine replace (enable (singleton ([] : Word)) (!(s || e) && !r)) ?_
      simp [at_nil, and_assoc]
  | cons x xs ih =>
    simp only [scan,step,get_row]
    constructor
    · let A := (scan s false xs).pending
      have hh := next (F := fun p b w =>
          (mode x p r).ok true b = true ∧ Side true false xs p w)
        (n := fun p b => if (mode x p r).ok true b then get A p else 0)
        (fun p b => enable (ih false p).1 ((mode x p r).ok true b))
      simp only [left_arith] at hh
      refine replace hh ?_
      rintro (_ | ⟨⟨p,b⟩,w⟩) <;> rfl
    · let a := scan s false xs
      let first := s && xs.isEmpty
      have hh := next (F := fun p b w =>
          ((mode x p r).ok false b = true ∧ AtGap s false xs p w) ∨
          (e = false ∧ (mode x p r).ok true b = true ∧ Side true false xs p w))
        (n := fun p b => (if (mode x p r).ok false b then get a.seen p else 0) +
          if extra (mode x p r) first e b then get a.pending p else 0)
        (fun p b => local_count (ih false p).1 (ih false p).2
          (mode x p r) first e b (prev_gap s xs p))
      simp only [seen_arith] at hh
      exact replace hh fun w => (at_cons s e x xs r w).symm

/-- Both exterior gaps absent and just one run. On admissible input this
means a fully marked line with a shorter neighbor and at least three marks.
Only the default label occurs and its attachment is internal. -/
def noGap (skipFirst skipLast : Bool) (lengths : List Nat) : Bool :=
  skipFirst && skipLast && lengths.length == 1

/-- The abstract specification uses the component bits only. The interior
case with no gaps uses one word. In every other case orientation tests must
hold for some split of the runs, with initial parity zero and final parity one. -/
def Feasible (shorter skipFirst skipLast : Bool) (lengths : List Nat) (w : Word) : Prop :=
  if noGap skipFirst skipLast lengths then w = [(false,false)]
  else AtGap skipFirst skipLast (runs shorter lengths) true w

/-- The arithmetic recurrence, with the rightmost output in the seen row. -/
def count (shorter skipFirst skipLast : Bool) (lengths : List Nat) : Nat :=
  if noGap skipFirst skipLast lengths then 1
  else (scan skipFirst skipLast (runs shorter lengths)).seen.2

/-- Exact number of feasible, distinct parity and test words for any run data. -/
theorem count_correct (shorter skipFirst skipLast : Bool) (lengths : List Nat) :
    Counts (Feasible shorter skipFirst skipLast lengths)
      (count shorter skipFirst skipLast lengths) := by
  unfold Feasible count
  split
  · exact singleton _
  · exact (scan_correct skipFirst skipLast (runs shorter lengths) true).2

-- On D_{-1} in side 8, the second pattern touches the right endpoint.
example : count true true false [1,2] = 3 := by decide
example : count true true true [1,2] = 2 := by decide
-- Both 12 by 12 examples have three singleton runs touching both ends.
example : count true true true [1,1,1] = 5 := by decide
example : count true true true [3] = 1 := by decide
-- On the longer-neighbor side, a run of three is connected.
example : count false false false [3] = 1 := by decide

end A403080.Reach.RunCount
