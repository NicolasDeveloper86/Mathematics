import SwitchData

/-!
The switches on one exceptional line. This file treats the route and attachment
as data and changes just their coordinates. The two parities in Good are the
odd number of active sources and the alternating rank of the extra attachment.
-/
namespace A403080.Switch

def before (l : Bool) (xs : List Nat) (y : Nat) : Nat :=
  (xs.filter (fun t => decide (start l t < y))).length

/-- The unique additional bit making the sum odd. -/
def complete (n : Nat) : Bool := decide (n % 2 = 0)

private theorem complete_spec (n : Nat) : (n + (complete n).toNat) % 2 = 1 := by
  unfold complete
  by_cases h : n % 2 = 0 <;> simp [h] <;> omega

private theorem complete_eq (n : Nat) (b : Bool)
    (h : (n + b.toNat) % 2 = 1) : complete n = b := by
  cases b <;> simp [complete] at * <;> omega

/-- Pair the consecutive integers in (lo,hi]. The first one is lo+1. -/
def mate (lo y : Nat) := if y % 2 = lo % 2 then y-1 else y+1

private theorem mate_props {lo hi y : Nat}
    (hp : lo%2 = hi%2) (ha : lo < y) (hb : y ≤ hi) :
    lo < mate lo y ∧ mate lo y ≤ hi ∧
      y%2 + (mate lo y)%2 = 1 ∧ mate lo (mate lo y) = y := by
  unfold mate
  split <;> split <;> omega

/-- The attachment on the single-mark board is odd until lo, then even. -/
private def BaseOK (w lo y : Nat) : Prop :=
  1 ≤ y ∧ y ≤ w ∧ (if y ≤ lo then y%2 = 1 else y%2 = 0)

/-- n counts active interior marks, f y counts those with start below y.
The endpoints are the only directions left to determine. -/
private def PairOK (w lo hi n : Nat) (f : Nat → Nat) (y : Nat) (a b : Bool) : Prop :=
  1 ≤ y ∧ y ≤ w ∧ (a.toNat + n + b.toNat)%2 = 1 ∧
  (if y ≤ lo then y%2 = 1
   else if hi < y then y%2 = 0
   else (y + f y + a.toNat)%2 = 1)

private def shrink (lo hi y : Nat) (a b : Bool) : Nat × Bool :=
  if y ≤ lo then (y, a)
  else if hi < y then (y, b)
  else if y%2 = 0 then (y, false) else (mate lo y, true)

def expand (lo hi n : Nat) (f : Nat → Nat) (v : Nat) (c : Bool) :
    Bool × Bool × Nat :=
  if v ≤ lo then (c, complete (c.toNat + n), v)
  else if hi < v then (complete (n + c.toNat), c, v)
  else
    let y := if c then mate lo v else v
    let a := complete (y + f y)
    (a, complete (a.toNat + n), y)

private theorem shrink_ok {w lo hi n y : Nat} {f : Nat → Nat} {a b : Bool}
    (hh : hi ≤ w) (hp : lo%2 = hi%2) (good : PairOK w lo hi n f y a b) :
    let k := shrink lo hi y a b
    BaseOK w lo k.1 ∧ expand lo hi n f k.1 k.2 = (a,b,y) := by
  obtain ⟨hy, ht, hs, hz⟩ := good
  have hb := complete_eq _ _ hs
  by_cases h : y ≤ lo
  · rw [ite_eq_left h] at hz
    simp [shrink, h, BaseOK, expand, hy, ht, hz, hb]
  by_cases h' : hi < y
  · rw [ite_eq_right h, ite_eq_left h'] at hz
    have ha := complete_eq (n + b.toNat) a (by omega)
    simp [shrink, h, h', BaseOK, expand, hy, ht, hz, ha]
  rw [ite_eq_right h, ite_eq_right h'] at hz
  have ha := complete_eq _ _ hz
  by_cases even : y%2 = 0
  · simp [shrink, h, h', even, BaseOK, expand, hy, ht, ha, hb]
  obtain ⟨m1, m2, m3, m4⟩ := mate_props hp (by omega : lo < y) (by omega)
  have mh : ¬ mate lo y ≤ lo := by omega
  have mh' : ¬ hi < mate lo y := by omega
  have mp : mate lo y % 2 = 0 := by omega
  have ml : 1 ≤ mate lo y := by omega
  have mu : mate lo y ≤ w := by omega
  simp [shrink, h, h', even, BaseOK, expand, mh, mh', mp, ml, mu, m4, ha, hb]

private theorem expand_ok {w lo hi n v : Nat} {f : Nat → Nat} {c : Bool}
    (hh : hi ≤ w) (hp : lo%2 = hi%2) (good : BaseOK w lo v) :
    let z := expand lo hi n f v c
    PairOK w lo hi n f z.2.2 z.1 z.2.1 ∧ shrink lo hi z.2.2 z.1 z.2.1 = (v,c) := by
  obtain ⟨hv, ht, hz⟩ := good
  by_cases h : v ≤ lo
  · rw [ite_eq_left h] at hz
    simp [expand, h, PairOK, shrink, hv, ht, hz, complete_spec]
  rw [ite_eq_right h] at hz
  by_cases h' : hi < v
  · have ha := complete_spec (n + c.toNat)
    simp [expand, h, h', PairOK, shrink, hv, ht, hz]
    omega
  cases c with
  | false => simp [expand, h, h', PairOK, shrink, hv, ht, hz, complete_spec]
  | true =>
    obtain ⟨m1, m2, m3, m4⟩ := mate_props hp (by omega : lo < v) (by omega)
    have mh : ¬ mate lo v ≤ lo := by omega
    have mh' : ¬ hi < mate lo v := by omega
    have mp : ¬ mate lo v % 2 = 0 := by omega
    have ml : 1 ≤ mate lo v := by omega
    have mu : mate lo v ≤ w := by omega
    simp [expand, h, h', PairOK, shrink, mh, mh', mp, ml, mu, m4, complete_spec]

private theorem pick_end {ts : List Nat} {bs : List Bool}
    (h : bs.length = ts.length) (u : Nat) (b : Bool) :
    pick (ts ++ [u]) (bs ++ [b]) = pick ts bs ++ pick [u] [b] := by
  induction ts generalizing bs with
  | nil =>
    cases bs <;> simp at h ⊢
    rfl
  | cons t ts ih =>
    cases bs with
    | nil => simp at h
    | cons a bs =>
      simp at h
      cases a <;> simp [pick, ih h]

private theorem bounds_between {r x u : Nat} {ts : List Nat}
    (h : InBounds r x (ts ++ [u])) :
    x < u ∧ u < 2*r ∧ ∀ t ∈ ts, x < t ∧ t < u := by
  induction ts generalizing x with
  | nil => exact ⟨h.1, h.2, by simp⟩
  | cons t ts ih =>
    have hxt : x < t := h.1
    obtain ⟨htu, hu, hm⟩ := ih (x := t) h.2
    refine ⟨by omega, hu, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with he | ht
    · omega
    · have := hm v ht
      omega

private theorem pick_mem {ts : List Nat} {bs : List Bool} {t : Nat}
    (h : t ∈ pick ts bs) : t ∈ ts := by
  induction ts generalizing bs with
  | nil => cases bs <;> simp [pick] at h
  | cons x xs ih =>
    cases bs with
    | nil => simp [pick] at h
    | cons b bs =>
      cases b <;> simp [pick] at h
      · exact List.mem_cons_of_mem x (ih h)
      · exact List.mem_cons.mpr (h.imp_right (fun m => ih m))

private theorem single_ok (r : Nat) (l : Bool) (t y : Nat) :
    Good r l [t] ([true], y) ↔ BaseOK (lineSize r l) (start l t) y := by
  by_cases he : start l t < y
  · have hn : ¬ y ≤ start l t := by omega
    simp [Good, BaseOK, pick, he, hn]
    omega
  · simp [Good, BaseOK, pick, he, Nat.le_of_not_lt he]

private theorem good_pair {r x u y : Nat} {l a b : Bool} {ts : List Nat} {bs : List Bool}
    (hb : InBounds r 0 (x :: (ts ++ [u]))) (hl : bs.length = ts.length) :
    Good r l (x :: (ts ++ [u])) (a :: (bs ++ [b]), y) ↔
      PairOK (lineSize r l) (start l x) (start l u) (pick ts bs).length
        (before l (pick ts bs)) y a b := by
  obtain ⟨hx, _, hm⟩ := bounds_between (x := x) (ts := ts) (u := u) hb.2
  have he : start l x ≤ start l u := by unfold start; omega
  have hall (t : Nat) (ht : t ∈ pick ts bs) :
      start l x ≤ start l t ∧ start l t ≤ start l u := by
    have := hm t (pick_mem ht)
    unfold start
    omega
  by_cases ha : y ≤ start l x
  · have hx' : ¬ start l x < y := by omega
    have hu' : ¬ start l u < y := by omega
    have hf : (pick ts bs).filter (fun t => decide (start l t < y)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro t ht
      have := hall t ht
      simp; omega
    cases a <;> cases b <;>
      simp [Good, PairOK, pick, pick_end hl, hl, ha, hx', hu', hf] <;> omega
  have hx' : start l x < y := by omega
  by_cases hu' : start l u < y
  · have hf : (pick ts bs).filter (fun t => decide (start l t < y)) = pick ts bs := by
      apply List.filter_eq_self.mpr
      intro t ht
      have := hall t ht
      simp; omega
    cases a <;> cases b <;>
      simp [Good, PairOK, pick, pick_end hl, hl, ha, hx', hu', hf] <;> omega
  cases a <;> cases b <;>
    simp [Good, PairOK, before, pick, pick_end hl, hl, ha, hx', hu'] <;> omega

/-- Keep the interior directions and append one bit for the endpoint choice or pair. -/
def encode (l : Bool) (xs : List Nat) (z : Route) : Route × List Bool :=
  if xs.length ≤ 1 then (z, []) else
    let q := shrink (start l (xs.headD 0)) (start l (xs.getLastD 0)) z.2
      (z.1.headD false) (z.1.getLastD false)
    (([true], q.1), z.1.tail.dropLast ++ [q.2])

/-- Restore the endpoints and attachment from the single route and its word. -/
def decode (l : Bool) (xs : List Nat) (w : Route × List Bool) : Route :=
  if xs.length ≤ 1 then w.1 else
    let bs := w.2.dropLast
    let mid := pick xs.tail.dropLast bs
    let p := expand (start l (xs.headD 0)) (start l (xs.getLastD 0))
      mid.length (before l mid) w.1.2 (w.2.getLastD false)
    (p.1 :: (bs ++ [p.2.1]), p.2.2)

private theorem encode_pair (x u y : Nat) (l a b : Bool) (ts : List Nat) (bs : List Bool) :
    encode l (x :: (ts ++ [u])) (a :: (bs ++ [b]), y) =
      let q := shrink (start l x) (start l u) y a b
      (([true], q.1), bs ++ [q.2]) := by
  simp only [encode, List.getLastD_cons, List.getLastD_concat]
  simp

theorem decode_pair (x u v : Nat) (l c : Bool) (ts : List Nat) (bs : List Bool) :
    decode l (x :: (ts ++ [u])) (([true], v), bs ++ [c]) =
      let p := expand (start l x) (start l u) (pick ts bs).length
        (before l (pick ts bs)) v c
      (p.1 :: (bs ++ [p.2.1]), p.2.2) := by
  simp only [decode, List.getLastD_cons, List.getLastD_concat]
  simp

private theorem right_end {α : Type} {xs : List α} (ne : xs ≠ []) :
    ∃ ts x, xs = ts ++ [x] := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases he : xs = []
    · exact ⟨[],x, by simp [he]⟩
    obtain ⟨ts,u,rfl⟩ := ih he
    exact ⟨x :: ts,u,rfl⟩

private theorem single_only {r x : Nat} {l : Bool} {z : Route} (hg : Good r l [x] z) :
    z.1 = [true] := by
  obtain ⟨bs,y⟩ := z
  have he : bs.length = 1 := hg.1
  cases bs with
  | nil => contradiction
  | cons b bs =>
    have : bs = [] := by simpa using he
    subst bs
    cases b
    · simp [Good, pick] at hg
    · rfl

private theorem limits {r x u : Nat} {ts : List Nat} (l : Bool)
    (hb : InBounds r 0 (x :: (ts ++ [u])))
    (hf : (x :: (ts ++ [u])).headD 0 % 2 = 1)
    (ht : (x :: (ts ++ [u])).getLastD 0 % 2 = 1) :
    start l u ≤ lineSize r l ∧ (start l x)%2 = (start l u)%2 := by
  have hp : 0 < x := hb.1
  obtain ⟨hx, hu, _⟩ := bounds_between (x := x) (ts := ts) (u := u) hb.2
  simp only [List.headD_cons, List.getLastD_cons, List.getLastD_concat] at hf ht
  cases l <;> simp [start,lineSize] <;> omega

/-- Compressing any valid route gives a valid single route and a word of
length 2h, from which decoding restores the complete original route. -/
theorem encode_ok (r : Nat) (l : Bool) (xs : List Nat) (h : Nat)
    (hb : InBounds r 0 xs) (hl : xs.length = 2*h+1)
    (hf : xs.headD 0 % 2 = 1) (ht : xs.getLastD 0 % 2 = 1)
    (z : Route) (hg : Good r l xs z) :
    (Good r l [xs.headD 0] (encode l xs z).1 ∧ (encode l xs z).2.length = 2*h) ∧
    decode l xs (encode l xs z) = z := by
  cases xs with
  | nil => simp at hl
  | cons x xs =>
    by_cases he : xs = []
    · subst xs
      simp at hl
      simp [encode, decode, hg, hl]
    obtain ⟨ts,u,rfl⟩ := right_end he
    obtain ⟨hh,hp⟩ := limits l hb hf ht
    obtain ⟨as,y⟩ := z
    have hz : as.length = (x :: (ts ++ [u])).length := hg.1
    cases as with
    | nil => simp at hz
    | cons a as =>
      have hn : as ≠ [] := by
        intro eq
        simp [eq] at hz
      obtain ⟨bs,b,rfl⟩ := right_end hn
      simp at hz hl
      have he : bs.length = ts.length := by omega
      obtain ⟨h1,h2⟩ := shrink_ok hh hp ((good_pair hb he).mp hg)
      simp only [encode_pair, decode_pair, h2, List.headD_cons, single_ok, h1]
      simp
      omega

/-- Any word of the indicated length is possible for every valid single
route. Re-encoding a decoded route returns both the route and its word. -/
theorem decode_ok (r : Nat) (l : Bool) (xs : List Nat) (h : Nat)
    (hb : InBounds r 0 xs) (hl : xs.length = 2*h+1)
    (hf : xs.headD 0 % 2 = 1) (ht : xs.getLastD 0 % 2 = 1)
    (w : Route × List Bool) (hg : Good r l [xs.headD 0] w.1 ∧ w.2.length = 2*h) :
    Good r l xs (decode l xs w) ∧ encode l xs (decode l xs w) = w := by
  obtain ⟨⟨as,v⟩,cs⟩ := w
  obtain ⟨ha,hc⟩ := hg
  change cs.length = 2*h at hc
  cases xs with
  | nil => simp at hl
  | cons x xs =>
    change Good r l [x] (as,v) at ha
    by_cases he : xs = []
    · subst xs
      simp at hl
      have : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst cs
      simp [encode, decode, ha]
    obtain ⟨ts,u,rfl⟩ := right_end he
    obtain ⟨hh,hp⟩ := limits l hb hf ht
    simp at hl
    have : as = [true] := single_only ha
    subst as
    have hn : cs ≠ [] := by
      intro eq
      simp [eq] at hc
      omega
    obtain ⟨bs,c,rfl⟩ := right_end hn
    simp at hc
    have he : bs.length = ts.length := by omega
    obtain ⟨h1,h2⟩ := expand_ok (n := (pick ts bs).length) (f := before l (pick ts bs))
      (c := c) hh hp ((single_ok _ _ _ _).mp ha)
    simp only [decode_pair, encode_pair, h2, good_pair hb he, h1]
    exact ⟨trivial, trivial⟩

/-- The explicit bijection on route data, including the identity at h = 0. -/
theorem route_bijection (r : Nat) (l : Bool) (xs : List Nat) (h : Nat)
    (hb : InBounds r 0 xs) (hl : xs.length = 2*h+1)
    (hf : xs.headD 0 % 2 = 1) (ht : xs.getLastD 0 % 2 = 1) :
    Corresponds (Good r l xs)
      (fun w : Route × List Bool => Good r l [xs.headD 0] w.1 ∧ w.2.length = 2*h)
      (fun z w => encode l xs z = w) := by
  have he := encode_ok r l xs h hb hl hf ht
  have hd := decode_ok r l xs h hb hl hf ht
  constructor
  · intro z hg
    exact ⟨encode l xs z, (he z hg).1, rfl⟩
  · intro w hg
    exact ⟨decode l xs w, hd w hg⟩
  · intro z w v _ _ _ hw hv
    exact hw.symm.trans hv
  · intro z t w hz ht _ hzw htw
    exact (he z hz).2.symm.trans
      ((congrArg (decode l xs) (hzw.trans htw.symm)).trans (he t ht).2)

end A403080.Switch
