import SwitchLocality
import SwitchInterior
import SwitchAction
import SwitchCounts

/-!
# Reversible switches on perfect matchings of the even square grid

The hypotheses are those of A403080.uniform_exact. The main theorem
switch_bijection relates actual matching edges to a single-mark matching
and 2h Boolean choices. family_count and scaled_count count these choices
without using the earlier formula for the number of multi-mark boards.
-/
namespace A403080.Switch

/-- The chosen odd line exists and carries an admissible list of 2h+1 marks. -/
structure Pattern (n i h : Nat) (xs : List Nat) : Prop where
  index : i < 2*n
  len : xs.length = 2*h+1
  valid : Admissible (width n (2*i+1)) xs

variable {n i h : Nat} {xs : List Nat}

private theorem Pattern.odd (p : Pattern n i h xs) : xs.length % 2 = 1 := by
  rw [p.len]
  omega

private theorem Pattern.cover (p : Pattern n i h xs) : Cover 0 (width n (2*i+1)) xs :=
  (admissible_iff (by have := p.index; rw [odd_width p.index]; omega) p.odd).mp p.valid

private theorem Pattern.bounds (p : Pattern n i h xs) :
    InBounds (rankAt n i) 0 xs ∧ xs.headD 0 % 2 = 1 ∧ xs.getLastD 0 % 2 = 1 := by
  have hc := p.cover
  rw [odd_width p.index] at hc
  exact cover_odd_marks hc p.len

theorem Pattern.base (p : Pattern n i h xs) : Pattern n i 0 [xs.headD 0] := by
  refine ⟨p.index, rfl, ?_⟩
  have hb : InBounds (rankAt n i) 0 [xs.headD 0] := by
    apply p.bounds.1.sublist
    cases xs with
    | nil => have := p.len; simp at this
    | cons x ts => exact List.Sublist.cons_cons x (List.nil_sublist ts)
  apply (admissible_iff (by have := p.index; rw [odd_width p.index]; omega) rfl).mpr
  rw [odd_width p.index]
  exact (cover_singleton_iff (rankAt_bounds p.index).1).mpr ⟨hb.1,hb.2,p.bounds.2.1⟩

/-- The graph of the actual switch map. Read directions from the edges of
b, use the specific endpoint rule, and copy all other ordinary blocks. -/
def SwitchRel (i : Nat) (xs : List Nat) (b : Board n) (w : Board n × List Bool) : Prop :=
  Via i xs (encode (grows n i) xs) b w

theorem switch_bijection (n i h : Nat) (xs : List Nat) (hi : i < 2*n)
    (hl : xs.length = 2*h+1) (ha : Admissible (width n (2*i+1)) xs) :
    Corresponds (fun b : Board n => b.PrescribedMarks i xs)
      (fun w : Board n × List Bool => w.1.PrescribedMarks i [xs.headD 0] ∧ w.2.length = 2*h)
      (SwitchRel i xs) := by
  have p : Pattern n i h xs := ⟨hi, hl, ha⟩
  obtain ⟨hb,hf,ht⟩ := p.bounds
  exact lift_routes hi p.cover hb p.odd p.base.cover p.base.bounds.1
    (route_bijection _ _ xs h hb hl hf ht)

/-- With no extra marks the baseline is the original matching. -/
theorem singleton_identity (n i t : Nat) (hi : i < 2*n)
    (ha : Admissible (width n (2*i+1)) [t]) (b c : Board n)
    (hb : b.PrescribedMarks i [t]) (hc : c.PrescribedMarks i [t])
    (bs : List Bool) (hr : SwitchRel i [t] b (c,bs)) : c = b ∧ bs = [] := by
  have id : SwitchRel i [t] b (b,[]) := ⟨rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩
  have he : bs = [] := (congrArg (@Prod.snd Route (List Bool)) hr.1).symm
  subst bs
  have e := switch_bijection n i 0 [t] hi rfl ha
  have eq := e.board_eq b (c,[]) (b,[]) hb ⟨hc,rfl⟩ ⟨hb,rfl⟩ hr id
  exact ⟨congrArg Prod.fst eq,rfl⟩

/-- Each individual single-mark board has exactly 4^h preimages when
the bits are forgotten. No count of the single-mark boards is assumed. -/
theorem family_count (n i h : Nat) (xs : List Nat) (hi : i < 2*n)
    (hl : xs.length = 2*h+1) (ha : Admissible (width n (2*i+1)) xs)
    (c : Board n) (hc : c.PrescribedMarks i [xs.headD 0]) :
    Counts (fun b : Board n => b.PrescribedMarks i xs ∧
      ∃ bits, SwitchRel i xs b (c,bits) ∧ bits.length = 2*h) (4^h) :=
  count_fiber (Q := fun b : Board n => b.PrescribedMarks i [xs.headD 0])
    (switch_bijection n i h xs hi hl ha) c hc

theorem scaled_count (n i h : Nat) (xs : List Nat) (hi : i < 2*n)
    (hl : xs.length = 2*h+1) (ha : Admissible (width n (2*i+1)) xs)
    {k : Nat} (single : Counts (fun c : Board n => c.PrescribedMarks i [xs.headD 0]) k) :
    Counts (fun b : Board n => b.PrescribedMarks i xs) (k * 4^h) :=
  count_product (switch_bijection n i h xs hi hl ha) single

/-- Only the single-mark case of the earlier count enters this corollary. -/
theorem switch_count (n i h : Nat) (xs : List Nat) (hi : i < 2*n)
    (hl : xs.length = 2*h+1) (ha : Admissible (width n (2*i+1)) xs) :
    Counts (fun b : Board n => b.PrescribedMarks i xs) (M n / rankAt n i * 4^h) := by
  have p : Pattern n i h xs := ⟨hi, hl, ha⟩
  have single := uniform n i 0 [xs.headD 0] hi rfl p.base.valid
  rw [Nat.pow_zero, Nat.one_mul] at single
  exact scaled_count n i h xs hi hl ha single

abbrev Fixed (n i : Nat) (xs : List Nat) (b : Board n) := b.PrescribedMarks i xs
abbrev Matching (n i : Nat) (xs : List Nat) := {b // Fixed n i xs b}
abbrev Settings (n i h : Nat) (xs : List Nat) :=
  Matching n i [xs.headD 0] × (Fin (2*h) → Bool)

namespace Pattern

variable (p : Pattern n i h xs)

include p in
private theorem cert :
    Corresponds (Fixed n i xs)
      (fun w : Board n × List Bool => Fixed n i [xs.headD 0] w.1 ∧ w.2.length = 2*h)
      (SwitchRel i xs) :=
  switch_bijection n i h xs p.index p.len p.valid

/-- Unique choice at the board level. The route functions encode and
decode themselves compute using only lists, Booleans and natural numbers. -/
noncomputable def pack (x : Matching n i xs) : Settings n i h xs :=
  Action.pack p.cert x

noncomputable def unpack (w : Settings n i h xs) : Matching n i xs :=
  Action.unpack p.cert w

theorem pack_spec (x : Matching n i xs) :
    encode (grows n i) xs (observed i xs x.val) =
      (observed i [xs.headD 0] (p.pack x).1.val, List.ofFn (p.pack x).2) ∧
    SameOutside i x.val (p.pack x).1.val :=
  Action.spec p.cert x

theorem unpack_spec (w : Settings n i h xs) :
    observed i xs (p.unpack w).val =
      decode (grows n i) xs (observed i [xs.headD 0] w.1.val, List.ofFn w.2) ∧
    SameOutside i (p.unpack w).val w.1.val := by
  have hr : SwitchRel i xs (p.unpack w).val (w.1.val, List.ofFn w.2) :=
    Action.unpack_spec p.cert w
  have hg := observed_good p.index p.cover p.bounds.1 p.odd (p.unpack w).property
  have hd := (encode_ok _ _ _ _ p.bounds.1 p.len p.bounds.2.1 p.bounds.2.2 _ hg).2
  exact ⟨hd.symm.trans (congrArg (decode (grows n i) xs) hr.1), hr.2⟩

theorem unpack_pack (x : Matching n i xs) : p.unpack (p.pack x) = x :=
  Action.unpack_pack p.cert x

theorem pack_unpack (w : Settings n i h xs) : p.pack (p.unpack w) = w :=
  Action.pack_unpack p.cert w

/-- Apply any subset of the switches. A true coordinate selects a switch. -/
noncomputable def act (s : Fin (2*h) → Bool) (x : Matching n i xs) : Matching n i xs :=
  Action.act p.cert s x

theorem pack_act (s : Fin (2*h) → Bool) (x : Matching n i xs) :
    p.pack (p.act s x) = ((p.pack x).1, fun j => s j ^^ (p.pack x).2 j) :=
  Action.pack_act p.cert s x

theorem act_outside (s : Fin (2*h) → Bool) (x : Matching n i xs) :
    SameOutside i x.val (p.act s x).val := by
  have hr := (p.pack_spec (p.act s x)).2
  rw [p.pack_act] at hr
  exact (p.pack_spec x).2.trans hr.symm

/-- Only three consecutive cuts and the four lines they touch can change.
This is a statement about individual edges, for every subset of switches. -/
theorem act_local (s : Fin (2*h) → Bool) (x : Matching n i xs) :
    (∀ d, d < firstCut i ∨ firstCut i + 2 < d →
      x.val.across d = (p.act s x).val.across d) ∧
    (∀ d, d < firstCut i ∨ firstCut i + 3 < d →
      x.val.along d = (p.act s x).val.along d) :=
  ⟨outside_across_interval p.index x.property (p.act s x).property (p.act_outside s x),
   outside_along_interval p.index x.property (p.act s x).property (p.act_outside s x)⟩

theorem act_zero (x : Matching n i xs) : p.act (fun _ => false) x = x :=
  Action.act_zero p.cert x

theorem act_xor (s t : Fin (2*h) → Bool) (x : Matching n i xs) :
    p.act s (p.act t x) = p.act (fun j => s j ^^ t j) x :=
  Action.act_xor p.cert s t x

theorem act_free (s : Fin (2*h) → Bool) (x : Matching n i xs) :
    p.act s x = x ↔ s = (fun _ => false) :=
  Action.act_free p.cert s x

theorem orbit_iff (x y : Matching n i xs) :
    (∃ s, p.act s x = y) ↔ (p.pack x).1 = (p.pack y).1 :=
  Action.orbit_iff p.cert x y

noncomputable def flip (j : Fin (2*h)) (x : Matching n i xs) : Matching n i xs :=
  p.act (Action.single j) x

theorem flip_at (j k : Fin (2*h)) (x : Matching n i xs) :
    (p.pack (p.flip j x)).2 k =
      if j = k then !(p.pack x).2 k else (p.pack x).2 k :=
  Action.flip_at p.cert j k x

theorem flip_twice (j : Fin (2*h)) (x : Matching n i xs) :
    p.flip j (p.flip j x) = x :=
  Action.flip_twice p.cert j x

theorem flip_comm (j k : Fin (2*h)) (x : Matching n i xs) :
    p.flip j (p.flip k x) = p.flip k (p.flip j x) :=
  Action.flip_comm p.cert j k x

theorem flip_ne (j : Fin (2*h)) (x : Matching n i xs) : p.flip j x ≠ x :=
  Action.flip_ne p.cert j x

end Pattern
end A403080.Switch
