import ReachMatch
import ReachSupport
import ReachNormal
import ReachLower
import ReachUpper

/-! Transport short paths between the original grid and the coordinates.
Each vertex of the path is a full matching with the same prescription.
-/
namespace A403080.Reach
open Switch

variable {n i h : Nat} {xs : List Nat} (p : Pattern n i h xs)

abbrev Eligible (n i : Nat) (xs : List Nat) := {b : Board n // b.PrescribedMarks i xs}

def Reachable (a b : Eligible n i xs) : Prop :=
  Path (fun u v : Eligible n i xs => Flip u.val v.val) a b

include p in
private theorem read_ok (a : Eligible n i xs) :
    Legal (rankAt n i) (grows n i) xs (a.val.extract i) ∧
    ∃ r : Rest n i, a.val.Reads i r.val := by
  obtain ⟨z,hz,he,hr⟩ :=
    (prescribed_corresponds i xs p.index (pat_cover p)).read a.val a.property
  rw [he]
  exact ⟨hz.2.2.1,⟨⟨z.2,hz.2.2.2⟩,hr⟩⟩

def part (a : Eligible n i xs) : Local p := ⟨a.val.extract i,(read_ok p a).1⟩
def profile (a : Eligible n i xs) : State (spec p) := state p (part p a)

/-- These are counts of marked sources on the active side, read directly
from the crossing edges of the input matching. -/
theorem profile_eq (a : Eligible n i xs) :
    (profile p a).s = (fun t => cnt (a.val.extract i).1.1 t % 2) ∧
    (profile p a).y = (a.val.extract i).2.1.2 := ⟨rfl,rfl⟩

private theorem realize (s : State (spec p)) (r : Rest n i) :
    ∃ a : Eligible n i xs, profile p a = s ∧ a.val.Reads i r.val := by
  obtain ⟨z,hz⟩ := state_onto p s
  obtain ⟨b,hb,he,hr⟩ :=
    (prescribed_corresponds i xs p.index (pat_cover p)).realize (z.val,r.val)
      ⟨p.index,pat_cover p,z.property,r.property⟩
  have h : part p ⟨b,hb⟩ = z := Subtype.ext he
  exact ⟨⟨b,hb⟩,(congrArg (state p) h).trans hz,hr⟩

private theorem unique {a b : Eligible n i xs} {r : Rest n i}
    (ha : a.val.Reads i r.val) (hb : b.val.Reads i r.val)
    (he : profile p a = profile p b) : a = b := by
  apply Subtype.ext
  exact a.val.determined b.val a.property.2 b.property.2 ha hb
    (fun _ => congrArg Subtype.val (state_inj p he))

private theorem special (a b : Eligible n i xs) (t : Token) :
    used i xs a.val b.val (.inl t) ↔ Diff (growth n i) (profile p a) (profile p b) t :=
  local_diff p (part p a) (part p b) a.property b.property rfl rfl t

include p in
private theorem ordinary {a b : Eligible n i xs} {r s : Rest n i}
    (ha : a.val.Reads i r.val) (hb : b.val.Reads i s.val) (k : Nat) (t : Token) :
    used i xs a.val b.val (.inr (k,t)) ↔ RestDiff r s k t :=
  and_congr_right fun hk => and_congr_right fun hn =>
    other_edges hk hn p.index a.property b.property (rest_legal r hk hn)
      (rest_legal s hk hn) (ha k hk hn) (hb k hk hn) t

def Indexed (n i : Nat) (xs : List Nat) : Prop :=
  ∀ a b : Eligible n i xs, Small (changed (present a.val) (present b.val)) ↔
    Small (used i xs a.val b.val)

variable (idx : Indexed n i xs)
include idx

private theorem one {a b : Eligible n i xs} (hstep : Small (used i xs a.val b.val)) :
    Reachable a b := by
  by_cases he : a.val = b.val
  · have hx : a = b := Subtype.ext he
    subst b
    exact .refl _
  · exact .step ⟨he,(idx a b).mpr hstep⟩

private theorem lift_special {r : Rest n i} {s z : State (spec p)}
    (path : Path Lower s z) {a b : Eligible n i xs} (ha : a.val.Reads i r.val)
    (hb : b.val.Reads i r.val) (hs : profile p a = s) (hz : profile p b = z) :
    Reachable a b := by
  induction path generalizing a b with
  | refl =>
    have he := unique p (r:=r) ha hb (hs.trans hz.symm)
    subst b
    exact .refl _
  | step h =>
    rw [← hs, ← hz] at h
    have hg : growth n i ≤ 1 := by unfold growth; split <;> omega
    obtain ⟨l,hl,he⟩ := lower_short hg h
    apply one idx
    refine ⟨l.map Sum.inl, by simpa using hl, ?_⟩
    rintro (t|⟨k,t⟩) ht
    · exact List.mem_map_of_mem (he t ((special p a b t).mp ht))
    · exact (restDiff_refl r k t ((ordinary p (r:=r) (s:=r) ha hb k t).mp ht)).elim
  | symm _ ih => exact (ih hb ha hz hs).symm
  | @trans x y z _ _ ih ih' =>
    obtain ⟨c,hy,hc⟩ := realize p y r
    exact (ih ha hc hs hy).trans (ih' hc hb hy hz)

private theorem lift_rest {r s : Rest n i} (path : Path RestStep r s)
    {a b : Eligible n i xs} (ha : a.val.Reads i r.val) (hb : b.val.Reads i s.val)
    (hs : profile p a = profile p b) : Reachable a b := by
  induction path generalizing a b with
  | refl r =>
    have he := unique p (r:=r) ha hb hs
    subst b
    exact .refl _
  | step h =>
    obtain ⟨l,hl,he⟩ := h
    apply one idx
    refine ⟨l.map Sum.inr, by simpa using hl, ?_⟩
    rintro (t|⟨k,t⟩) ht
    · have ht' := (special p a b t).mp ht
      rw [hs] at ht'
      cases t <;> simp [Diff,CrossDiff] at ht'
    · exact List.mem_map_of_mem (he _ _ ((ordinary p ha hb k t).mp ht))
  | symm _ ih => exact (ih hb ha hs.symm).symm
  | @trans r t s _ _ ih ih' =>
    obtain ⟨c,hy,hc⟩ := realize p (profile p a) t
    exact (ih ha hc hy.symm).trans (ih' hc hb (hy.trans hs))

theorem lift_iff (a b : Eligible n i xs) :
    Reachable a b ↔ SameLabel (profile p a) (profile p b) := by
  constructor
  · intro path
    induction path with
    | refl => exact sameLabel_refl _
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | @step a b he =>
      obtain ⟨l,hl,hc⟩ := (idx a b).mp he.2
      have hshort : Short (growth n i) (profile p a) (profile p b) := by
        refine ⟨l.map tok, by simpa using hl, ?_⟩
        intro t ht
        exact List.mem_map_of_mem (f:=tok) (hc (.inl t) ((special p a b t).mpr ht))
      have hg : growth n i ≤ 1 := by unfold growth; split <;> omega
      exact upper_label (short_upper hg (spec_noHole p) hshort)
        (short_upper hg (spec_noHole p) hshort.symm)
  · intro he
    obtain ⟨r,ha⟩ := (read_ok p a).2
    obtain ⟨s,hb⟩ := (read_ok p b).2
    obtain ⟨c,hy,hc⟩ := realize p (profile p b) r
    exact (lift_special p idx (r:=r) (lower_path he) ha hc rfl hy).trans
      (lift_rest p idx (rest_connected r s) hc hb hy)

end A403080.Reach
