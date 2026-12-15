import Reachability

/-!
# From counts on the prescribed strip to counts on whole boards

Each strip state admits every ordinary filling once. In contrast, a
component of the strip lifts to just one component of full matchings.
We count components as distinct sets of boards reachable from a board.
-/
namespace A403080.Reach
open Switch

variable {n i h : Nat} {xs : List Nat} (p : Pattern n i h xs)

private theorem connected_profile (a b : Eligible n i xs) :
    Connected a b ↔ SameLabel (profile p a) (profile p b) :=
  (connected_iff a b).trans (same_label p a b)

private theorem realize_profile (s : State (spec p)) {bs : List Block}
    (hr : ordinaryBoard (others n i) bs) :
    ∃ a : Eligible n i xs, profile p a = s ∧ a.val.Reads i bs := by
  obtain ⟨z,hz⟩ := state_onto p s
  obtain ⟨b,hb,he,hu⟩ :=
    (prescribed_corresponds i xs p.index (pat_cover p)).realize (z.val,bs)
      ⟨p.index,pat_cover p,z.property,hr⟩
  have ez : part p ⟨b,hb⟩ = z := Subtype.ext he
  exact ⟨⟨b,hb⟩,(congrArg (state p) ez).trans hz,hu⟩

/-- A fixed local component has the full product of ordinary blocks
above each of its states. -/
theorem lift_component_size (a : Eligible n i xs) {k : Nat}
    (cnt : Counts (fun b : State (spec p) => SameLabel (profile p a) b) k) :
    Counts (fun b : Eligible n i xs => Connected a b)
      (k * ((others n i).map ordinary).prod) := by
  let P := fun z : State (spec p) × List Block =>
    SameLabel (profile p a) z.1 ∧ ordinaryBoard (others n i) z.2
  have prod : Counts P (k * ((others n i).map ordinary).prod) := by
    obtain ⟨ss,hn,hm,hl⟩ := cnt
    refine ⟨combine ss (ordinaryBoards (others n i)),
      combine_nodup hn (ordinaryBoards_nodup _), ?_, ?_⟩
    · intro z
      rw [mem_combine, hm, ordinaryBoards_mem]
    · rw [combine_length, hl, ordinaryBoards_length]
  apply prod.transport (R := fun z b => profile p b = z.1 ∧ b.val.Reads i z.2)
  constructor
  · intro z hz
    obtain ⟨b,he,hr⟩ := realize_profile p z.1 hz.2
    exact ⟨b,(connected_profile p a b).mpr (he.symm ▸ hz.1),he,hr⟩
  · intro b hb
    obtain ⟨bs,hr,hu⟩ :=
      b.val.read_ordinary (i := i) (fun j hj hne => b.property.2 j hj (by omega))
    exact ⟨(profile p b,bs),⟨(connected_profile p a b).mp hb,hr⟩,rfl,hu⟩
  · intro z b c _ _ _ hb hc
    apply Subtype.ext
    exact b.val.determined c.val b.property.2 c.property.2 hb.2 hc.2
      (fun _ => congrArg Subtype.val (state_inj p (hb.1.trans hc.1.symm)))
  · intro z w b hz hw _ hb hc
    exact Prod.ext (hb.1.symm.trans hc.1) (Board.Reads.unique b.val hz.2 hw.2 hb.2 hc.2)

private theorem profile_onto (s : State (spec p)) :
    ∃ a : Eligible n i xs, profile p a = s := by
  obtain ⟨u,hu⟩ := maximum_attained n
  obtain ⟨_,hr,_⟩ := u.read_ordinary (i := i) (fun j hj _ => u.maximum_marks hu j hj)
  obtain ⟨a,he,_⟩ := realize_profile p s hr
  exact ⟨a,he⟩

/-- Counting any complete system of strip representatives counts
distinct connected components of the full prescribed board graph. -/
theorem lift_component_count {R : State (spec p) → Prop} {k : Nat} (cnt : Counts R k)
    (rep : ∀ a : State (spec p), ∃ b, (R b ∧ SameLabel a b) ∧
      ∀ c, (R c ∧ SameLabel a c) → c = b) :
    Counts (fun C : Eligible n i xs → Prop => ∃ a, C = Connected a) k := by
  let fiber := fun s : State (spec p) => fun b : Eligible n i xs => SameLabel s (profile p b)
  have fibers (a : Eligible n i xs) (s : State (spec p)) (ha : SameLabel (profile p a) s) :
      fiber s = Connected a := by
    funext b
    apply propext
    rw [connected_profile p]
    exact ⟨fun h => ha.trans h, fun h => ha.symm.trans h⟩
  apply cnt.transport (R := fun s C => C = fiber s)
  constructor
  · intro s _
    obtain ⟨a,ha⟩ := profile_onto p s
    exact ⟨fiber s,⟨a,fibers a s (by rw [ha]; exact sameLabel_refl s)⟩,rfl⟩
  · rintro C ⟨a,rfl⟩
    obtain ⟨s,⟨hs,ha⟩,_⟩ := rep (profile p a)
    exact ⟨s,hs,(fibers a s ha).symm⟩
  · intro _ _ _ _ _ _ hx hy
    exact hx.trans hy.symm
  · intro s t _ hs ht _ hx hy
    obtain ⟨a,ha⟩ := profile_onto p s
    have hz : fiber s a := by unfold fiber; rw [ha]; exact sameLabel_refl s
    rw [hx.symm.trans hy] at hz
    have hts : SameLabel t s := by simpa only [fiber,ha] using hz
    obtain ⟨u,_,hu⟩ := rep s
    exact (hu s ⟨hs,sameLabel_refl s⟩).trans (hu t ⟨ht,hts.symm⟩).symm

end A403080.Reach
