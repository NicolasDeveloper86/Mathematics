import SwitchRoutes
import SwitchGeometry

/-!
The two source lists, their targets and the additional attachment can
all be recovered from just the directions and the attachment position.
-/
namespace A403080.Switch

theorem placement_chart (r : Nat) (l : Bool) (xs : List Nat)
    (hb : InBounds r 0 xs) (ho : xs.length % 2 = 1) :
    Corresponds (Legal r l xs) (Good r l xs) (fun p z => observe xs p = z) := by
  constructor
  · intro p hp
    have hu := (legal_parities ho hp).1
    have hbu := hb.sublist (allSplits_sound (allSplits_iff.mpr hp.1)).1
    have ha := (active_iff r l p.1.1 p.2.1.2 hbu hu).mp
      ⟨p.2.1.1, hp.2.1, hp.2.2.1⟩
    refine ⟨observe xs p, ?_, rfl⟩
    change (directions xs p.1.1).length = xs.length ∧
      (pick xs (directions xs p.1.1)).length % 2 = 1 ∧
      Valid r l (pick xs (directions xs p.1.1)) p.2.1.2
    rw [(routing_pick hp.1 hb.nodup).1]
    exact ⟨List.length_map _, hu, ha⟩
  · intro z hz
    let us := pick xs z.1
    let vs := pick xs (z.1.map Bool.not)
    have hr : Routing xs us vs := pick_routing xs z.1 hz.1
    have hs := allSplits_sound (allSplits_iff.mpr hr)
    have hsum : us.length + vs.length = xs.length := hs.2.2
    have hu : us.length % 2 = 1 := hz.2.1
    have hv : vs.length % 2 = 0 := by omega
    obtain ⟨av, ha⟩ := (active_iff r l us z.2 (hb.sublist hs.1) hu).mpr hz.2.2
    obtain ⟨iv, hi⟩ := inactive_filling (l := !l) (hb.sublist hs.2.1) hv
    exact ⟨((us,vs),((av,z.2),iv)), ⟨hr,ha.1,ha.2,(hi iv).mpr rfl⟩,
      Prod.ext (directions_pick hb.nodup hz.1) rfl⟩
  · intro _ _ _ _ _ _ h k
    exact h.symm.trans k
  · rintro ⟨⟨us,vs⟩,⟨⟨av,y⟩,iv⟩⟩ ⟨⟨us',vs'⟩,⟨⟨av',y'⟩,iv'⟩⟩ z hp hq _ h k
    have hd : directions xs us = directions xs us' := congrArg Prod.fst (h.trans k.symm)
    have hy : y = y' := congrArg Prod.snd (h.trans k.symm)
    have he : us = us' := (routing_pick hp.1 hb.nodup).1.symm.trans
      ((congrArg (pick xs) hd).trans (routing_pick hq.1 hb.nodup).1)
    subst us' y'
    have hf : vs = vs' := routing_determined hb.nodup hp.1 hq.1
    subst vs'
    have hs := allSplits_sound (allSplits_iff.mpr hp.1)
    obtain ⟨hu,hv⟩ := legal_parities ho hp
    have ha := active_unique r l us y (hb.sublist hs.1) hu av av'
      ⟨hp.2.1,hp.2.2.1⟩ ⟨hq.2.1,hq.2.2.1⟩
    obtain ⟨_, hi⟩ := inactive_filling (l := !l) (hb.sublist hs.2.1) hv
    have hi' := ((hi iv).mp hp.2.2.2).trans ((hi iv').mp hq.2.2.2).symm
    rw [ha, hi']

end A403080.Switch
