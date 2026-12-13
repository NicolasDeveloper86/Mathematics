import SwitchData

/-!
Translate between the two ordered lists of sources in an actual placement
and a Boolean direction for each prescribed position. The extra attachment
is read from the placement, independent of its slot in the target list.
-/
namespace A403080.Switch

def directions (xs us : List Nat) : List Bool :=
  xs.map (fun t => decide (t ∈ us))

def observe (xs : List Nat) (p : Placement) : Route :=
  (directions xs p.1.1, p.2.1.2)

theorem pick_routing (xs : List Nat) (bs : List Bool) (h : bs.length = xs.length) :
    Routing xs (pick xs bs) (pick xs (bs.map Bool.not)) := by
  induction xs generalizing bs with
  | nil =>
    cases bs with
    | nil => exact .nil
    | cons => simp at h
  | cons x xs ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have ht := ih bs (by simpa using h)
      cases b
      · exact .sendRight x ht
      · exact .sendLeft x ht

private theorem dirs_cons {x : Nat} {xs : List Nat} (hx : x ∉ xs) (us : List Nat) :
    directions (x::xs) (x::us) = true :: directions xs us := by
  simp only [directions, List.map_cons, List.mem_cons]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hne : i ≠ x := fun he => hx (he ▸ hi)
  simp [hne]

theorem directions_pick {xs : List Nat} {bs : List Bool} (hn : xs.Nodup)
    (hl : bs.length = xs.length) : directions xs (pick xs bs) = bs := by
  induction xs generalizing bs with
  | nil => cases bs <;> simp_all [directions]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have he : bs.length = xs.length := by simpa using hl
      have hh := ih ht he
      cases b
      · have hsub : (pick xs bs).Sublist xs :=
          (allSplits_sound (allSplits_iff.mpr (pick_routing xs bs he))).1
        have hx' : x ∉ pick xs bs := fun h => hx (hsub.subset h)
        simp [pick, directions, hx'] at hh ⊢
        exact hh
      · change directions (x::xs) (x::pick xs bs) = _
        rw [dirs_cons hx, hh]

theorem routing_pick {xs us vs : List Nat} (hr : Routing xs us vs) (hn : xs.Nodup) :
    pick xs (directions xs us) = us ∧ pick xs ((directions xs us).map Bool.not) = vs := by
  induction hr with
  | nil => exact ⟨rfl, rfl⟩
  | @sendLeft xs us vs x h ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    obtain ⟨hl, hh⟩ := ih ht
    rw [dirs_cons hx]
    simp [pick, hl, hh]
  | @sendRight xs us vs x h ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    obtain ⟨hl, hh⟩ := ih ht
    have hsub : us.Sublist xs := (allSplits_sound (allSplits_iff.mpr h)).1
    have hx' : x ∉ us := fun he => hx (hsub.subset he)
    have he : directions (x :: xs) us = false :: directions xs us := by
      simp [directions, hx']
    rw [he]
    simp [pick, hl, hh]

theorem routing_determined {xs us vs ws : List Nat} (hn : xs.Nodup)
    (h : Routing xs us vs) (k : Routing xs us ws) : vs = ws :=
  (routing_pick h hn).2.symm.trans (routing_pick k hn).2

/-- Exactly one filling on the even line without a far-side attachment. -/
theorem inactive_filling {r : Nat} {l : Bool} {us : List Nat}
    (hb : InBounds r 0 us) (he : us.length % 2 = 0) :
    ∃ vs, ∀ ws, (Linked l us ws ∧ Cover 0 (lineSize r l) ws) ↔ ws = vs := by
  have hlen := (inactiveRoutes_length r l us hb).trans (evenCount_eq r l us hb he)
  obtain ⟨vs, hv⟩ := List.length_eq_one_iff.mp hlen
  refine ⟨vs, fun ws => ?_⟩
  rw [← mem_inactiveRoutes r l us ws hb he, hv]
  simp

theorem legal_parities {r : Nat} {l : Bool} {xs : List Nat} {p : Placement}
    (hodd : xs.length % 2 = 1) (h : Legal r l xs p) :
    p.1.1.length % 2 = 1 ∧ p.1.2.length % 2 = 0 := by
  have hsum : p.1.1.length + p.1.2.length = xs.length :=
    (allSplits_sound (allSplits_iff.mpr h.1)).2.2
  have he : p.1.2.length % 2 = 0 := by
    rw [h.2.2.2.1.length_eq]
    have hw := cover_parity h.2.2.2.2
    cases l <;> simp [lineSize] at hw <;> omega
  exact ⟨by omega, he⟩

end A403080.Switch
