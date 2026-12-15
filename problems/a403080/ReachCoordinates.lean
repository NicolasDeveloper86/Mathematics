import ReachCounts

/-!
The prefix coordinate system is equivalent to local placements in the
grid proof. Prefixes are indexed by positions along X, including unmarked
positions and the constant tail after the final position. This also gives
the no-single-hole hypothesis required by the upper bound on short moves.
-/
namespace A403080.Reach
open Switch

variable {n i h : Nat} {xs : List Nat}

theorem pat_odd (p : Pattern n i h xs) : xs.length % 2 = 1 := by
  rw [p.len]
  omega

theorem pat_cover (p : Pattern n i h xs) : Cover 0 (width n (2*i+1)) xs :=
  (admissible_iff (by have := p.index; rw [odd_width p.index]; omega) (pat_odd p)).mp
    p.valid

theorem pat_bounds (p : Pattern n i h xs) : InBounds (rankAt n i) 0 xs := by
  have hc := pat_cover p
  rw [odd_width p.index] at hc
  exact (cover_odd_marks hc p.len).1

private theorem dimensions (hi : i < 2*n) :
    let N := lineSize (rankAt n i) (grows n i)
    2 ≤ N ∧ N % 2 = 0 ∧ N-1+2*(if grows n i then 0 else 1) = width n (2*i+1) := by
  have hmid := midAt_cases hi
  rw [odd_width hi]
  change _ ∧ _ ∧ _ = 2 * rankAt n i - 1
  simp only [lineSize, grows, decide_eq_true_eq]
  split <;> omega

def spec (p : Pattern n i h xs) : Spec where
  N := lineSize (rankAt n i) (grows n i)
  d := if grows n i then 0 else 1
  mark t := t ∈ xs
  bit := by split <;> omega
  size := (dimensions p.index).1
  even := (dimensions p.index).2.1
  bounds t ht := by
    rw [(dimensions p.index).2.2]
    obtain ⟨_, _, _, _, he, _⟩ := (pat_cover p).tiling
    exact he.mark_bounds ht

theorem spec_len (p : Pattern n i h xs) : Len (spec p) = width n (2*i+1) :=
  (dimensions p.index).2.2

theorem spec_noHole (p : Pattern n i h xs) : NoHole (spec p) := by
  intro t ht hu hn
  rw [spec_len p] at hu
  obtain ⟨_, _, _, _, he, _⟩ := (pat_cover p).tiling
  exact no_hole he ht hu hn

abbrev Local (_p : Pattern n i h xs) := {z : Placement // Legal (rankAt n i) (grows n i) xs z}

private theorem cnt_before (us : List Nat) (l : Bool) {y : Nat} (hy : 1 ≤ y) :
    (us.filter (fun t => decide (start l t < y))).length =
      cnt us (y + (if l then 0 else 1) - 1) := by
  apply congrArg List.length
  apply List.filter_congr
  intro t _
  apply decide_eq_decide.mpr
  unfold start
  split <;> omega

private theorem count_one {us : List Nat} (hn : us.Nodup) {t : Nat} (ht : t ∈ us) :
    us.count t = 1 := by
  induction us with
  | nil => contradiction
  | cons x us ih =>
    obtain ⟨hx,hu⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp ht with rfl | hm
    · simp [List.count_eq_zero_of_not_mem hx]
    · have he : x ≠ t := fun h => hx (h ▸ hm)
      simp [he, ih hu hm]

private theorem sources (p : Pattern n i h xs) (z : Local p) : z.val.1.1.Sublist xs :=
  (allSplits_sound (allSplits_iff.mpr z.property.1)).1

def state (p : Pattern n i h xs) (z : Local p) : State (spec p) where
  s t := cnt z.val.1.1 t % 2
  y := z.val.2.1.2
  bit t := by omega
  zero := by
    have hm : 0 ∉ z.val.1.1 := by
      intro hu
      have := ((spec p).bounds 0 ((sources p z).subset hu)).1
      omega
    rw [cnt_zero, List.count_eq_zero_of_not_mem hm]
  last t ht := by
    have hu : ∀ x ∈ z.val.1.1, x ≤ t := fun x hx =>
      Nat.le_trans ((spec p).bounds x ((sources p z).subset hx)).2 ht
    rw [cnt_full hu]
    exact (legal_parities (pat_odd p) z.property).1
  same t ht := by
    by_cases he : t = 0
    · subst t
      rfl
    have hm : t ∉ z.val.1.1 := fun hv => ht ((sources p z).subset hv)
    rw [cnt_prev z.val.1.1 (show 0 < t by omega), List.count_eq_zero_of_not_mem hm,
      Nat.add_zero]
  valid := by
    have hu := (legal_parities (pat_odd p) z.property).1
    have hb := (pat_bounds p).sublist (sources p z)
    obtain ⟨hl,hr,ha⟩ := (active_iff _ _ _ _ hb hu).mp
      ⟨z.val.2.1.1,z.property.2.1,z.property.2.2.1⟩
    have hc := cnt_before z.val.1.1 (grows n i) hl
    unfold start at hc
    rw [hc] at ha
    refine ⟨hl,hr,?_⟩
    change (z.val.2.1.2 + cnt z.val.1.1 (z.val.2.1.2 +
      (if grows n i then 0 else 1) - 1) % 2) % 2 = 1
    omega

theorem state_toE (p : Pattern n i h xs) (z : Local p) (t : Nat) :
    ToE (state p z) t ↔ t ∈ z.val.1.1 := by
  change cnt z.val.1.1 (t-1) % 2 ≠ cnt z.val.1.1 t % 2 ↔ t ∈ z.val.1.1
  by_cases ht : t = 0
  · subst t
    have hm : 0 ∉ z.val.1.1 := by
      intro hu
      have := ((spec p).bounds 0 ((sources p z).subset hu)).1
      omega
    simp [hm]
  rw [cnt_prev z.val.1.1 (show 0 < t by omega)]
  by_cases hm : t ∈ z.val.1.1
  · rw [count_one ((pat_bounds p).nodup.sublist (sources p z)) hm]
    exact ⟨fun _ => hm, fun _ => by omega⟩
  · simp [hm, List.count_eq_zero_of_not_mem hm]

theorem state_inj (p : Pattern n i h xs) {a b : Local p} :
    state p a = state p b → a = b := by
  intro he
  have hdir (t : Nat) : t ∈ a.val.1.1 ↔ t ∈ b.val.1.1 := by
    rw [← state_toE p a t, ← state_toE p b t, he]
  have ho : observe xs a.val = observe xs b.val := by
    refine Prod.ext ?_ (congrArg State.y he)
    exact List.map_congr_left (fun t _ => decide_eq_decide.mpr (hdir t))
  have f := placement_chart _ (grows n i) _ (pat_bounds p) (pat_odd p)
  obtain ⟨z,hz,heq⟩ := f.realize _ b.property
  exact Subtype.ext (f.data_eq _ _ z a.property b.property hz (ho.trans heq) heq)

private theorem pick_filter (ys : List Nat) (f : Nat → Bool) :
    pick ys (ys.map f) = ys.filter f := by
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    cases he : f x <;> simp [pick, he, ih]

private theorem recover_counts (p : Pattern n i h xs) (a : State (spec p))
    (us : List Nat) (hs : us.Sublist xs) (hu : ∀ t, t ∈ us ↔ ToE a t) :
    ∀ t, cnt us t % 2 = a.s t := by
  intro t
  induction t with
  | zero =>
    have hz : 0 ∉ us := by
      intro ht
      have := ((spec p).bounds 0 (hs.subset ht)).1
      omega
    rw [cnt_zero, List.count_eq_zero_of_not_mem hz, a.zero]
  | succ t ih =>
    rw [cnt_step]
    have hb := a.bit (t+1)
    by_cases ht : t+1 ∈ us
    · have hdiff := (hu (t+1)).mp ht
      unfold ToE at hdiff
      rw [Nat.add_sub_cancel] at hdiff
      rw [count_one ((pat_bounds p).nodup.sublist hs) ht]
      omega
    · have heq : a.s t = a.s (t+1) := by
        apply Classical.byContradiction
        intro hn
        exact ht ((hu (t+1)).mpr hn)
      rw [List.count_eq_zero_of_not_mem ht, Nat.add_zero, ih, heq]

/-- Decode every legal parity profile into an actual placement, including
its targets on the inactive neighbor and the far attachment. -/
theorem state_onto (p : Pattern n i h xs) (a : State (spec p)) :
    ∃ z : Local p, state p z = a := by
  let f := fun t => decide (a.s (t-1) ≠ a.s t)
  let bs := xs.map f
  let us := pick xs bs
  have hs : us.Sublist xs := by
    change (pick xs (xs.map f)).Sublist xs
    rw [pick_filter]
    exact List.filter_sublist
  have hu (t : Nat) : t ∈ us ↔ ToE a t := by
    change t ∈ pick xs (xs.map f) ↔ _
    rw [pick_filter, List.mem_filter]
    have hi : f t = true ↔ ToE a t := by simp [f, ToE]
    rw [hi]
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    apply Classical.byContradiction
    exact fun hn => h (a.same t hn)
  have hc := recover_counts p a us hs hu
  have hod : us.length % 2 = 1 := by
    have ht := hc (Len (spec p))
    have hb : ∀ x ∈ us, x ≤ Len (spec p) := fun x hx =>
      ((spec p).bounds x (hs.subset hx)).2
    rw [cnt_full hb, a.last (Len (spec p)) (Nat.le_refl _)] at ht
    exact ht
  have hg : Good (rankAt n i) (grows n i) xs (bs,a.y) := by
    refine ⟨List.length_map _, hod, a.valid.1, a.valid.2.1, ?_⟩
    change (a.y + (us.filter (fun t => decide (start (grows n i) t < a.y))).length) % 2 = 1
    rw [cnt_before _ _ a.valid.1]
    change (a.y + cnt us (a.y+(spec p).d-1)) % 2 = 1
    have hv := a.valid.2.2
    have hi := hc (a.y+(spec p).d-1)
    omega
  have chart := placement_chart _ (grows n i) _ (pat_bounds p) (pat_odd p)
  obtain ⟨z,hz,he⟩ := chart.read _ hg
  have hbs : directions xs z.1.1 = bs := congrArg Prod.fst he
  have hus : z.1.1 = us :=
    (routing_pick hz.1 (pat_bounds p).nodup).1.symm.trans (congrArg (pick xs) hbs)
  refine ⟨⟨z,hz⟩, State.ext ?_ (congrArg Prod.snd he)⟩
  funext t
  change cnt z.1.1 t % 2 = a.s t
  rw [hus, hc]

end A403080.Reach
