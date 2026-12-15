import Reachability

/-! The six matchings in flip_examples.html, transcribed into diagonal
coordinates. Each row lists the crossings to the next diagonal and the
starting positions of the pairs along the current diagonal. Row 0 is
the empty boundary. All entries and prescriptions are checked below. -/
namespace A403080.Reach.Examples

private abbrev Rows := List (List (Nat × Nat) × List Nat)

private def cross (r : Rows) (d : Nat) := (r[d]?.getD ([],[])).1
private def diag (r : Rows) (d : Nat) := (r[d]?.getD ([],[])).2

private abbrev Check (n : Nat) (r : Rows) (d : Nat) :=
  (cross r d).Pairwise (fun a b => a.1 < b.1) ∧
  (diag r d).Pairwise (· < ·) ∧
  (∀ p ∈ cross r d, if d < 2*n then p.2 = p.1 ∨ p.2 = p.1+1
                  else p.1 = p.2 ∨ p.1 = p.2+1) ∧
  (∀ t ∈ cutMarks (cross r) d, t ≤ 2*n) ∧
  (∀ t ∈ diag r d, t ≤ 2*n) ∧
  ∀ t : Fin (2*n+2), (cutMarks (cross r) d).count t.val + (diag r d).count t.val +
    (diag r d).count (t.val-1) = if 0 < t.val ∧ t.val ≤ width n d then 1 else 0

private def board (n : Nat) (r : Rows) (len : r.length ≤ 4*n)
    (hc : ∀ d : Fin (4*n+1), Check n r d.val) : Board n := by
  have h (d : Nat) : Check n r d := by
    by_cases hd : d < 4*n+1
    · exact hc ⟨d,hd⟩
    have he : cross r d = [] := by simp [cross, List.getElem?_eq_none (by omega : r.length ≤ d)]
    have hf : cross r (d-1) = [] := by
      simp [cross, List.getElem?_eq_none (by omega : r.length ≤ d-1)]
    have hz : diag r d = [] := by simp [diag, List.getElem?_eq_none (by omega : r.length ≤ d)]
    have hw : width n d = 0 := by unfold width; omega
    simp [Check, cutMarks, he, hf, hz, hw]
    rintro t ht rfl
    exact Nat.lt_irrefl 0 ht
  refine ⟨cross r,diag r,fun d => (h d).1,fun d => (h d).2.1,
    fun d p hp => across_iff.mpr ⟨rfl,(h d).2.2.1 p hp⟩,?_⟩
  intro d t
  obtain ⟨_,_,_,hu,hv,ht⟩ := h d
  by_cases hb : t < 2*n+2
  · exact ht ⟨t,hb⟩
  have hw : ¬ t ≤ width n d := by unfold width; omega
  have hm : t ∉ cutMarks (cross r) d := fun ht => by have := hu t ht; omega
  have ha : t ∉ diag r d := fun ht => by have := hv t ht; omega
  have hs : t-1 ∉ diag r d := fun ht => by have := hv (t-1) ht; omega
  simp [hw, List.count_eq_zero_of_not_mem hm, List.count_eq_zero_of_not_mem ha,
    List.count_eq_zero_of_not_mem hs]

private def eligible {n : Nat} (i : Nat) (xs : List Nat) (b : Board n)
    (h : xs.Pairwise (· < ·) ∧ xs.Perm (cutMarks b.across (2*i+1)) ∧
      ∀ j : Fin (2*n), j.val ≠ i → (cutMarks b.across (2*j.val+1)).length = 1) :
    Eligible n i xs := by
  refine ⟨b, b.marks_eq_of_perm _ h.1 h.2.1,?_⟩
  intro j hj hne
  rw [(b.marks_perm _).length_eq]
  exact h.2.2 ⟨j,hj⟩ hne

private theorem positions {w : Nat} {xs : List Nat}
    (h : xs.Pairwise (· < ·) ∧ ∀ j : Fin xs.length,
      1 ≤ xs[j.val] ∧ xs[j.val] ≤ w ∧ xs[j.val]%2 = (j.val+1)%2) :
    Admissible w xs := ⟨h.1,fun j hj => h.2 ⟨j,hj⟩⟩

def start6 := eligible 2 [1,2,3] (board 3
  [([],[]),([(1,1)],[]),([(2,3)],[]),([],[1]),
   ([(1,1),(2,3)],[3]),([(2,2)],[4]),([(1,1)],[3,5]),([],[2,4]),
   ([],[1,3]),([(1,1)],[2]),([(2,1)],[]),([],[])]
  (by decide) (by decide +kernel)) (by decide +kernel)

def step6a := eligible 2 [1,2,3] (board 3
  [([],[]),([(1,1)],[]),([(2,3)],[]),([],[1]),
   ([(1,1),(2,2)],[3]),([(3,4)],[4]),([(1,1)],[2,5]),([],[2,4]),
   ([],[1,3]),([(1,1)],[2]),([(2,1)],[]),([],[])]
  (by decide) (by decide +kernel)) (by decide +kernel)

def step6b := eligible 2 [1,2,3] (board 3
  [([],[]),([(1,1)],[]),([(2,3)],[]),([],[1]),
   ([(1,1),(2,2)],[3]),([(3,4)],[4]),([(3,3)],[1,5]),([],[1,4]),
   ([],[1,3]),([(1,1)],[2]),([(2,1)],[]),([],[])]
  (by decide) (by decide +kernel)) (by decide +kernel)

def goal6 := eligible 2 [1,2,3] (board 3
  [([],[]),([(1,1)],[]),([(2,3)],[]),([],[1]),
   ([(1,1),(2,3)],[3]),([(2,3)],[4]),([(4,3)],[1,5]),([],[1,4]),
   ([],[1,3]),([(1,1)],[2]),([(2,1)],[]),([],[])]
  (by decide) (by decide +kernel)) (by decide +kernel)

def start8 := eligible 3 [1,4,5] (board 4
  [([],[]),([(1,1)],[]),([(2,3)],[]),([],[1]),
   ([],[1,3]),([(5,6)],[1,3]),([(5,5)],[1,3]),([(1,1),(4,4)],[2,6]),
   ([],[2,5,7]),([(1,1)],[2,4,6]),([(2,1)],[3,5]),([],[2,4]),
   ([],[1,3]),([(1,1)],[2]),([(2,1)],[]),([],[])]
  (by decide) (by decide +kernel)) (by decide +kernel)

def goal8 := eligible 3 [1,4,5] (board 4
  [([],[]),([(1,1)],[]),([(2,3)],[]),([],[1]),
   ([],[1,3]),([(5,6)],[1,3]),([(3,4)],[1,4]),([(1,1),(5,6)],[2,6]),
   ([],[2,4,7]),([(1,1)],[2,4,6]),([(2,1)],[3,5]),([],[2,4]),
   ([],[1,3]),([(1,1)],[2]),([(2,1)],[]),([],[])]
  (by decide) (by decide +kernel)) (by decide +kernel)

/- The detour in the viewer has three concrete steps. Check their edge
differences independently of the reachability criterion. -/
private def edges {n : Nat} (a : Board n) : List Edge :=
  (List.range (4*n)).flatMap fun d =>
    (a.across d).map (fun z => .inl (d,z)) ++ (a.along d).map (fun t => .inr (d,t))

private theorem mem_edges {n : Nat} (a : Board n) (e : Edge) :
    e ∈ edges a ↔ present a e := by
  rw [edges,List.mem_flatMap]
  rcases e with ⟨d,z⟩ | ⟨d,t⟩
  · simp only [List.mem_range,List.mem_append,List.mem_map,Sum.inl.injEq,Prod.mk.injEq,
      reduceCtorEq,and_false,exists_false,or_false]
    constructor
    · rintro ⟨_,_,_,h,rfl,rfl⟩
      exact h
    · intro h
      have hl := a.across_bounds d h
      unfold width at hl
      exact ⟨d,by omega,z,h,rfl,rfl⟩
  · simp only [List.mem_range,List.mem_append,List.mem_map,Sum.inr.injEq,Prod.mk.injEq,
      reduceCtorEq,and_false,exists_false,false_or]
    constructor
    · rintro ⟨_,_,_,h,rfl,rfl⟩
      exact h
    · intro h
      have hl := (a.exactTiles d).edge_bounds h
      unfold width at hl
      exact ⟨d,by omega,t,h,rfl,rfl⟩

private def diff {n : Nat} (a b : Board n) : List Edge :=
  (edges a).filter (fun e => decide (e ∉ edges b)) ++
  (edges b).filter (fun e => decide (e ∉ edges a))

private theorem six {n : Nat} (a b : Board n) (h : (diff a b).length = 6) :
    CycleFlip a b := by
  apply (flip_iff_cycle a b).mp
  refine ⟨?_,diff a b,by omega,?_⟩
  · intro he
    subst b
    have hz : (edges a).filter (fun e => decide (e ∉ edges a)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e
      simp
    rw [diff,hz] at h
    contradiction
  · intro e he
    simp only [diff,List.mem_append,List.mem_filter,decide_eq_true_eq,mem_edges]
    grind [changed]

/-- The direction words and attachments shown in the viewer, read from
the six matchings. True means the marked pair goes to the active side. -/
theorem illustrated_routes :
    [start6,step6a,step6b,goal6].map (fun m => Switch.observed 2 [1,2,3] m.val) =
      [([false,true,false],1),([false,false,true],1),
       ([false,false,true],3),([false,true,false],4)] ∧
    [start8,goal8].map (fun m => Switch.observed 3 [1,4,5] m.val) =
      [([false,false,true],6),([false,true,false],6)] := by
  decide +kernel

theorem three_moves : CycleFlip start6.val step6a.val ∧ CycleFlip step6a.val step6b.val ∧
    CycleFlip step6b.val goal6.val :=
  ⟨six _ _ (by decide +kernel), six _ _ (by decide +kernel), six _ _ (by decide +kernel)⟩

theorem detour : Connected start6 goal6 := by
  apply (complete_reachability 3 2 1 [1,2,3] (by decide) rfl
    (positions (by decide)) start6 goal6).mpr
  decide +kernel

theorem obstruction : ¬ Connected start8 goal8 := by
  rw [complete_reachability 4 3 1 [1,4,5] (by decide) rfl
    (positions (by decide)) start8 goal8]
  decide +kernel

end A403080.Reach.Examples
