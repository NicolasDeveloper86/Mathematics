import SwitchReach

/-!
# The sharp upper bound for reversible switches

We keep one marked site r open until the two routes meet. As in
SwitchLinear, a root in each component supplies canonical symbols.
Choose r as root of its component. Free sets containing r save one
update on the way to the canonical symbols, and a second if the first
enabled pivot can be chosen distinct from r.
-/

namespace SwitchNet
namespace Sharp

variable {V A : Type} {M : Net V A} {x y c : V → A} {S D : V → Prop}
  {v w t r : V}

-- The helper lemmas here are private to this proof. In particular the
-- root construction differs from SwitchLinear in prescribing r.
private inductive Walk (E : V → V → Prop) : V → V → Prop where
  | refl {i} : Walk E i i
  | cons {i j t} : E i j → Walk E j t → Walk E i t

/-- Either w reaches t without v, or v reaches t without w. -/
private theorem towards {E : V → V → Prop} (ne : w ≠ v) (p : Walk E w t) :
    Avoid E v w t ∨ Avoid E w v t := by
  suffices ∀ i, Walk E i t → Avoid E v w t ∨ Avoid E w v t ∨
      (Avoid E v i t ∧ Avoid E w i t) from by
    rcases this w p with h|h|h
    · exact .inl h
    · exact .inr h
    · exact .inl h.1
  clear p
  intro i q
  induction q with
  | @refl i =>
    by_cases ew : i = w
    · subst i
      exact .inl (.refl ne)
    by_cases ev : i = v
    · subst i
      exact .inr (.inl (.refl ne.symm))
    exact .inr (.inr ⟨.refl ev,.refl ew⟩)
  | @cons i j u e _ ih =>
    rcases ih with h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    by_cases ew : i = w
    · subst i
      exact .inl (.cons ne e h.1)
    by_cases ev : i = v
    · subst i
      exact .inr (.inl (.cons ne.symm e h.2))
    exact .inr (.inr ⟨.cons ev e h.1,.cons ew e h.2⟩)

/-- Propagate a path to the root along an undirected component. -/
private theorem transport {r : V} (p : Avoid M.adj w v t)
    (h : Avoid M.adj w v r) : Avoid M.adj w t r := by
  induction p with
  | refl => exact h
  | cons _ e tail ih => exact ih (.cons tail.left (M.sym _ _ e) h)

private theorem walk_of_avoid (p : Avoid M.adj w v t) : Walk M.adj v t := by
  induction p with
  | refl => exact .refl
  | cons _ e _ ih => exact .cons e ih

private structure Roots (M : Net V A) (r : V) (c : V → A) (root : V → V) : Prop where
  reaches : ∀ w, Walk M.adj w (root w)
  same : ∀ i j, M.adj i j → root i = root j
  first : ∀ w, Walk M.adj w r → root w = r
  useful : ∀ w, Helpful M w (fun i => Avoid M.adj w i (root w)) (c w)

private theorem orient (good : Coherent M) (x : V → A) (r : V) :
    ∃ c root, Roots M r c root := by
  classical
  have ex (w : V) : ∃ u, Walk M.adj w u := ⟨w,.refl⟩
  let root (w : V) := if Walk M.adj w r then r else Classical.choose (ex w)
  have same (i j : V) (e : M.adj i j) : root i = root j := by
    have eq : Walk M.adj i = Walk M.adj j := by
      funext t
      exact propext ⟨fun p => .cons (M.sym _ _ e) p, fun p => .cons e p⟩
    simp only [root,eq]
  have useful (w : V) : ∃ a, Helpful M w (fun i => Avoid M.adj w i (root w)) a := by
    by_cases e : root w = w
    · exact ⟨x w,fun _ path => False.elim (path.right e)⟩
    exact good w (root w) e
  refine ⟨fun w => Classical.choose (useful w),root,?_,same,?_,fun w => Classical.choose_spec (useful w)⟩
  · intro w
    by_cases h : Walk M.adj w r
    · simp [root,h]
    · simpa [root,h] using Classical.choose_spec (ex w)
  · intro w h
    simp [root,h]

variable {root : V → V}

/-- Every neighbor of w in a branch away from its root helps w when
normalized. The distinguished r cannot be in such a branch. -/
private theorem branch (goal : Roots M r c root) (wt : M.adj w t)
    (away : ¬ Avoid M.adj w t (root w)) :
    ¬ Avoid M.adj w r t ∧
    ∀ v, Avoid M.adj w v t → M.adj w v → Helpful M v (fun i => i = w) (c v) := by
  constructor
  · intro p
    have q := transport p (.refl p.left)
    apply away
    rw [goal.first w (.cons wt (walk_of_avoid q))]
    exact q
  intro v p wv i e
  subst i
  rcases towards (show w ≠ v by intro eq; subst v; exact M.irr _ wv) (goal.reaches w) with yes|no
  · exact goal.useful v w (by rw [← goal.same w v wv]; exact yes)
  · exact False.elim (away (transport p no))

private theorem sizes (vs : List V) (P : V → Prop) [DecidablePred P] :
    (vs.filter fun i => decide (P i)).length +
      (vs.filter fun i => !decide (P i)).length = vs.length := by
  induction vs with
  | nil => rfl
  | cons i vs ih => by_cases h : P i <;> simp [h] <;> omega

/-- Changing multiple sites all to values helpful to w preserves its gate. -/
private theorem stillOn (h : M.on w x) (vs : List V)
    (changes : ∀ j, x j ≠ y j → j ∈ vs)
    (help : ∀ j, x j ≠ y j → M.adj w j → Helpful M j (fun i => i = w) (y j)) :
    M.on w y := by
  classical
  induction vs generalizing y with
  | nil =>
    exact M.locality (fun j _ => Classical.byContradiction (fun ne =>
      List.not_mem_nil (changes j ne))) h
  | cons v vs ih =>
    let z := fun i => if i = v then x i else y i
    have eq : Apart v z y := fun j ne => by simp [z,ne]
    have prev : M.on w z := by
      apply ih
      · intro j diff
        have ne : j ≠ v := by intro e; subst j; simp [z] at diff
        exact (List.mem_cons.mp (changes j (fun e => diff (e.trans (eq j ne).symm)))).resolve_left ne
      · intro j diff adj
        have ne : j ≠ v := by intro e; subst j; simp [z] at diff
        rw [eq j ne]
        exact help j (fun e => diff (e.trans (eq j ne).symm)) adj
    by_cases same : x v = y v
    · exact M.locality (fun j _ => by by_cases e : j = v <;> simp [z,e,same]) prev
    by_cases adj : M.adj w v
    · exact help v same adj w rfl (M.sym _ _ adj) z y eq rfl prev
    exact M.locality (fun j e => eq j (by intro a; subst j; exact adj e)) prev

/-- Deleting D from a free set preserves freeness on the remainder when
the only retained vertex incident to D is already enabled. -/
private theorem freeRest (f : Free M S x) (sw : S w) (out : ¬ D w) (on : M.on w x)
    (cut : ∀ i, S i → ¬ D i → i ≠ w → ∀ j, M.adj i j → ¬ D j) :
    Free M (fun i => S i ∧ ¬ D i) x := by
  classical
  intro F stable i si
  have ext : Stable M S x (fun j => ¬ D j → F j) := by
    intro v sv z agree enabled outside
    by_cases e : v = w
    · subst v
      exact stable.seeds ⟨sw,out⟩ on
    let b := fun j => if D j then x j else z j
    apply stable v ⟨sv,outside⟩ b
    · intro j hj
      by_cases dj : D j
      · simp [b,dj]
      simp only [b,dj,↓reduceIte]
      exact agree j (fun s => hj ⟨⟨s.1,dj⟩,s.2 dj⟩)
    · exact M.locality (fun j adj => by simp [b,cut v sv outside e j adj]) enabled
  exact f _ ext i si.1 si.2

private theorem setOne (sw : S w) (on : M.on w x) (a : A) :
    ∃ y, Route M S x y 1 ∧ y w = a ∧ M.on w y := by
  classical
  let y := fun i => if i = w then a else x i
  have e : Apart w x y := fun i ne => by simp [y,ne]
  exact ⟨y,.step sw on e, by simp [y],after on e⟩

/-- After all sites other than r are normalized, the gate at r passes.
All its normalized neighbors help it. -/
private theorem root_enabled (goal : Roots M r c root) (sr : S r)
    (vs : List V) (cover : ∀ i, S i → i ∈ vs) (free : Free M S x)
    (done : ∀ i, S i → i ≠ r → x i = c i) : M.on r x := by
  classical
  apply Classical.byContradiction
  intro off
  have stable : Stable M S x (fun j => j ≠ r) := by
    intro i _ z eq on e
    subst i
    apply off
    have inside (j : V) (diff : z j ≠ x j) : S j :=
      Classical.byContradiction fun h => diff (eq j fun t => h t.1).symm
    apply stillOn on vs (fun j diff => cover j (inside j diff))
    intro j diff adj
    have ne : j ≠ r := by intro e; subst j; exact M.irr _ adj
    rw [done j (inside j diff) ne]
    intro i e
    subst i
    apply goal.useful j r
    rw [goal.first j (.cons (M.sym _ _ adj) .refl)]
    exact .refl ne.symm
  exact free _ stable r sr rfl

/-- An extra saving is available if an enabled site distinct from r
is present. Use that site before all other candidates. -/
private theorem normalize (good : Coherent M) (goal : Roots M r c root)
    (k : Nat) (ls : List V) (T : V → Prop) (z : V → A) (saving : Nat)
    (len : ls.length = k) (sub : ∀ i, T i → i ∈ ls) (f : Free M T z)
    (bound : saving ≤ 2) (has : 0 < saving → T r)
    (start : saving = 2 → ∃ w, T w ∧ M.on w z ∧ w ≠ r) :
    ∃ y, Route M T z y (2*k-1-saving) ∧ ∀ i, T i → i ≠ r → y i = c i := by
  classical
  induction k using Nat.strongRecOn generalizing ls T z saving with
  | ind k ih =>
    by_cases nonempty : ∃ i, T i
    case neg => exact ⟨z,.refl,fun i h => False.elim (nonempty ⟨i,h⟩)⟩
    obtain ⟨w,sw,on,prefer⟩ : ∃ w, T w ∧ M.on w z ∧ (saving = 2 → w ≠ r) := by
      by_cases two : saving = 2
      · obtain ⟨w,sw,on,wr⟩ := start two
        exact ⟨w,sw,on,fun _ => wr⟩
      obtain ⟨u,su⟩ := nonempty
      obtain ⟨w,sw,on⟩ := f.start su
      exact ⟨w,sw,on,fun e => False.elim (two e)⟩
    have kw := sub w sw
    have pos : 0 < k := len ▸ List.length_pos_of_mem kw
    by_cases bad : ∃ t, T t ∧ M.adj w t ∧ ¬ Avoid M.adj w t (root w)
    case neg =>
      -- If w=r, there are no remaining neighbors. Leave r untouched.
      obtain ⟨fee,a,path,eq,cost⟩ : ∃ fee a, Route M T z a fee ∧
          (w ≠ r → a w = c w) ∧ fee ≤ 1 ∧ (w = r → fee = 0) := by
        by_cases e : w = r
        · exact ⟨0,z,.refl,fun ne => False.elim (ne e),by omega,fun _ => rfl⟩
        obtain ⟨a,path,eq,_⟩ := setOne sw on (c w)
        exact ⟨1,a,path,fun _ => eq,by omega,fun h => False.elim (e h)⟩
      let U := fun i => T i ∧ i ≠ w
      have fu : Free M U a := by
        apply (f.along path).restrict (w := w) (fun i h => h.1) (fun h => h.2 rfl)
          (fun _ _ _ _ s ne => ⟨s,ne⟩)
        intro i si adj
        have av : Avoid M.adj w i (root w) :=
          Classical.byContradiction fun no => bad ⟨i,si.1,adj,no⟩
        have ne : w ≠ r := by
          intro e
          subst w
          exact av.right (goal.first r .refl)
        rw [eq ne]
        exact goal.useful w i av adj
      have smaller : (ls.erase w).length = k-1 := by rw [List.length_erase_of_mem kw,len]
      have rest : ∀ i, U i → i ∈ ls.erase w :=
        fun i h => (List.mem_erase_of_ne h.2).mpr (sub i h.1)
      have remain : 0 < saving-1 → U r :=
        fun p => ⟨has (by omega),(prefer (by omega)).symm⟩
      have enough : saving = 2 → 0 < k-1 := by
        intro two
        rw [← smaller]
        exact List.length_pos_of_mem (rest r (remain (by omega)))
      obtain ⟨b,tail,done⟩ := ih (k-1) (by omega) _ _ _ (saving-1)
        smaller rest fu (by omega) remain (by intro e; omega)
      refine ⟨b,.join path (tail.enlarge (fun i h => h.1)) ?_,?_⟩
      · by_cases one : k = 1 ∧ saving = 1
        · have e : w = r := by
            apply Classical.byContradiction
            intro ne
            have p := List.length_pos_of_mem (rest r ⟨has (by omega),Ne.symm ne⟩)
            omega
          have := cost.2 e
          omega
        omega
      intro i si ir
      by_cases e : i = w
      · subst i
        exact (tail.fixed (fun h => h.2 rfl)).symm.trans (eq ir)
      exact done i ⟨si,e⟩ ir

    -- Separate off one branch U, retaining r and the enabled w on R.
    obtain ⟨t,st,adj,no⟩ := bad
    obtain ⟨skip,back⟩ := branch goal adj no
    have tw : t ≠ w := by intro e; subst t; exact M.irr _ adj
    obtain ⟨d,helps⟩ := good w t tw
    obtain ⟨a,first,eq,onA⟩ := setOne sw on d
    let U := fun i => T i ∧ Avoid M.adj w i t
    let R := fun i => T i ∧ ¬ U i
    have out : ¬ U w := fun h => h.2.left rfl
    have fu : Free M U a := by
      apply (f.along first).restrict (w := w) (fun i h => h.1) out
      · exact fun _ h _ e s ne => ⟨s,.cons ne (M.sym _ _ e) h.2⟩
      · rw [eq]
        exact fun i h => helps i h.2
    let us := ls.filter (fun i => decide (U i))
    let rs := ls.filter (fun i => !decide (U i))
    have cu : ∀ i, U i → i ∈ us := fun i h =>
      List.mem_filter.mpr ⟨sub i h.1,by simp [h]⟩
    have cr : ∀ i, R i → i ∈ rs := fun i h =>
      List.mem_filter.mpr ⟨sub i h.1,by simp [h.2]⟩
    have part : us.length + rs.length = k := (sizes ls U).trans len
    have pu := List.length_pos_of_mem (cu t ⟨st,.refl tw⟩)
    have pr := List.length_pos_of_mem (cr w ⟨sw,out⟩)
    obtain ⟨b,middle,done⟩ := ih us.length (by omega) us U a 0 rfl cu fu (by omega)
      (by intro e; omega) (by intro e; omega)
    have onB : M.on w b := by
      apply stillOn onA us
      · exact fun j diff => cu j (Classical.byContradiction fun no => diff (middle.fixed no))
      intro j diff wj
      have ju : U j := Classical.byContradiction (fun nd => diff (middle.fixed nd))
      have ne : j ≠ r := by intro e; subst j; exact skip ju.2
      rw [done j ju ne]
      exact back j ju.2 wj
    have fr : Free M R b := by
      apply freeRest ((f.along first).along (middle.enlarge (fun i h => h.1))) sw out onB
      intro i si outside ne j edge inside
      exact outside ⟨si,.cons ne edge inside.2⟩
    have keep : 0 < saving → R r := fun h => ⟨has h,fun e => skip e.2⟩
    -- When saving two steps, both the original pivot and r remain.
    have enough : saving = 2 → 2 ≤ rs.length := by
      intro two
      have nw := prefer two
      have mem : r ∈ rs.erase w := (List.mem_erase_of_ne nw.symm).mpr (cr r (keep (by omega)))
      have := List.length_pos_of_mem mem
      rw [List.length_erase_of_mem (cr w ⟨sw,out⟩)] at this
      omega
    obtain ⟨y,last,fin⟩ := ih rs.length (by omega) rs R b saving rfl cr fr
      bound keep (fun e => ⟨w,⟨sw,out⟩,onB,prefer e⟩)
    refine ⟨y,.join first (.join (middle.enlarge (fun i h => h.1))
      (last.enlarge (fun i h => h.1)) (Nat.le_refl _)) (by omega),?_⟩
    intro i si ir
    by_cases ui : U i
    · exact (last.fixed (fun h => h.2 ui)).symm.trans (done i ui ir)
    exact fin i ⟨si,ui⟩ ir

/-- Whenever a common marked r differs from both initially enabled sites,
leave just r open on each of the two routes. If no such r exists,
one may switch the two chosen sites directly in succession. -/
theorem join_free (good : Coherent M) (fx : Free M S x) (fy : Free M S y)
    (agree : ∀ i, ¬ S i → x i = y i) (vs : List V)
    (cover : ∀ i, S i → i ∈ vs) (two : 2 ≤ vs.length) :
    Route M S x y (4*vs.length-5) := by
  classical
  by_cases nonempty : ∃ i, S i
  case neg =>
    have e : x = y := funext fun i => agree i (fun si => nonempty ⟨i,si⟩)
    subst y
    exact .refl
  obtain ⟨u,su⟩ := nonempty
  obtain ⟨w,sw,onX⟩ := fx.start su
  obtain ⟨v,sv,onY⟩ := fy.start su
  by_cases spare : ∃ r, S r ∧ w ≠ r ∧ v ≠ r
  · obtain ⟨r,sr,wr,vr⟩ := spare
    obtain ⟨c,root,goal⟩ := orient good x r
    obtain ⟨a,first,ca⟩ := normalize good goal vs.length vs S x 2 rfl cover
      fx (by omega) (fun _ => sr) (fun _ => ⟨w,sw,onX,wr⟩)
    obtain ⟨b,last,cb⟩ := normalize good goal vs.length vs S y 2 rfl cover
      fy (by omega) (fun _ => sr) (fun _ => ⟨v,sv,onY,vr⟩)
    have movable := root_enabled goal sr vs cover (fx.along first) ca
    have matchOff : Apart r a b := by
      intro i ir
      by_cases inside : S i
      · exact (ca i inside ir).trans (cb i inside ir).symm
      exact (first.fixed inside).symm.trans ((agree i inside).trans (last.fixed inside))
    exact .join (.join first (.step sr movable matchOff) (Nat.le_refl _)) last.rev (by omega)
  let z := fun i => if i = w then y i else x i
  have px : Apart w x z := fun i ne => by simp [z,ne]
  have py : Apart v y z := by
    intro i iv
    by_cases iw : i = w
    · simp [z,iw]
    have outside : ¬ S i := fun si => spare ⟨i,si,Ne.symm iw,Ne.symm iv⟩
    simp [z,iw,agree i outside]
  exact .join (.step sw onX px) (Route.rev (.step sv onY py)) (by omega)

end Sharp

/-- Sharp universal upper bound on the length of a route when at least
two sites are marked. For the tightest bound list each mark exactly once. -/
theorem sharp_route {V A : Type} {M : Net V A} {x y : V → A}
    (good : Coherent M) (same : SameFrozen M x y)
    (vs : List V) (cover : ∀ i, Mobile M x i → i ∈ vs) (two : 2 ≤ vs.length) :
    Route M (Mobile M x) x y (4*vs.length-5) :=
  Sharp.join_free good (mobile_free M x) (same.1.symm ▸ mobile_free M y) same.2 vs cover two

end SwitchNet

#print axioms SwitchNet.Sharp.join_free
#print axioms SwitchNet.sharp_route
