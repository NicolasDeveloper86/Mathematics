import SwitchReach

/-!
# A linear bound for switch reachability

Choose a root in each connected component. The canonical symbol at each
nonroot vertex is helpful toward the root. We normalize a nonempty free
set of k sites to these symbols in at most 2k−1 individual updates.
-/

namespace SwitchNet

variable {V A : Type} {M : Net V A} {x y c : V → A} {S D : V → Prop}
  {v w t : V}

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

/-- If the canonical symbol at w fails to help t, every neighbor v of w
in the branch containing t has a canonical symbol helpful to w. -/
private def Oriented (M : Net V A) (c : V → A) : Prop :=
  ∀ w t, M.adj w t → ¬ Helpful M w (fun i => i = t) (c w) →
    ∀ v, Avoid M.adj w v t → M.adj w v → Helpful M v (fun i => i = w) (c v)

private theorem orient (good : Coherent M) (x : V → A) : ∃ c, Oriented M c := by
  classical
  have ex (w : V) : ∃ r, Walk M.adj w r := ⟨w,.refl⟩
  let root (w : V) := Classical.choose (ex w)
  have same (i j : V) (e : M.adj i j) : root i = root j := by
    have eq : Walk M.adj i = Walk M.adj j := by
      funext t
      exact propext ⟨fun p => .cons (M.sym _ _ e) p, fun p => .cons e p⟩
    unfold root
    have choose_eq {P Q : V → Prop} (u : ∃ v, P v) (v : ∃ v, Q v) (h : P = Q) :
        Classical.choose u = Classical.choose v := by subst Q; rfl
    exact choose_eq _ _ eq
  have useful (w : V) : ∃ a, Helpful M w (fun i => Avoid M.adj w i (root w)) a := by
    by_cases e : root w = w
    · exact ⟨x w,fun _ path => False.elim (path.right e)⟩
    exact good w (root w) e
  let c (w : V) := Classical.choose (useful w)
  have h (w : V) : Helpful M w (fun i => Avoid M.adj w i (root w)) (c w) :=
    Classical.choose_spec (useful w)
  refine ⟨c, ?_⟩
  intro w t wt bad v p wv i e
  subst i
  have path : Walk M.adj w (root w) := Classical.choose_spec (ex w)
  rcases towards (show w ≠ v by intro eq; subst v; exact M.irr _ wv) path with yes|no
  · exact h v w (by rw [← same w v wv]; exact yes)
  · exact False.elim (bad (fun i ie => ie ▸ h w t (transport p no)))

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

private theorem normalize (good : Coherent M) (goal : Oriented M c)
    (vs : List V) (cover : ∀ i, S i → i ∈ vs) (free : Free M S x) :
    ∃ y, Route M S x y (2*vs.length-1) ∧ ∀ i, S i → y i = c i := by
  classical
  suffices ∀ k (ls : List V) (T : V → Prop) (z : V → A),
      ls.length = k → (∀ i, T i → i ∈ ls) → Free M T z →
      ∃ y, Route M T z y (2*k-1) ∧ ∀ i, T i → y i = c i from
    this _ vs S x rfl cover free
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro ls T z len sub f
    by_cases nonempty : ∃ i, T i
    case neg => exact ⟨z,.refl,fun i h => False.elim (nonempty ⟨i,h⟩)⟩
    obtain ⟨u,su⟩ := nonempty
    obtain ⟨w,sw,on⟩ := f.start su
    have kw := sub w sw
    have pos : 0 < k := len ▸ List.length_pos_of_mem kw
    by_cases bad : ∃ t, T t ∧ M.adj w t ∧ ¬ Helpful M w (fun i => i = t) (c w)
    case neg =>
      -- Set w permanently if its canonical symbol helps all remaining neighbors.
      obtain ⟨a,path,eq,_⟩ := setOne sw on (c w)
      let U := fun i => T i ∧ i ≠ w
      have fu : Free M U a := by
        apply (f.along path).restrict (w := w) (fun i h => h.1) (fun h => h.2 rfl)
          (fun _ _ _ _ s ne => ⟨s,ne⟩)
        rw [eq]
        intro i si adj
        have here : Helpful M w (fun j => j = i) (c w) :=
          Classical.byContradiction (fun no => bad ⟨i,si.1,adj,no⟩)
        exact here i rfl adj
      have smaller : (ls.erase w).length = k-1 := by rw [List.length_erase_of_mem kw,len]
      have rest : ∀ i, U i → i ∈ ls.erase w :=
        fun i h => (List.mem_erase_of_ne h.2).mpr (sub i h.1)
      obtain ⟨b,tail,done⟩ := ih (k-1) (by omega) _ _ _ smaller rest fu
      refine ⟨b,.join path (tail.enlarge (fun i h => h.1)) (by omega),?_⟩
      intro i si
      by_cases e : i = w
      · subst i
        exact (tail.fixed (fun h => h.2 rfl)).symm.trans eq
      exact done i ⟨si,e⟩

    -- Otherwise separate off one branch U. Its complement R keeps w.
    obtain ⟨t,st,adj,no⟩ := bad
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
    obtain ⟨b,middle,done⟩ := ih us.length (by omega) us U a rfl cu fu
    -- Only the end of the recursive route matters for the gate at w.
    have onB : M.on w b := by
      apply stillOn onA us
      · exact fun j diff => cu j (Classical.byContradiction fun no => diff (middle.fixed no))
      intro j diff wj
      have ju : U j := Classical.byContradiction (fun nd => diff (middle.fixed nd))
      rw [done j ju]
      exact goal w t adj no j ju.2 wj
    -- The split costs 1 + (2|U|−1) + (2|R|−1) = 2|T|−1.
    have fr : Free M R b := by
      apply freeRest ((f.along first).along (middle.enlarge (fun i h => h.1))) sw out onB
      intro i si outside ne j edge inside
      exact outside ⟨si,.cons ne edge inside.2⟩
    obtain ⟨y,last,fin⟩ := ih rs.length (by omega) rs R b rfl cr fr
    refine ⟨y,.join first (.join (middle.enlarge (fun i h => h.1))
      (last.enlarge (fun i h => h.1)) (Nat.le_refl _)) (by omega),?_⟩
    intro i si
    by_cases ui : U i
    · exact (last.fixed (fun h => h.2 ui)).symm.trans (done i ui)
    exact fin i ⟨si,ui⟩

/-- One choice of canonical symbols works simultaneously for every
configuration and every free subset of sites. The list may contain duplicates.
Natural subtraction gives zero when the list is empty. -/
theorem canonical_linear (good : Coherent M) (initial : V → A) :
    ∃ c : V → A, ∀ (x : V → A) (S : V → Prop) (vs : List V),
      (∀ i, S i → i ∈ vs) → Free M S x →
      ∃ y, Route M S x y (2*vs.length-1) ∧ ∀ i, S i → y i = c i := by
  obtain ⟨c,goal⟩ := orient good initial
  exact ⟨c,fun _ _ vs cover free => normalize good goal vs cover free⟩

/-- Any list covering just the marked sites suffices. Choosing each of
the k marks once gives the bound 4k−2 for k positive, zero for k = 0. -/
theorem linear_route (good : Coherent M) (same : SameFrozen M x y)
    (vs : List V) (cover : ∀ i, Mobile M x i → i ∈ vs) :
    Route M (Mobile M x) x y (4*vs.length-2) := by
  obtain ⟨c,plan⟩ := canonical_linear good x
  obtain ⟨a,first,ac⟩ := plan x _ vs cover (mobile_free M x)
  have fy : Free M (Mobile M x) y := same.1.symm ▸ mobile_free M y
  obtain ⟨b,last,bc⟩ := plan y _ vs cover fy
  have eq : a = b := by
    funext i
    by_cases hi : Mobile M x i
    · exact (ac i hi).trans (bc i hi).symm
    · exact (first.fixed hi).symm.trans ((same.2 i hi).trans (last.fixed hi))
  subst b
  exact .join first last.rev (by omega)

end SwitchNet

#print axioms SwitchNet.canonical_linear
#print axioms SwitchNet.linear_route
