import SwitchSharp

/-!
# Stars requiring 4k−5 moves

For m positive, take m leaves and a center. A leaf changes when
selected by the center. The center changes when the leaves all belong
to {X,H} or all belong to {Y,H}. We bound the progress of every route
by an integer potential, including any moves outside these two sets.
-/
namespace SwitchNet.Star

inductive Letter (m : Nat) where
  | home | X | Y | H | pick (i : Fin m)
  deriving DecidableEq

abbrev Site (m : Nat) := Option (Fin m)
abbrev State (m : Nat) := Site m → Letter m

variable {m : Nat} {x y : State m}

private def edges (w v : Site m) : Prop :=
  (w = none ∧ v ≠ none) ∨ (w ≠ none ∧ v = none)

private def gate : Site m → State m → Prop
  | none, x => (∀ i, x (some i) = .X ∨ x (some i) = .H) ∨
               (∀ i, x (some i) = .Y ∨ x (some i) = .H)
  | some i, x => x none = .pick i

def net (m : Nat) : Net (Site m) (Letter m) where
  adj := edges
  sym := by intro i j; simp [edges, and_comm, or_comm]
  irr := by intro i; simp [edges]
  on := gate
  locality := by
    intro i x y eq on
    cases i with
    | none =>
      have e (j : Fin m) : x (some j) = y (some j) := eq _ (by simp [edges])
      simpa only [gate,e] using on
    | some i =>
      have e : x none = y none := eq _ (by simp [edges])
      exact e.symm.trans on

def start (m : Nat) : State m
  | none => .home
  | some _ => .X

def finish (m : Nat) : State m
  | none => .home
  | some _ => .Y

/-- Every leaf helps the center at H. Each branch wants a different
selector at the center. -/
theorem compatible (m : Nat) : Coherent (net m) := by
  intro w t ne
  cases w with
  | none =>
    cases t with
    | none => exact False.elim (ne rfl)
    | some i =>
      refine ⟨.pick i, ?_⟩
      intro j p adj a b _ chosen _
      cases p with
      | refl => exact chosen
      | @cons j u t hj step tail =>
        rcases step with h|h
        · exact False.elim (hj h.1)
        · exact False.elim (tail.left h.2)
  | some i =>
    refine ⟨.H, ?_⟩
    intro j _ adj a b other set on
    have e : j = none := adj.resolve_left (fun h => by cases h.1) |>.2
    subst j
    change gate none b
    rcases on with h|h
    · left
      intro l
      by_cases eq : l = i
      · subst l; exact .inr set
      rw [← other (some l) (by simp [eq])]
      exact h l
    · right
      intro l
      by_cases eq : l = i
      · subst l; exact .inr set
      rw [← other (some l) (by simp [eq])]
      exact h l

theorem marked (on : (net m).on none x) : ∀ v, Mobile (net m) x v := by
  have center : Mobile (net m) x none :=
    fun _ stable => stable.seeds trivial on
  intro v
  cases v with
  | none => exact center
  | some i =>
    let z : State m := fun u => if u = none then .pick i else x u
    apply mobile_stable (net m) x (some i) trivial z
    · intro j hj
      have ne : j ≠ none := fun e => by subst j; exact hj ⟨trivial,center⟩
      simp [z,ne]
    · exact show z none = .pick i by simp [z]

theorem same (m : Nat) : SameFrozen (net m) (start m) (finish m) := by
  have a := marked (x := start m) (Or.inl (fun _ => Or.inl rfl))
  have b := marked (x := finish m) (Or.inr (fun _ => Or.inl rfl))
  exact ⟨funext fun i => propext ⟨fun _ => b i, fun _ => a i⟩,
    fun i h => False.elim (h (a i))⟩

private def hits (x : State m) (s : Letter m) : Nat :=
  ((List.finRange m).map fun j => x (some j)).count s

private def selected (x : State m) (s : Letter m) : Nat :=
  match x none with
  | .pick i => if x (some i) = s then 1 else 0
  | _ => 0

private theorem limits (x : State m) (s : Letter m) :
    selected x s ≤ 1 ∧ selected x s ≤ hits x s := by
  unfold selected
  cases x none <;> try exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  rename_i i
  by_cases e : x (some i) = s
  · simp only [e,↓reduceIte]
    exact ⟨Nat.le_refl _, List.count_pos_iff.mpr
      (List.mem_map.mpr ⟨i,List.mem_finRange i,e⟩)⟩
  · simp [e]

/-- Excluding the selected leaf leaves both counts invariant during its flip. -/
private theorem leaf_count (i : Fin m) (choose : x none = .pick i)
    (eq : Apart (some i) x y) (s : Letter m) :
    hits x s - selected x s = hits y s - selected y s := by
  have aux (ls : List (Fin m)) (hi : i ∈ ls) (nd : ls.Nodup) :
      (ls.map fun j => x (some j)).count s + (if y (some i) = s then 1 else 0) =
      (ls.map fun j => y (some j)).count s + (if x (some i) = s then 1 else 0) := by
    induction ls with
    | nil => contradiction
    | cons j ls ih =>
      obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons,List.count_cons,beq_iff_eq]
      by_cases e : j = i
      · subst j
        have same : (ls.map fun j => x (some j)) = ls.map fun j => y (some j) := by
          apply List.map_congr_left
          intro j hj
          exact eq _ (fun h => out ((Option.some.inj h) ▸ hj))
        rw [same]
        omega
      rw [eq (some j) (by simp [e])]
      have := ih ((List.mem_cons.mp hi).resolve_left (Ne.symm e)) tail
      omega
  have h := aux _ (List.mem_finRange i) (List.nodup_finRange m)
  have choose' : y none = .pick i := (eq none (by simp)).symm.trans choose
  simp only [hits,selected,choose,choose']
  omega

/-- Whenever the center is enabled, at least one of X and Y is absent. -/
private theorem center_count (on : gate none x) :
    hits x .X = 0 ∨ hits x .Y = 0 := by
  unfold hits
  rcases on with h|h
  · right
    apply List.count_eq_zero.mpr
    intro mem
    obtain ⟨j,_,e⟩ := List.mem_map.mp mem
    have := h j
    simp [e] at this
  · left
    apply List.count_eq_zero.mpr
    intro mem
    obtain ⟨j,_,e⟩ := List.mem_map.mp mem
    have := h j
    simp [e] at this

/-- a and b count X and Y among unselected leaves. The indicator
of the selected leaf adds a correction of at most one. -/
def potential (x : State m) : Int :=
  let a := hits x .X - selected x .X
  let b := hits x .Y - selected x .Y
  if a > 0 then 2*(m : Int) - 2*(a : Int) - selected x .X
  else 2*(m : Int) - 1 + 2*(b : Int) + selected x .Y

/-- Changing the center can only shift a single boundary correction.
Changing a leaf keeps the unselected counts constant. -/
private theorem lip (v : Site m) (on : gate v x) (eq : Apart v x y) :
    potential y ≤ potential x + 1 := by
  have ax := limits x .X
  have bx := limits x .Y
  have ay := limits y .X
  have by' := limits y .Y
  cases v with
  | none =>
    have totals : ∀ s, hits x s = hits y s := by
      intro s
      unfold hits
      rw [show (fun j => x (some j)) = (fun j => y (some j))
        from funext fun j => eq _ (by simp)]
    have X := totals .X
    have Y := totals .Y
    have valid := center_count on
    unfold potential
    dsimp only
    split <;> split <;> omega
  | some i =>
    have X := leaf_count i on eq .X
    have Y := leaf_count i on eq .Y
    unfold potential
    dsimp only
    rw [X,Y]
    split <;> omega

/-- Every route increases the potential by at most its budget. -/
theorem progress {S : Site m → Prop} {k : Nat} (p : Route (net m) S x y k) :
    potential y ≤ potential x + k := by
  induction p with
  | refl => omega
  | @step i a b _ on e =>
    have := lip i on e
    omega
  | join _ _ _ ih1 ih2 => omega

private theorem endpoints (hm : 0 < m) :
    potential (start m) = 0 ∧ potential (finish m) = 4*(m : Int)-1 := by
  simp [potential,hits,selected,start,finish,List.map_const',List.count_replicate,hm]
  <;> omega

theorem lower (hm : 0 < m) {S : Site m → Prop} {k : Nat}
    (p : Route (net m) S (start m) (finish m) k) :
    4*(m+1)-5 ≤ k := by
  have := progress p
  obtain ⟨a,b⟩ := endpoints hm
  omega

/-- All m+1 sites are mobile at each end. A budget k allows a route
between the two configurations exactly when k ≥ 4(m+1)−5. -/
theorem tight (hm : 0 < m) (k : Nat) :
    Coherent (net m) ∧
    (∀ v, Mobile (net m) (start m) v ∧ Mobile (net m) (finish m) v) ∧
    (Route (net m) (fun _ => True) (start m) (finish m) k ↔ 4*(m+1)-5 ≤ k) := by
  have a := marked (x := start m) (Or.inl (fun _ => Or.inl rfl))
  have b := marked (x := finish m) (Or.inr (fun _ => Or.inl rfl))
  refine ⟨compatible m,fun v => ⟨a v,b v⟩,fun p => lower hm p,?_⟩
  intro enough
  let sites : List (Site m) := none :: (List.finRange m).map some
  have len : sites.length = m+1 := by simp [sites]
  have cover : ∀ i, Mobile (net m) (start m) i → i ∈ sites := by
    intro i _
    cases i <;> simp [sites]
  have p := sharp_route (compatible m) (same m) sites cover (by omega)
  rw [len] at p
  exact .join (p.enlarge (fun _ _ => trivial)) (Route.refl (k := 0)) (by omega)

end SwitchNet.Star

#print axioms SwitchNet.Star.compatible
#print axioms SwitchNet.Star.marked
#print axioms SwitchNet.Star.same
#print axioms SwitchNet.Star.progress
#print axioms SwitchNet.Star.lower
#print axioms SwitchNet.Star.tight
