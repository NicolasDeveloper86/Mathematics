import Pivot
import SwitchCore

/-!
# Reachability by the frozen values on a network with compatible local rules

When w is removed, each remaining component may prefer a different
symbol at w. Within any one such component all its neighbors must
accept one common helpful symbol. No global choice is required.
-/
namespace SwitchNet

variable {V A : Type} {M : Net V A} {x y : V → A} {S : V → Prop} {v : V}

def Coherent (M : Net V A) : Prop :=
  ∀ w t, t ≠ w → ∃ c, Helpful M w (fun i => Avoid M.adj w i t) c

private theorem update (h : M.on v x) (hv : S v) (c : A) :
    ∃ z, Route M S x z 1 ∧ z v = c := by
  classical
  let z := fun j => if j = v then c else x j
  exact ⟨z,.step hv h (fun j ne => by simp [z,ne]),by simp [z]⟩

/-- To set a particular mobile switch, start with one enabled switch.
Give it the symbol preferred in the branch containing the target,
then recurse inside that branch. -/
theorem access (good : Coherent M) (h : Free M S x) (sv : S v) (c : A)
    (vs : List V) (cover : ∀ i, S i → i ∈ vs) :
    ∃ z, Route M S x z vs.length ∧ z v = c := by
  classical
  suffices ∀ k (vs : List V) (S : V → Prop) (x : V → A), vs.length = k →
      Free M S x → S v → (∀ i, S i → i ∈ vs) →
      ∃ z, Route M S x z k ∧ z v = c from this _ vs S x rfl h sv cover
  intro k
  induction k with
  | zero =>
    intro vs _ _ len _ mem sub
    have := sub v mem
    simp [List.eq_nil_of_length_eq_zero len] at this
  | succ k ih =>
    intro vs S x len free mem sub
    obtain ⟨w,sw,able⟩ := free.start mem
    by_cases eq : v = w
    · subst w
      obtain ⟨z,p,hz⟩ := update able sw c
      exact ⟨z,.join p (.refl (k := k)) (by omega),hz⟩
    obtain ⟨d,useful⟩ := good w v eq
    obtain ⟨a,path,ha⟩ := update able sw d
    let D := fun i => S i ∧ Avoid M.adj w i v
    have fd : Free M D a := by
      apply (free.along path).restrict (w := w) (fun i e => e.1)
      · exact fun e => e.2.left rfl
      · exact fun i e j adj sj ne => ⟨sj,.cons ne (M.sym _ _ adj) e.2⟩
      · rw [ha]
        exact fun i hi => useful i hi.2
    have dec : (vs.erase w).length = k := by
      rw [List.length_erase_of_mem (sub _ sw),len]
      rfl
    have rest (i) (e : D i) : i ∈ vs.erase w :=
      (List.mem_erase_of_ne e.2.left).mpr (sub i e.1)
    obtain ⟨z,p,hz⟩ := ih _ D a dec fd ⟨mem,.refl eq⟩ rest
    exact ⟨z,.join path (p.enlarge (fun _ e => e.1)) (by omega),hz⟩

private theorem choose_pivot (all : List V) (covers : ∀ i, i ∈ all)
    (good : Coherent M) (ne : ∃ i, S i) (x : V → A) :
    ∃ w, S w ∧ ∃ c, Helpful M w S c := by
  obtain ⟨w,sw,h|iso⟩ := pivot all covers M.adj M.sym M.irr S ne
  · obtain ⟨t,ne,connected⟩ := h
    obtain ⟨c,hc⟩ := good w t ne
    exact ⟨w,sw,c,fun i si e => hc i (connected i si e) e⟩
  · exact ⟨w,sw,x w,fun i si e => False.elim (iso i si e)⟩

/-- Fix a pivot at its common helpful value from both ends. Repeat
on the smaller set. The two preparations cost at most 2k at stage k. -/
theorem connect_free (all : List V) (covers : ∀ i, i ∈ all) (good : Coherent M)
    (fx : Free M S x) (fy : Free M S y) (same : ∀ i, ¬ S i → x i = y i)
    (vs : List V) (cover : ∀ i, S i → i ∈ vs) :
    Route M S x y (vs.length * (vs.length + 1)) := by
  classical
  suffices ∀ k (vs : List V) (S : V → Prop) (x y : V → A), vs.length = k →
      Free M S x → Free M S y → (∀ i, ¬ S i → x i = y i) →
      (∀ i, S i → i ∈ vs) → Route M S x y (k * (k+1)) from
    this _ vs S x y rfl fx fy same cover
  intro k
  induction k with
  | zero =>
    intro vs S x y len _ _ eq sub
    have e : x = y := funext fun i => eq i (fun si => by
      have := sub i si
      simp [List.eq_nil_of_length_eq_zero len] at this)
    rw [e]
    exact .refl
  | succ k ih =>
    intro vs S x y len freeX freeY eq sub
    by_cases ne : ∃ i, S i
    · obtain ⟨w,sw,c,hc⟩ := choose_pivot all covers good ne x
      obtain ⟨a,pa,ea⟩ := access good freeX sw c vs sub
      obtain ⟨b,pb,eb⟩ := access good freeY sw c vs sub
      let D := fun i => S i ∧ i ≠ w
      have smaller (z : V → A) (f : Free M S z) (e : z w = c) : Free M D z := by
        apply f.restrict (w := w) (fun i h => h.1) (fun h => h.2 rfl)
          (fun _ _ _ _ s n => ⟨s,n⟩)
        rw [e]
        exact fun i di => hc i di.1
      have outside (i) (no : ¬ D i) : a i = b i := by
        by_cases iw : i = w
        · subst i
          exact ea.trans eb.symm
        have si : ¬ S i := fun s => no ⟨s,iw⟩
        exact (pa.fixed si).symm.trans ((eq i si).trans (pb.fixed si))
      have dec : (vs.erase w).length = k := by
        rw [List.length_erase_of_mem (sub _ sw),len]
        rfl
      have m := ih _ D a b dec (smaller a (freeX.along pa) ea)
        (smaller b (freeY.along pb) eb) outside
        (fun i di => (List.mem_erase_of_ne di.2).mpr (sub _ di.1))
      have middle := m.enlarge (D := S) (fun _ h => h.1)
      refine .join (.join pa middle (Nat.le_refl _)) pb.rev ?_
      rw [len, Nat.mul_succ (k+1), Nat.succ_mul k]
      omega
    · rw [show x = y from funext fun i => eq i (fun si => ne ⟨i,si⟩)]
      exact .refl

def Reach (M : Net V A) (x y : V → A) :=
  ∃ k, Route M (fun _ => True) x y k

/-- The frozen signature records exactly which sites are immobile
according to the closure and what their values are. -/
def SameFrozen (M : Net V A) (x y : V → A) : Prop :=
  Mobile M x = Mobile M y ∧ ∀ i, ¬ Mobile M x i → x i = y i

theorem necessary (p : Reach M x y) : SameFrozen M x y := by
  obtain ⟨_,path⟩ := p
  constructor
  · funext i
    exact propext ⟨fun h F st => h F (st.along path.rev).1,
      fun h F st => h F (st.along path).1⟩
  exact ((mobile_stable M x).along path).2

theorem sufficient (all : List V) (covers : ∀ i, i ∈ all)
    (good : Coherent M) (h : SameFrozen M x y) :
    Route M (fun _ => True) x y (all.length * (all.length+1)) := by
  have fy := mobile_free M y
  rw [← h.1] at fy
  exact (connect_free all covers good (mobile_free M x) fy h.2 all
    (fun i _ => covers i)).enlarge (fun _ _ => trivial)

/-- Complete communication test for compatible local rules. -/
theorem reach_iff (all : List V) (covers : ∀ i, i ∈ all) (good : Coherent M) :
    Reach M x y ↔ SameFrozen M x y :=
  ⟨necessary,fun h => ⟨_,sufficient all covers good h⟩⟩

/-- A forest has no path between distinct neighbors of a deleted
vertex in the remaining graph. A separate helpful value per use then
suffices, even when two branches prefer opposite values. -/
def Forest (M : Net V A) : Prop :=
  ∀ w i j t, M.adj w i → M.adj w j → Avoid M.adj w i t → Avoid M.adj w j t → i = j

def OneSided (M : Net V A) : Prop :=
  ∀ w i, M.adj w i → ∃ c, ∀ a b, Apart w a b → b w = c → M.on i a → M.on i b

theorem forest_reach_iff (all : List V) (covers : ∀ i, i ∈ all)
    (tree : Forest M) (gates : OneSided M) :
    Reach M x y ↔ SameFrozen M x y := by
  apply reach_iff all covers
  intro w t _
  by_cases h : ∃ i, M.adj w i ∧ Avoid M.adj w i t
  · obtain ⟨i,wi,it⟩ := h
    obtain ⟨c,hc⟩ := gates _ _ wi
    refine ⟨c,?_⟩
    intro j jt wj
    rw [tree w j i t wj wi jt it]
    exact hc
  exact ⟨x w,fun i it wi => False.elim (h ⟨i,wi,it⟩)⟩

/-- One parallel round marks every site whose local test could succeed
if already marked sites were freely set. -/
def round (M : Net V A) (x : V → A) : Nat → V → Prop
  | 0, _ => False
  | n+1, i => round M x n i ∨
      ∃ z, (∀ j, ¬ round M x n j → x j = z j) ∧ M.on i z

private theorem persists {k n : Nat} (h : round M x k v) (le : k ≤ n) :
    round M x n v := by
  induction le with
  | refl => exact h
  | step _ ih => exact .inl ih

/-- After at most as many rounds as there are vertices, the
optimistic iteration equals the least stable set on any graph. -/
theorem round_eq (M : Net V A) (x : V → A) (all : List V) (covers : ∀ i, i ∈ all) :
    round M x all.length = Mobile M x := by
  classical
  funext i
  apply propext
  constructor
  · suffices ∀ k, round M x k i → Mobile M x i from this _
    intro k
    induction k generalizing i with
    | zero => intro h; contradiction
    | succ k ih =>
      rintro (old | ⟨z,e,hz⟩)
      · exact ih _ old
      exact mobile_stable M x i trivial z
        (fun j hj => e j fun r => hj ⟨trivial,ih j r⟩) hz
  intro hi
  suffices ∀ m (todo : List V) k, todo.length = m →
      (∀ j, ¬ round M x k j → j ∈ todo) → round M x (k+m) i by
    simpa using this _ all 0 rfl (fun j _ => covers j)
  intro m
  induction m with
  | zero =>
    intro todo k len cover
    rw [Nat.add_zero]
    exact Classical.byContradiction fun h => by
      have := cover i h
      simp [List.eq_nil_of_length_eq_zero len] at this
  | succ m ih =>
    intro todo k len cover
    by_cases change : ∃ j, ¬ round M x k j ∧ round M x (k+1) j
    · obtain ⟨j,before,now⟩ := change
      rw [show k+(m+1) = k+1+m by omega]
      apply ih (todo.erase j)
      · rw [List.length_erase_of_mem (cover j before),len]
        rfl
      intro u hu
      have ne : u ≠ j := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (cover u (fun h => hu (.inl h)))
    · apply persists (k := k) _ (by omega)
      apply hi
      intro u _ z e ok
      exact Classical.byContradiction fun h =>
        change ⟨u,h,.inr ⟨z,fun j hj => e j (fun g => hj g.2),ok⟩⟩

theorem test_correct (all : List V) (covers : ∀ i, i ∈ all) (good : Coherent M) :
    Reach M x y ↔ round M x all.length = round M y all.length ∧
      ∀ i, ¬ round M x all.length i → x i = y i := by
  rw [round_eq M x all covers,round_eq M y all covers]
  exact reach_iff all covers good

end SwitchNet

open SwitchNet
#print axioms pivot
#print axioms mobile_stable
#print axioms mobile_free
#print axioms access
#print axioms connect_free
#print axioms necessary
#print axioms sufficient
#print axioms reach_iff
#print axioms forest_reach_iff
#print axioms round_eq
#print axioms test_correct
