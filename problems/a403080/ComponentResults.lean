import ComponentTransfer
import ComponentLift
import ComponentSize

/-! The number of components and the size of any specified component
in the graph of actual perfect matchings, under short alternating cycles. -/
namespace A403080.Reach
open Switch Transfer

variable {P : Spec}

/-- The first available attachment in a piece has no available
predecessor at distance one or two. -/
def First (a : State P) : Prop :=
  normal a = a.s ∧ ∀ z, Valid P a.s z → z < a.y → a.y ≤ z+2 → False

private theorem noEarlier {a : State P} (ha : First a) {z : Nat} (hz : Valid P a.s z)
    (hp : SamePiece (Valid P a.s) a.y z) : a.y ≤ z := by
  by_cases h : z < a.y
  · have h3 : z+2 < a.y := by
      by_cases he : a.y ≤ z+2
      · exact False.elim (ha.2 z hz h he)
      omega
    have eq := hp (a.y-2) (fun h' => ha.2 _ h' (by omega) (by omega))
      (fun h' => ha.2 _ h' (by omega) (by omega))
    omega
  · omega

private theorem uniqueFirst {a b : State P} (ha : First a) (hb : First b)
    (h : SameLabel a b) : a = b := by
  have he := ha.1.symm.trans (h.1.trans hb.1)
  have hp : SamePiece (Valid P a.s) a.y b.y := ha.1 ▸ h.2
  exact State.ext he (Nat.le_antisymm
    (noEarlier ha (he.symm ▸ b.valid) hp)
    (noEarlier hb (he ▸ a.valid) (he ▸ hp.symm)))

private theorem least {A : Nat → Prop} {y : Nat} (hy : A y) :
    ∃ z, A z ∧ ∀ u, A u → z ≤ u := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases h : ∃ z, A z ∧ z < y
    · obtain ⟨z,hz,e⟩ := h
      exact ih z e hz
    · exact ⟨y,hy,fun u hu => Nat.le_of_not_gt fun e => h ⟨u,hu,e⟩⟩

theorem first_representative (a : State P) :
    ∃ b, (First b ∧ SameLabel a b) ∧ ∀ c, (First c ∧ SameLabel a c) → c = b := by
  let A := Valid P (normal a)
  have ha : A a.y := normal_valid a
  obtain ⟨y,⟨hy,hp⟩,low⟩ := least
    (A := fun z => A z ∧ SamePiece A a.y z) (y := a.y) ⟨ha,SamePiece.refl _ _⟩
  obtain ⟨b,by',bs,bn⟩ := attachment_normal a y hy hp
  have hab : SameLabel a b := ⟨(bn.trans bs).symm, by rw [by']; exact hp⟩
  have hb : First b := by
    refine ⟨bn,?_⟩
    rw [bs,by']
    intro z hz hz' close
    have := low z ⟨hz,hp.trans (SamePiece.of_short hy hz close (by omega))⟩
    omega
  exact ⟨b,⟨hb,hab⟩,fun c hc => uniqueFirst hc.1 hb (hc.2.symm.trans hab)⟩

private theorem watchFirst {a : State P} (h : First a) (t : Nat) :
    Watch P a.y t (a.s t) := by
  intro z hz hy dist e
  subst t
  constructor
  · intro valid
    have bound := a.valid.2.1
    by_cases lt : z < a.y
    · exact False.elim (h.2 z ⟨hz,by omega,valid⟩ lt dist)
    omega
  · intro eq
    subst z
    exact a.valid.2.2

private theorem first_words {a : State P} (h : First a) :
    Words P a.y (Len P) 0 (fun _ => 0) a.s := by
  rw [Words, Nat.zero_add]
  refine ⟨fun t ht => (show t = 0 by omega).symm ▸ a.zero, fun t _ => a.bit t,
    a.last,?_,watchFirst h _⟩
  intro t _ _
  refine ⟨watchFirst h _,a.same (t+1),?_⟩
  intro ht
  by_cases he : Two P t ∧ Blocked a t
  · exact .inr he
  · left
    exact (congrFun h.1 t).symm.trans (by simp [normal,ht,he])

private theorem words_first (y : Nat) (lo : 1 ≤ y) (hi : y ≤ P.N)
    (s : Nat → Nat) (hs : Words P y (Len P) 0 (fun _ => 0) s) :
    ∃ a : State P, (First a ∧ a.y = y) ∧ s = a.s := by
  rw [Words, Nat.zero_add] at hs
  obtain ⟨pre,bit,tail,steps,last⟩ := hs
  have watch (z : Nat) (hz : 1 ≤ z) (hy : z ≤ y) (dist : y ≤ z+2) :
      ((z + s (z+P.d-1))%2 = 1 ↔ z = y) := by
    have h := P.size
    have le : z+P.d-1 ≤ Len P := by unfold Len; omega
    by_cases lt : z+P.d-1 < Len P
    · exact (steps _ (by omega) lt).1 z hz hy dist rfl
    · have eq : z+P.d-1 = Len P := by omega
      rw [eq]
      exact last z hz hy dist eq
  have zero : s 0 = 0 := pre 0 (by omega)
  have same (t : Nat) (ht : ¬ P.mark t) : s (t-1) = s t := by
    cases t with
    | zero => rfl
    | succ t =>
      by_cases e : t < Len P
      · exact (steps t (by omega) e).2.1 ht
      · exact (tail t (by omega)).trans (tail (t+1) (by omega)).symm
  let a : State P := {
    s := s, y := y, zero := zero, last := tail, same := same
    bit := fun t => by
      cases t with
      | zero => omega
      | succ k => exact bit _ (by omega)
    valid := ⟨lo,hi,(watch y lo (by omega) (by omega)).mpr rfl⟩ }
  refine ⟨a,⟨⟨?_,?_⟩,rfl⟩,rfl⟩
  · funext t
    unfold normal
    split
    · rename_i test
      have lt : t < Len P := (P.bounds (t+1) test.1.2).2
      exact ((steps t (by omega) lt).2.2 test.1).resolve_right test.2 |>.symm
    · rfl
  · change ∀ z, Valid P s z → z < y → y ≤ z+2 → False
    intro z hz h d
    have := (watch z hz.1 (by omega) d).mp hz.2.2
    omega

noncomputable def componentCount (P : Spec) : Nat :=
  ((List.range P.N).map (fun j => transfer P (j+1) (Len P) 0 0 0)).sum

theorem count_first (P : Spec) : Counts (@First P) (componentCount P) := by
  apply counts_by First State.y P.N (fun y => transfer P y (Len P) 0 0 0)
    (fun a _ => ⟨a.valid.1,a.valid.2.1⟩)
  intro y lo hi
  apply (transfer_counts P y (Len P) 0 (fun _ => 0)).transport
    (R := fun s a => s = a.s)
  constructor
  · exact words_first y lo hi
  · rintro a ⟨ha,e⟩
    subst y
    exact ⟨a.s,first_words ha,rfl⟩
  · rintro s a b _ ⟨_,e⟩ ⟨_,g⟩ h k
    exact State.ext (h.symm.trans k) (e.trans g.symm)
  · exact fun _ _ _ _ _ _ h k => h.trans k.symm

variable {n i h : Nat} {xs : List Nat}

/-- Distinct components are counted as distinct sets of reachable boards. -/
theorem grid_component_count (p : Pattern n i h xs) :
    Counts (fun C : Eligible n i xs → Prop => ∃ a, C = Connected a)
      (componentCount (spec p)) :=
  lift_component_count p (count_first _) first_representative

/-- Cardinality of the set of all complete boards reachable from a. -/
theorem grid_component_size (p : Pattern n i h xs) (a : Eligible n i xs) :
    Counts (fun b : Eligible n i xs => Connected a b)
      (componentSize (profile p a) * ((others n i).map ordinary).prod) :=
  lift_component_size p a (component_size _)

end A403080.Reach
