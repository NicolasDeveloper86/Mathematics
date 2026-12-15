import Init

/-!
# Reversible switches with local enabling predicates

A site can be set to any symbol when its neighbors permit an update.
The alphabet may be infinite. A stable set contains every site that
could be enabled by changing just the sites already in that set.
Mobile is the least such set, an optimistic closure until proved exact.
-/
namespace SwitchNet

structure Net (V A : Type) where
  adj : V → V → Prop
  sym : ∀ u v, adj u v → adj v u
  irr : ∀ u, ¬ adj u u
  on : V → (V → A) → Prop
  locality : ∀ {i x y}, (∀ j, adj i j → x j = y j) → on i x → on i y

variable {V A : Type} {M : Net V A} {x y z : V → A} {S F D : V → Prop}
  {v w : V} {k m : Nat}

def Apart (w : V) (x y : V → A) := ∀ j, j ≠ w → x j = y j

theorem Apart.reverse (h : Apart w x y) : Apart w y x :=
  fun i hi => (h i hi).symm

theorem after (h : M.on w x) (e : Apart w x y) : M.on w y :=
  M.locality (fun j hj => e j (by intro eq; subst j; exact M.irr w hj)) h

/-- A route of at most k individual updates, never updating outside S. -/
inductive Route (M : Net V A) (S : V → Prop) : (V → A) → (V → A) → Nat → Prop where
  | refl {x : V → A} {k : Nat} : Route M S x x k
  | step {v : V} {x y : V → A} : S v → M.on v x → Apart v x y → Route M S x y 1
  | join {x y z : V → A} {k m n : Nat} : Route M S x y k → Route M S y z m →
      k + m ≤ n → Route M S x z n

theorem Route.rev (p : Route M S x y k) : Route M S y x k := by
  induction p with
  | refl => exact .refl
  | step s h e => exact .step s (after h e) e.reverse
  | join _ _ _ ih jh => exact .join jh ih (by omega)

theorem Route.enlarge (p : Route M S x y k) (le : ∀ i, S i → D i) :
    Route M D x y k := by
  induction p with
  | refl => exact .refl
  | step s h e => exact .step (le _ s) h e
  | join _ _ b ih jh => exact .join ih jh b

theorem Route.fixed (p : Route M S x y k) (h : ¬ S v) : x v = y v := by
  induction p with
  | refl => rfl
  | @step i _ _ s _ e => exact e v (by rintro rfl; contradiction)
  | join _ _ _ ih jh => exact ih.trans jh

def Stable (M : Net V A) (S : V → Prop) (x : V → A) (F : V → Prop) : Prop :=
  ∀ i, S i → ∀ z, (∀ j, ¬ (S j ∧ F j) → x j = z j) → M.on i z → F i

/-- All of S can enter the closure with the exterior held fixed. -/
def Free (M : Net V A) (S : V → Prop) (x : V → A) : Prop :=
  ∀ F, Stable M S x F → ∀ i, S i → F i

def Mobile (M : Net V A) (x : V → A) (i : V) : Prop :=
  ∀ F, Stable M (fun _ => True) x F → F i

theorem Stable.seeds (h : Stable M S x F) (s : S v) (e : M.on v x) : F v :=
  h v s x (fun _ _ => rfl) e

theorem Stable.along (h : Stable M S x F) (p : Route M S x y k) :
    Stable M S y F ∧ ∀ j, ¬ F j → x j = y j := by
  induction p with
  | refl => exact ⟨h,fun _ _ => rfl⟩
  | @step i x y s g e =>
    have fi := h.seeds s g
    refine ⟨?_,fun j hj => e j (by rintro rfl; contradiction)⟩
    intro u su z hz a
    exact h _ su z (fun j hj => (e j (by rintro rfl; exact hj ⟨s,fi⟩)).trans (hz j hj)) a
  | join _ _ _ ih jh =>
    obtain ⟨h1,e1⟩ := ih h
    obtain ⟨h2,e2⟩ := jh h1
    exact ⟨h2,fun i hi => (e1 i hi).trans (e2 i hi)⟩

theorem Free.along (h : Free M S x) (p : Route M S x y k) : Free M S y :=
  fun F g => h F (g.along p.rev).1

theorem Free.start (h : Free M S x) (s : S v) : ∃ i, S i ∧ M.on i x := by
  apply Classical.byContradiction
  intro bad
  refine h (fun _ => False) ?_ v s
  intro i si z hz a
  have e : x = z := funext fun j => hz j (by simp)
  exact bad ⟨i,si,e.symm ▸ a⟩

theorem mobile_stable (M : Net V A) (x : V → A) :
    Stable M (fun _ => True) x (Mobile M x) := by
  intro i _ z hz a F h
  exact h i trivial z (fun j hj => hz j fun e => hj ⟨trivial,e.2 F h⟩) a

theorem mobile_free (M : Net V A) (x : V → A) : Free M (Mobile M x) x := by
  intro F h i hi
  refine hi (fun j => Mobile M x j ∧ F j) ?_ |>.2
  intro u _ z hz a
  have hu := mobile_stable M x u trivial z (fun j hj => hz j (fun e => hj ⟨trivial,e.2.1⟩)) a
  exact ⟨hu,h u hu z (fun j hj => hz j fun e => hj e.2) a⟩

/-- A common value at w never disables a neighbor in D. -/
def Helpful (M : Net V A) (w : V) (D : V → Prop) (c : A) : Prop :=
  ∀ i, D i → M.adj w i → ∀ x y, Apart w x y → y w = c → M.on i x → M.on i y

/-- Hold w at a helpful symbol and restrict the work to D. Only w
may connect D to another part of S. -/
theorem Free.restrict (h : Free M S x) (sub : ∀ i, D i → S i)
    (out : ¬ D w)
    (cut : ∀ i, D i → ∀ j, M.adj i j → S j → j ≠ w → D j)
    (useful : Helpful M w D (x w)) : Free M D x := by
  classical
  intro F stable i di
  have ext : Stable M S x (fun j => D j → F j) := by
    intro v _ z hz active dv
    let u := fun j => if j = w then x w else z j
    have change : Apart w z u := fun j ne => by simp [u,ne]
    have still : M.on v u := by
      by_cases connected : M.adj w v
      · exact useful v dv connected z u change (by simp [u]) active
      apply M.locality _ active
      intro j adj
      exact change j (by rintro rfl; exact connected (M.sym _ _ adj))
    let b := fun j => if D j then z j else x j
    apply stable v dv b
    · intro j hj
      by_cases dj : D j
      · have no : ¬ (S j ∧ (D j → F j)) := fun e => hj ⟨dj,e.2 dj⟩
        simpa [b,dj] using hz j no
      simp [b,dj]
    · apply M.locality _ still
      intro j adj
      by_cases eq : j = w
      · subst j
        simp [u,b,out]
      rw [← change j eq]
      by_cases dj : D j
      · simp [b,dj]
      have ns : ¬ S j := fun sj => dj (cut v dv j adj sj eq)
      simpa [b,dj] using (hz j (fun e => ns e.1)).symm
  exact h _ ext i (sub i di) di

end SwitchNet
