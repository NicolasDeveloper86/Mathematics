import DiagonalGrid

/-!
# The attachment test for a prescribed route

Keep the original edge and coverage tests. The active targets are determined
by the strictly increasing source list and the opposite attachment y. This
file proves the test constructively by filling targets in order.
-/

namespace A403080.Switch

def Active (r : Nat) (l : Bool) (us : List Nat) (y : Nat) (vs : List Nat) : Prop :=
  Linked l us vs ∧ ∃ i, i ≤ vs.length ∧ Cover 0 (lineSize r l) (vs.insertIdx i y)

def Valid (r : Nat) (l : Bool) (us : List Nat) (y : Nat) : Prop :=
  1 ≤ y ∧ y ≤ lineSize r l ∧
    (y + (us.filter (fun t => decide (t - (if l then 0 else 1) < y))).length)%2=1

private theorem cover_step (p w v : Nat) (vs : List Nat) :
    Cover p w (v::vs) ↔ p < v ∧ (p+v)%2=1 ∧ Cover v w vs := by
  rw [cover_iff, gaps, cover_iff]
  apply and_congr_right
  intro hlt
  apply and_congr_left
  intro _
  omega

private theorem cover_limit {a w : Nat} {xs : List Nat}
    (h : Cover a w xs) : a ≤ w := by
  induction h <;> omega

private theorem before_attach {p w y i : Nat} {vs : List Nat}
    (hi : i ≤ vs.length) (hc : Cover p w (vs.insertIdx i y)) : p < y ∧ y ≤ w := by
  induction vs generalizing i p with
  | nil =>
    have : i = 0 := by simpa using hi
    subst i
    change Cover p w [y] at hc
    rw [cover_step, cover_iff, gaps] at hc
    omega
  | cons v vs ih =>
    cases i with
    | zero =>
      change Cover p w (y :: v :: vs) at hc
      rw [cover_step] at hc
      exact ⟨hc.1, cover_limit hc.2.2⟩
    | succ i =>
      rw [List.insertIdx_succ_cons, cover_step] at hc
      have hy := ih (Nat.le_of_succ_le_succ hi) hc.2.2
      omega

/-- The unique candidate of parity opposite to the preceding target. -/
private def nextTarget (l : Bool) (p t : Nat) : Nat :=
  target l (decide (p%2=0)) t

private theorem next_spec (l : Bool) (p t : Nat) (ht : 0 < t) (v : Nat) :
    ((v=t ∨ v=shifted l t) ∧ (p+v)%2=1) ↔ v = nextTarget l p t := by
  unfold nextTarget
  rw [← target_unique l _ t v ht]
  by_cases he : p%2=0 <;> simp [he, parityBit] <;> omega

private theorem next_bounds (l : Bool) (p t : Nat) (ht : 0 < t) :
    t-(if l then 0 else 1) ≤ nextTarget l p t ∧
    nextTarget l p t ≤ t-(if l then 0 else 1)+1 := by
  have h := ((next_spec l p t ht _).mpr rfl).1
  cases l <;> simp [shifted] at * <;> omega

private def finish (l : Bool) (p : Nat) : List Nat → List Nat
  | [] => []
  | t::ts => let v := nextTarget l p t; v :: finish l v ts

private theorem finish_spec (r : Nat) (l : Bool) (p left : Nat) (us vs : List Nat)
    (hb : InBounds r left us) (hp : p ≤ left + if l then 1 else 0)
    (ho : (p+us.length)%2=0) :
    (Linked l us vs ∧ Cover p (lineSize r l) vs) ↔ vs = finish l p us := by
  induction us generalizing p left vs with
  | nil =>
    change left < 2*r at hb
    cases vs with
    | nil =>
      rw [cover_iff, gaps]
      cases l <;> simp [lineSize, Linked, finish] at * <;> omega
    | cons v vs => simp [Linked, finish]
  | cons t ts ih =>
    obtain ⟨hlt, hts⟩ := hb
    have ht : 0 < t := by omega
    have hpar := ((next_spec l p t ht _).mpr rfl).2
    have hbound := next_bounds l p t ht
    have hp' : p < nextTarget l p t ∧ nextTarget l p t ≤ t + if l then 1 else 0 := by
      cases l <;> simp at * <;> omega
    simp only [List.length_cons] at ho
    cases vs with
    | nil => simp [Linked, finish]
    | cons v vs =>
      rw [Linked, cover_step, finish, List.cons.injEq]
      have hnext := ih _ t vs hts hp'.2 (by omega)
      have hchar := next_spec l p t ht v
      constructor
      · rintro ⟨⟨hadj, hrest⟩, _, hpar', hc⟩
        have hev := hchar.mp ⟨hadj, hpar'⟩
        subst v
        exact ⟨rfl, hnext.mp ⟨hrest, hc⟩⟩
      · rintro ⟨rfl, hv⟩
        obtain ⟨hrest,hc⟩ := hnext.mpr hv
        exact ⟨⟨(hchar.mpr rfl).1, hrest⟩,hp'.1,hpar,hc⟩

private def Pending (r : Nat) (l : Bool) (p : Nat)
    (us : List Nat) (y : Nat) (vs : List Nat) : Prop :=
  Linked l us vs ∧ ∃ i, i ≤ vs.length ∧ Cover p (lineSize r l) (vs.insertIdx i y)

private theorem not_before (r : Nat) (l : Bool) (p t y : Nat) (ts vs : List Nat)
    (h : y ≤ t - (if l then 0 else 1)) :
    Pending r l p (t :: ts) y vs ↔
    p < y ∧ (p+y)%2=1 ∧ Linked l (t::ts) vs ∧ Cover y (lineSize r l) vs := by
  constructor
  · rintro ⟨hl, i, hi, hc⟩
    cases i with
    | zero =>
      change Cover p _ (y :: vs) at hc
      rw [cover_step] at hc
      exact ⟨hc.1, hc.2.1, hl, hc.2.2⟩
    | succ i =>
      cases vs with
      | nil => simp at hi
      | cons v vs =>
        rw [List.insertIdx_succ_cons, cover_step] at hc
        have hlt := (before_attach (Nat.le_of_succ_le_succ hi) hc.2.2).1
        have hv := hl.1
        cases l <;> simp [shifted] at hv h <;> omega
  · rintro ⟨hp, hpar, hl, hc⟩
    exact ⟨hl, 0, Nat.zero_le _, (cover_step _ _ _ _).mpr ⟨hp,hpar,hc⟩⟩

private theorem is_before (r : Nat) (l : Bool) (p t y : Nat) (ts vs : List Nat)
    (ht : 0 < t) (hp : p < nextTarget l p t) (h : t-(if l then 0 else 1) < y) :
    Pending r l p (t :: ts) y vs ↔
    ∃ ws, vs = nextTarget l p t :: ws ∧ Pending r l (nextTarget l p t) ts y ws := by
  constructor
  · rintro ⟨hl, i, hi, hc⟩
    cases vs with
    | nil => contradiction
    | cons v ws =>
      obtain ⟨hadj, hrest⟩ := hl
      cases i with
      | zero =>
        change Cover p _ (y :: v :: ws) at hc
        rw [cover_step,cover_step] at hc
        have hv := hc.2.2.1
        cases l <;> simp [shifted] at hadj h <;> omega
      | succ i =>
        rw [List.insertIdx_succ_cons, cover_step] at hc
        have hev := (next_spec l p t ht v).mp ⟨hadj,hc.2.1⟩
        subst v
        exact ⟨ws,rfl,hrest,i,Nat.le_of_succ_le_succ hi,hc.2.2⟩
  · rintro ⟨ws,rfl,hrest,i,hi,hc⟩
    obtain ⟨ha,hpar⟩ := (next_spec l p t ht _).mpr rfl
    refine ⟨⟨ha,hrest⟩,i+1,Nat.succ_le_succ hi,?_⟩
    rw [List.insertIdx_succ_cons, cover_step]
    exact ⟨hp,hpar,hc⟩

private def earlier (l : Bool) (y : Nat) (t : Nat) : Bool :=
  decide (t - (if l then 0 else 1) < y)

private theorem empty_after (r : Nat) (l : Bool) (y left : Nat) (ts : List Nat)
    (hb : InBounds r left ts) (h : y ≤ left + if l then 1 else 0) :
    ts.filter (earlier l y) = [] := by
  induction ts generalizing left with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨hlt,hts⟩ := hb
    have hno : earlier l y t = false := by
      unfold earlier
      cases l <;> simp at h ⊢ <;> omega
    simp only [List.filter_cons, hno, Bool.false_eq_true, ↓reduceIte]
    apply ih t hts
    omega

/-- Construct the active target list by processing sources until the
    attachment comes next, then finishing the remaining chain. -/
def activeTargets (l : Bool) (y p : Nat) : List Nat → List Nat
  | [] => []
  | t::ts => if t-(if l then 0 else 1) < y then
               let v := nextTarget l p t
               v :: activeTargets l y v ts
             else finish l y (t::ts)


private theorem pending_spec (r : Nat) (l : Bool) (y p left : Nat) (us vs : List Nat)
    (hb : InBounds r left us) (hp : p ≤ left + if l then 1 else 0)
    (ho : (p+us.length)%2=1) :
    Pending r l p us y vs ↔ p < y ∧ y ≤ lineSize r l ∧
      (p + y + (us.filter (earlier l y)).length)%2=1 ∧
      vs = activeTargets l y p us := by
  induction us generalizing p left vs with
  | nil =>
    cases vs with
    | cons v vs => simp [Pending, Linked, activeTargets]
    | nil =>
      constructor
      · rintro ⟨_, i, hi, hc⟩
        have : i=0 := by simpa using hi
        subst i
        change Cover p (lineSize r l) [y] at hc
        rw [cover_step, cover_iff, gaps] at hc
        exact ⟨hc.1,hc.2.2.1,hc.2.1,rfl⟩
      · rintro ⟨hp',hy,hpar,_⟩
        refine ⟨True.intro,0,Nat.zero_le _,?_⟩
        change Cover p (lineSize r l) [y]
        rw [cover_step, cover_iff, gaps]
        have hw : lineSize r l%2=0 := by cases l <;> simp [lineSize] <;> omega
        simp only [List.filter_nil,List.length_nil] at hpar ho
        omega
  | cons t ts ih =>
    obtain ⟨hlt,hts⟩ := hb
    have ht : 0<t := by omega
    simp only [List.length_cons] at ho
    by_cases h : t-(if l then 0 else 1)<y
    · have hpar := ((next_spec l p t ht _).mpr rfl).2
      have hbound := next_bounds l p t ht
      have hp' : p < nextTarget l p t ∧ nextTarget l p t ≤ t + if l then 1 else 0 := by
        cases l <;> simp at * <;> omega
      have hf : earlier l y t = true := by simp [earlier,h]
      rw [is_before r l p t y ts vs ht hp'.1 h, List.filter_cons,
          ite_eq_left hf, List.length_cons, activeTargets, ite_eq_left h]
      constructor
      · rintro ⟨ws,rfl,hpend⟩
        obtain ⟨hv, hy, hypar, rfl⟩ := (ih _ t ws hts hp'.2 (by omega)).mp hpend
        exact ⟨by omega,hy,by omega,rfl⟩
      · rintro ⟨hpy,hy,hyp,rfl⟩
        refine ⟨activeTargets l y (nextTarget l p t) ts,rfl,?_⟩
        apply (ih _ t _ hts hp'.2 (by omega)).mpr
        refine ⟨?_, hy, by omega,rfl⟩
        by_cases he : nextTarget l p t = y
        · have hempty := empty_after r l y t ts hts (by omega)
          rw [hempty, List.length_nil] at hyp
          omega
        · omega
    · have hyl : y ≤ t - (if l then 0 else 1) := by omega
      have hbleft : InBounds r (t-1) (t::ts) := ⟨by omega, hts⟩
      have hp0 : y ≤ t-1 + if l then 1 else 0 := by cases l <;> simp at * <;> omega
      have hempty := empty_after r l y (t-1) (t::ts) hbleft hp0
      rw [not_before r l p t y ts vs hyl, hempty, List.length_nil, Nat.add_zero,
          activeTargets, ite_eq_right h]
      constructor
      · rintro ⟨hlt',hypar,hlink,hc⟩
        have hy := cover_limit hc
        exact ⟨hlt',hy,hypar,(finish_spec r l y (t-1) (t::ts) vs hbleft hp0
          (by rw [List.length_cons]; omega)).mp ⟨hlink,hc⟩⟩
      · rintro ⟨hlt',hy,hypar,he⟩
        exact ⟨hlt',hypar,(finish_spec r l y (t-1) (t::ts) vs hbleft hp0
          (by rw [List.length_cons]; omega)).mpr he⟩


/-- For a valid opposite attachment the source positions force every target. -/
theorem active_spec (r : Nat) (l : Bool) (us : List Nat) (y : Nat)
    (hb : InBounds r 0 us) (ho : us.length%2=1) (vs : List Nat) :
    Active r l us y vs ↔ Valid r l us y ∧ vs = activeTargets l y 0 us := by
  have h := pending_spec r l y 0 0 us vs hb (by omega) (by simpa using ho)
  simp only [Nat.zero_add] at h
  simp only [Valid, and_assoc]
  exact h

/-- An attachment is possible precisely when its rank satisfies the parity test. -/
theorem active_iff (r : Nat) (l : Bool) (us : List Nat) (y : Nat)
    (hb : InBounds r 0 us) (ho : us.length%2=1) :
    (∃ vs, Active r l us y vs) ↔ Valid r l us y := by
  constructor
  · rintro ⟨vs, ha⟩
    exact ((active_spec r l us y hb ho vs).mp ha).1
  · intro hv
    exact ⟨_, (active_spec r l us y hb ho _).mpr ⟨hv, rfl⟩⟩

theorem active_unique (r : Nat) (l : Bool) (us : List Nat) (y : Nat)
    (hb : InBounds r 0 us) (ho : us.length%2=1)
    (v w : List Nat) (a : Active r l us y v) (b : Active r l us y w) :
    v = w := by
  have ha := ((active_spec r l us y hb ho v).mp a).2
  have hb' := ((active_spec r l us y hb ho w).mp b).2
  exact ha.trans hb'.symm

end A403080.Switch
