import RunBridgeBase
import RunBarriers

/-!
# From physical runs to local test bits

A singleton records a side of a break. A double records a nondefault
internal prefix, possible only on one side of a two-mark obstruction.
Longer runs have no variable internal prefix in a standard route.
-/
namespace A403080.Reach.Fast
open RunCount

noncomputable def test (P : Spec) (s : Nat → Nat) (y : Nat) (b : Block) : Bool := by
  classical
  exact if b.run.len = 1 then decide (Barrier P s b.lo ∧ y ≤ b.lo-P.d)
    else decide (b.run.len = 2 ∧ s b.lo ≠ (b.lo-P.d)%2)

def inner (P : Spec) (b : Block) (v : Bool) (t : Nat) : Nat :=
  if b.run.len = 2 ∧ v = true then 1 - ((t-P.d)%2) else (t-P.d)%2

variable {P : Spec} {b : Block} {p r v l : Bool} {t : Nat}

private theorem one_ok (g : Good P b) (a : State P)
    (hp : a.s (b.lo-1) = p.toNat) (hr : a.s b.hi = r.toNat)
    (one : b.run.len = 1) (side : a.y ≤ b.lo-P.d ↔ l = false) :
    (mode b.run p r).ok l v = true ↔ test P a.s a.y b = v := by
  have hi : b.hi = b.lo := by simp [Block.hi,one]
  have so : Solo P b.lo := ⟨g.inside _ (Nat.le_refl _) g.le,g.before,hi ▸ g.after⟩
  have par : (b.lo-P.d)%2 = (b.run.rank-b.run.shorter.toNat)%2 := by
    have := P.bit
    have := g.parity
    have := g.rank
    have := g.pos
    rw [g.shorter]
    omega
  rw [hi] at hr
  have diff : p.toNat ≠ r.toNat ↔ p ≠ r := by cases p <;> cases r <;> decide
  have bar : Barrier P a.s b.lo ↔ p ≠ r ∧ p.toNat = (b.run.rank-b.run.shorter.toNat)%2 := by
    simp only [Barrier,so,true_and,hp,hr,par,diff]
  have result : test P a.s a.y b = true ↔
      (p ≠ r ∧ p.toNat = (b.run.rank-b.run.shorter.toNat)%2) ∧ l = false := by
    simp only [test,one,ite_true,decide_eq_true_eq,bar,side]
  simp only [mode,one,show (1:Nat) ≠ 2 by decide,false_and,ite_false,true_and]
  split
  · next h =>
    have ht : test P a.s a.y b = !l := by
      cases l
      · exact result.mpr ⟨h,rfl⟩
      · exact Bool.eq_false_iff.mpr fun e => Bool.noConfusion (result.mp e).2
    rw [ht]
    cases l <;> cases v <;> decide
  · next h =>
    have zero : test P a.s a.y b = false := Bool.eq_false_iff.mpr fun e => h (result.mp e).1
    cases v <;> simp [Mode.ok,zero]

private theorem not_one_ok (g : Good P b) (h : b.run.len ≠ 1) :
    (mode b.run p r).ok l v = true ↔
    (v = true → b.run.len = 2 ∧ p.toNat = 1-P.d ∧ r.toNat = P.d ∧
      ((b.lo%2 = 1 ∧ l = false) ∨ (b.lo%2 = 0 ∧ l = true))) := by
  simp only [mode,g.shorter,← g.parity,h,false_and,ite_false]
  split
  · next elig =>
    split
    · next even =>
      cases l <;> cases v <;> simp [Mode.ok,elig.1,elig.2.1,elig.2.2,even]
    · next ne =>
      have odd : b.lo % 2 = 1 := by omega
      cases l <;> cases v <;> simp [Mode.ok,elig.1,elig.2.1,elig.2.2,odd]
  · next neg =>
    cases v
    · simp [Mode.ok]
    · simp only [Mode.ok,Bool.not_true,Bool.false_eq_true,true_implies,false_iff]
      exact fun h => neg ⟨h.1,h.2.1,h.2.2.1⟩

private theorem exception (g : Good P b) (a : State P) (ha : normal a = a.s)
    (ht : b.lo ≤ t) (hu : t < b.hi) (hne : a.s t ≠ (t-P.d)%2) :
    b.run.len = 2 ∧ t = b.lo ∧ Blocked a t := by
  have it : Internal P t :=
    ⟨g.inside t ht (by omega),g.inside (t+1) (by omega) hu⟩
  have ex : Two P t ∧ Blocked a t := by
    apply Classical.byContradiction
    intro bad
    have e := congrFun ha t
    rw [normal, ite_eq_left ⟨it,bad⟩] at e
    exact hne e.symm
  have lo : t = b.lo := by
    apply Classical.byContradiction
    intro h
    apply ex.1.2.1
    exact ⟨g.inside _ (by omega) (by omega),g.inside _ (by omega) (by omega)⟩
  have hi : b.hi = t+1 := by
    apply Classical.byContradiction
    intro h
    exact ex.1.2.2 ⟨it.2,g.inside _ (by omega) (by omega)⟩
  unfold Block.hi at hi
  exact ⟨by omega,lo,ex.2⟩

theorem local_forward (g : Good P b) (a : State P) (ha : normal a = a.s)
    (hp : a.s (b.lo-1) = p.toNat) (hr : a.s b.hi = r.toNat)
    (hl : l = true → b.lo-P.d < a.y) (hh : l = false → a.y ≤ b.hi-P.d) :
    (mode b.run p r).ok l (test P a.s a.y b) = true := by
  by_cases one : b.run.len = 1
  · apply (one_ok g a hp hr one ?_).mpr rfl
    rw [show b.hi = b.lo by simp [Block.hi,one]] at hh
    cases l <;> simp_all
  apply (not_one_ok g one).mpr
  intro hv
  simp only [test,one,ite_false,decide_eq_true_eq] at hv
  have hi : b.hi = b.lo+1 := by simp [Block.hi,hv.1]
  obtain ⟨_,_,e1,e2,es⟩ := exception g a ha (Nat.le_refl _) (by omega) hv.2
  rw [hi] at hr hh
  have := g.pos
  have := P.bit
  refine ⟨hv.1,hp.symm.trans e1,hr.symm.trans e2,?_⟩
  cases l <;> simp at hl hh ⊢ <;> omega

theorem local_inner (g : Good P b) (a : State P) (ha : normal a = a.s)
    (ht : b.lo ≤ t) (hu : t < b.hi) :
    a.s t = inner P b (test P a.s a.y b) t := by
  unfold inner
  split
  · next h =>
    have hi : b.hi = b.lo+1 := by simp [Block.hi,h.1]
    have eq : t = b.lo := by omega
    subst t
    have hv := h.2
    simp only [test,h.1,show (2:Nat) ≠ 1 by decide,ite_false,decide_eq_true_eq] at hv
    have := a.bit b.lo
    omega
  · next h =>
    apply Classical.byContradiction
    intro ne
    obtain ⟨two,rfl,_⟩ := exception g a ha ht hu ne
    exact h ⟨two,by simp [test,two,ne]⟩

theorem local_reverse (g : Good P b) (a : State P)
    (hp : a.s (b.lo-1) = p.toNat) (hr : a.s b.hi = r.toNat)
    (hs : ∀ t, b.lo ≤ t → t < b.hi → a.s t = inner P b v t)
    (hl : l = true → b.hi-P.d < a.y) (hh : l = false → a.y ≤ b.lo-P.d)
    (ho : (mode b.run p r).ok l v = true) :
    test P a.s a.y b = v ∧ ∀ t, b.lo ≤ t → t < b.hi → normal a t = a.s t := by
  by_cases one : b.run.len = 1
  · have hi : b.hi = b.lo := by simp [Block.hi,one]
    refine ⟨(one_ok g a hp hr one ?_).mp ho,fun t ht hu => False.elim (by omega)⟩
    rw [hi] at hl
    cases l <;> simp_all
  have elig := (not_one_ok g one).mp ho
  constructor
  · by_cases two : b.run.len = 2
    · have hi : b.hi = b.lo+1 := by simp [Block.hi,two]
      have eq := hs b.lo (Nat.le_refl _) (by omega)
      cases v
      · simp [test,two,eq,inner]
      · have diff : a.s b.lo ≠ (b.lo-P.d)%2 := by
          simp only [inner,two,and_self,ite_true] at eq
          omega
        simp [test,two,diff]
    · have hv := Bool.eq_false_iff.mpr fun e => two (elig e).1
      simp [test,one,two,hv]
  intro t ht hu
  unfold normal
  split
  · next h =>
    rw [hs t ht hu,inner]
    split
    · next use =>
      obtain ⟨two,hp',hr',dir⟩ := elig use.2
      have hi : b.hi = b.lo+1 := by simp [Block.hi,two]
      have eq : t = b.lo := by omega
      subst t
      apply False.elim
      apply h.2
      refine ⟨⟨h.1,fun prev => g.before prev.1,fun next => g.after ?_⟩,hp.trans hp',?_,?_⟩
      · rw [hi]
        exact next.2
      · rw [← hi]
        exact hr.trans hr'
      · rcases dir with ⟨odd,side⟩|⟨even,side⟩
        · exact Or.inl ⟨odd,hh side⟩
        · have := hl side
          have := g.pos
          have := P.bit
          exact Or.inr ⟨even,by omega⟩
    · rfl
  · rfl

end A403080.Reach.Fast
