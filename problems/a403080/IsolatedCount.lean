import RunCount

/-!
# Isolated marks

For singleton runs, both pending counts are equal after the first step.
Each interior run contributes one exceptional transition to the sum of the
two seen counts. Only the exposed ends require a separate correction.
-/
namespace A403080.Reach.RunCount

private def push (shorter : Bool) (acc : Nat × List Run) (len : Nat) : Nat × List Run :=
  (acc.1 + len, ⟨acc.1,len,shorter⟩ :: acc.2)

private theorem rank_next (d : Bool) (k : Nat) :
    ((List.replicate k 1).foldl (push d) (1,[])).1 = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', List.foldl_append]
    exact congrArg (· + 1) ih

private theorem runs_next (d : Bool) (k : Nat) :
    runs d (List.replicate (k+1) 1) = ⟨k+1,1,d⟩ :: runs d (List.replicate k 1) := by
  unfold runs
  rw [List.replicate_succ', List.foldl_append, ← rank_next d k]
  rfl

private theorem interior (d : Bool) (rank : Nat) (a : Four) (u : Nat)
    (pending : a.pending = (u,u)) :
    let b := step a ⟨rank,1,d⟩ false false
    b.pending = (u*2,u*2) ∧
    b.seen.1 + b.seen.2 = (a.seen.1 + a.seen.2)*2 + u := by
  have h : (rank - d.toNat)%2 = 0 ∨ (rank - d.toNat)%2 = 1 := by omega
  rcases h with h | h <;>
    simp [step, row, addBoth, get, pending, mode, Mode.R, Mode.L, Mode.D, Mode.C, h] <;>
    omega

private theorem summary (d s : Bool) (k : Nat) :
    let a := scan s false (runs d (List.replicate (k+2) 1))
    a.pending = (2^(k+1),2^(k+1)) ∧
      a.seen.1 + a.seen.2 = (k+5+2*(d && !s).toNat)*2^k := by
  induction k with
  | zero => cases d <;> cases s <;> decide
  | succ k ih =>
    rw [runs_next d (k+2), scan]
    have he : (s && (runs d (List.replicate (k+2) 1)).isEmpty) = false := by
      rw [runs_next d (k+1)]; simp
    rw [he]
    obtain ⟨hp,hs⟩ := interior d (k+3) _ _ ih.1
    refine ⟨?_,?_⟩
    · rw [hp, Nat.pow_succ 2 (k+1)]
    · rw [hs, ih.2, Nat.pow_succ 2 k]
      rw [show k+1+5+2*(d && !s).toNat = (k+5+2*(d && !s).toNat)+1 by omega,
        Nat.add_mul _ 1 (2^k * 2), Nat.one_mul (2^k * 2), Nat.mul_assoc _ (2^k) 2]

private theorem final_step (d t : Bool) (rank : Nat) (odd : rank % 2 = 1) (a : Four)
    (u : Nat) (pending : a.pending = (u,u)) :
    (step a ⟨rank,1,d⟩ false t).seen.2 =
      a.seen.1 + a.seen.2 + (d && !t).toNat * u := by
  have prev : (rank-1)%2 = 0 := by omega
  cases d <;> cases t <;>
    simp [step, row, addBoth, get, pending, mode, Mode.R, Mode.L, Mode.D, Mode.C, odd, prev] <;>
    omega

/-- The exact four-counter value on m odd, isolated marks, m ≥ 3. -/
theorem isolated_count (shorter skipFirst skipLast : Bool) (m : Nat)
    (hm : 3 ≤ m) (odd : m % 2 = 1) :
    count shorter skipFirst skipLast (List.replicate m 1) =
    (m+2+2*((shorter && !skipFirst).toNat + (shorter && !skipLast).toNat)) * 2^(m-3) := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
  have h : noGap skipFirst skipLast (List.replicate (k+3) 1) = false := by
    simp [noGap]
  unfold count
  rw [h, runs_next shorter (k+2), scan]
  have he : (skipFirst && (runs shorter (List.replicate (k+2) 1)).isEmpty) = false := by
    rw [runs_next shorter (k+1)]; simp
  have hs := summary shorter skipFirst k
  rw [he, final_step shorter skipLast (k+3) odd _ _ hs.1, hs.2, Nat.add_sub_cancel,
      Nat.pow_succ 2 k]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  cases shorter <;> cases skipFirst <;> cases skipLast <;> simp <;> omega

/-- The closed form counts distinct feasible label words, each appearing once. -/
theorem isolated_labels (shorter skipFirst skipLast : Bool) (m : Nat)
    (hm : 3 ≤ m) (odd : m % 2 = 1) :
    Counts (Feasible shorter skipFirst skipLast (List.replicate m 1))
      ((m+2+2*((shorter && !skipFirst).toNat + (shorter && !skipLast).toNat)) * 2^(m-3)) := by
  rw [← isolated_count shorter skipFirst skipLast m hm odd]
  exact count_correct _ _ _ _

end A403080.Reach.RunCount
