import ReachNormal

/-!
# An executable finite component label

Scan the physical positions on X for the normal prefix vector. Then
search downwards for the first of two consecutive forbidden attachment
positions below y. Zero means there is no such positive position.
-/
namespace A403080.Reach

private def rawNormal (d : Nat) (mark : Nat → Prop) [DecidablePred mark]
    (s : Nat → Nat) (y t : Nat) : Nat :=
  let inside := fun j => mark j ∧ mark (j+1)
  letI : DecidablePred inside := fun j => by dsimp [inside]; infer_instance
  if inside t ∧ ¬ ((inside t ∧ ¬ inside (t-1) ∧ ¬ inside (t+1)) ∧
      s (t-1) = 1-d ∧ s (t+1) = d ∧
      ((t%2 = 1 ∧ y ≤ t-d) ∨ (t%2 = 0 ∧ t-d+2 ≤ y)))
  then (t-d)%2 else s t

private def lastPair (A : Nat → Prop) [DecidablePred A] : Nat → Nat
  | 0 => 0
  | k+1 => if ¬ A (k+1) ∧ ¬ A (k+2) then k+1 else lastPair A k

private def search (N d : Nat) (s : Nat → Nat) (y : Nat) : Nat :=
  lastPair (fun q => 1 ≤ q ∧ q ≤ N ∧ (q + s (q+d-1))%2 = 1) (y-2)

/-- The input s is the prefix parity through physical position t on X.
The caller supplies legal data. The theorem below certifies the result
for every state of the matching model. -/
def rawLabel (N d : Nat) (mark : Nat → Prop) [DecidablePred mark]
    (s : Nat → Nat) (y : Nat) : List Nat × Nat :=
  let c := rawNormal d mark s y
  ((List.range (N-1+2*d)).map (fun j => c (j+1)), search N d c y)

variable {P : Spec}

def finiteLabel [DecidablePred P.mark] (a : State P) : List Nat × Nat :=
  rawLabel P.N P.d P.mark a.s a.y

private theorem rawNormal_eq [DecidablePred P.mark] (a : State P) :
    rawNormal P.d P.mark a.s a.y = normal a := by
  funext t
  unfold rawNormal normal Internal Two Blocked
  dsimp only
  split <;> split <;> first | rfl | contradiction

private theorem pair_spec (A : Nat → Prop) [DecidablePred A] (k : Nat) :
    lastPair A k ≤ k ∧
    (0 < lastPair A k → ¬ A (lastPair A k) ∧ ¬ A (lastPair A k+1)) ∧
    ∀ q, q ≤ k → ¬ A q → ¬ A (q+1) → q ≤ lastPair A k := by
  induction k with
  | zero => simp [lastPair]
  | succ k ih =>
    rw [lastPair]
    split
    · next h => exact ⟨Nat.le_refl _, fun _ => h, fun _ hq _ _ => hq⟩
    · next h =>
      refine ⟨by omega, ih.2.1, ?_⟩
      intro q hq hu hv
      have ne : q ≠ k+1 := by rintro rfl; exact h ⟨hu,hv⟩
      exact ih.2.2 q (by omega) hu hv

private theorem search_iff {s : Nat → Nat} {x y : Nat} (hx : Valid P s x) (hy : Valid P s y) :
    search P.N P.d s x = search P.N P.d s y ↔ SamePiece (Valid P s) x y := by
  let A (q : Nat) := 1 ≤ q ∧ q ≤ P.N ∧ (q + s (q+P.d-1))%2 = 1
  letI : DecidablePred A := fun q => by dsimp [A]; infer_instance
  change lastPair A (x-2) = lastPair A (y-2) ↔ SamePiece A x y
  have px := pair_spec A (x-2)
  have py := pair_spec A (y-2)
  constructor
  · intro eq q hq hk
    by_cases hz : q = 0
    · subst q
      have hn : x ≠ 1 := by rintro rfl; exact hk hx
      have hm : y ≠ 1 := by rintro rfl; exact hk hy
      have := hx.1
      have := hy.1
      omega
    have mx := px.2.2 q
    have my := py.2.2 q
    constructor
    · intro h
      have := mx (by omega) hq hk
      omega
    · intro h
      have := my (by omega) hq hk
      omega
  · intro h
    apply Nat.le_antisymm
    · by_cases hp : 0 < lastPair A (x-2)
      · obtain ⟨hu,hv⟩ := px.2.1 hp
        have := (h _ hu hv).mp (by omega)
        exact py.2.2 _ (by omega) hu hv
      · omega
    · by_cases hp : 0 < lastPair A (y-2)
      · obtain ⟨hu,hv⟩ := py.2.1 hp
        have := (h _ hu hv).mpr (by omega)
        exact px.2.2 _ (by omega) hu hv
      · omega

private theorem vector_iff (a b : State P) :
    (List.range (P.N-1+2*P.d)).map (fun j => normal a (j+1)) =
    (List.range (P.N-1+2*P.d)).map (fun j => normal b (j+1)) ↔ normal a = normal b := by
  rw [List.map_inj_left]
  constructor
  · intro h
    funext t
    by_cases hz : t = 0
    · subst t
      have hn : ¬ Internal P 0 := fun m => by have := (P.bounds _ m.1).1; omega
      simp only [normal, hn, false_and, ite_false, a.zero, b.zero]
    by_cases ht : t ≤ P.N-1+2*P.d
    · simpa only [Nat.sub_add_cancel (show 1 ≤ t by omega)] using
        h (t-1) (List.mem_range.mpr (by omega))
    · have hn : ¬ Internal P t := fun m => ht (P.bounds _ m.1).2
      simp only [normal, hn, false_and, ite_false, a.last t (by omega), b.last t (by omega)]
  · intro h j _
    exact congrFun h (j+1)

theorem finiteLabel_iff [DecidablePred P.mark] (a b : State P) :
    finiteLabel a = finiteLabel b ↔ SameLabel a b := by
  simp only [finiteLabel,rawLabel,rawNormal_eq,Prod.mk.injEq,vector_iff,SameLabel]
  apply and_congr_right
  intro h
  rw [← h]
  exact search_iff (normal_valid a) (h.symm ▸ normal_valid b)

end A403080.Reach
