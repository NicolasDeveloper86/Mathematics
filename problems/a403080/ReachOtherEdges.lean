import ReachOne
import ReachOrdinary
import ReachGridLines

/-!
Exact changed edges on an ordinary block. The two crossing edges are
indexed by their target positions on the shared even line. Each such
target determines the unique source on its odd line.
-/
namespace A403080.Reach

variable {n i k : Nat} {xs : List Nat} {b c : Board n} {u v : Block}

def outsideEdges (k : Nat) (b c : Board n) : Token → Prop
  | .x t _ => t = 0 ∧ (b.extract (shortIndex n k)).2.1.1.headD 0 ≠
      (c.extract (shortIndex n k)).2.1.1.headD 0
  | .y _ => (b.extract (shortIndex n k)).2.1.2 ≠ (c.extract (shortIndex n k)).2.1.2
  | .e t => ¬ (t ∈ b.along (activeAt (shortIndex n k)) ↔
      t ∈ c.along (activeAt (shortIndex n k)))
  | .f t => ¬ (t ∈ b.along (2*shortIndex n k+1) ↔ t ∈ c.along (2*shortIndex n k+1))
  | .u t => ¬ (t ∈ b.along (oppositeAt (shortIndex n k)) ↔
      t ∈ c.along (oppositeAt (shortIndex n k)))

private theorem two_slot_parity (x y t : Nat) :
    cnt [x,y] t % 2 = 1 ↔ min x y ≤ t ∧ t < max x y := by
  change cnt ([x] ++ [y]) t % 2 = 1 ↔ _
  rw [cnt_append, cnt_single, cnt_single]
  split <;> split <;> omega

private theorem two_diff {w x y x' y' t : Nat} {ds es : List Nat}
    (hd : ExactTiles 0 w [x,y] ds) (he : ExactTiles 0 w [x',y'] es) :
    (¬ (t ∈ ds ↔ t ∈ es)) ↔
    ¬ ((min x y ≤ t ∧ t < max x y) ↔ (min x' y' ≤ t ∧ t < max x' y')) := by
  by_cases ht : t ≤ w
  · rw [diag_iff hd ht, diag_iff he ht, ← two_slot_parity, ← two_slot_parity]
    omega
  · have hd' : t ∉ ds := fun hm => ht (Nat.le_of_lt (hd.edge_bounds hm).2)
    have he' : t ∉ es := fun hm => ht (Nat.le_of_lt (he.edge_bounds hm).2)
    have h₁ := (hd.mark_bounds (t := x) (by simp)).2
    have h₂ := (hd.mark_bounds (t := y) (by simp)).2
    have h₃ := (he.mark_bounds (t := x') (by simp)).2
    have h₄ := (he.mark_bounds (t := y') (by simp)).2
    simp only [hd', he', show ¬ t < max x y by omega, show ¬ t < max x' y' by omega,
      and_false]

theorem other_edges (hk : k < n) (hne : k ≠ i/2) (hi : i < 2*n)
    (hb : b.PrescribedMarks i xs) (hc : c.PrescribedMarks i xs)
    (hu : ordinaryLegal (min (2*k+1) (2*n-(2*k+1))) u)
    (hv : ordinaryLegal (min (2*k+1) (2*n-(2*k+1))) v)
    (he : b.marks (2*shortIndex n k+1) = [2*u.1+1] ∧ b.extract (shortIndex n k) = u.2)
    (hf : c.marks (2*shortIndex n k+1) = [2*v.1+1] ∧ c.extract (shortIndex n k) = v.2)
    (t : Token) :
    outsideEdges k b c t ↔ ODiff (growth n (shortIndex n k)) u v t := by
  obtain ⟨hba, hbx, hby⟩ := ordinary_lines hk hne hi hb
  obtain ⟨hca, hcx, hcy⟩ := ordinary_lines hk hne hi hc
  rw [he.2, (ordinary_shape hu).1] at hba hby
  rw [hf.2, (ordinary_shape hv).1] at hca hcy
  rw [he.1] at hbx
  rw [hf.1] at hcx
  cases t with
  | x t s | y s =>
    simp only [outsideEdges, he.2, hf.2]
    rfl
  | e t => exact two_diff hba hca
  | f t => exact one_diff hbx hcx
  | u t => exact one_diff hby hcy

end A403080.Reach
