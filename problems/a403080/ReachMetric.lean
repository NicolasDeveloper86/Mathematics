import ReachGridLines
import ReachOne
import ReachIncidence
import ReachCoordinates

/-!
Index the actual edges lost and gained inside the affected four lines.
Two tokens indicate a replaced crossing, one for its old and one for its
new edge. Diagonal tokens refer to literal membership of the stored edge
at that position. The comparison below derives the local formulas.
-/
namespace A403080.Reach
open Switch

variable {n i h t : Nat} {xs : List Nat} {b c : Board n}

def commonX (a b : Placement) (t : Nat) : Prop :=
  shared t a.1.1 a.2.1.1 b.1.1 b.2.1.1 ∨ shared t a.1.2 a.2.2 b.1.2 b.2.2

def localEdges (i : Nat) (xs : List Nat) (b c : Board n) : Token → Prop
  | .x t _ => t ∈ xs ∧ ¬ commonX (b.extract i) (c.extract i) t
  | .y _ => (b.extract i).2.1.2 ≠ (c.extract i).2.1.2
  | .e t => ¬ (t-off (grows n i) ∈ b.along (activeAt i) ↔
               t-off (grows n i) ∈ c.along (activeAt i))
  | .f t => ¬ (t-off (!grows n i) ∈ b.along (inactiveAt i) ↔
               t-off (!grows n i) ∈ c.along (inactiveAt i))
  | .u t => ¬ (t ∈ b.along (oppositeAt i) ↔ t ∈ c.along (oppositeAt i))

variable (p : Pattern n i h xs)

include p in
theorem widths :
    width n (activeAt i) + off (grows n i) = width n (2*i+1) + (1-off (grows n i)) ∧
    width n (inactiveAt i) + off (!grows n i) = width n (2*i+1) + (1-off (!grows n i)) := by
  have hl := p.index
  have hr := (rankAt_bounds hl).1
  rw [activeAt, inactiveAt, (across_widths hl).1, (across_widths hl).2, odd_width hl]
  change lineSize (rankAt n i) _ + _ = 2*rankAt n i - 1 + _ ∧
    lineSize (rankAt n i) _ + _ = 2*rankAt n i - 1 + _
  cases grows n i <;> simp [lineSize,off] <;> omega

theorem side_lemmas (a : Local p) :
    a.val.1.1.Nodup ∧ a.val.1.2.Nodup ∧
    (∀ t, t ∈ a.val.1.2 ↔ t ∈ xs ∧ ¬ToE (state p a) t) ∧
    (∀ t, cnt a.val.1.1 t + cnt a.val.1.2 t = cnt xs t) := by
  have hp := a.property.1.perm
  obtain ⟨hu,hv,hd⟩ := List.nodup_append.mp (hp.nodup_iff.mp (pat_bounds p).nodup)
  refine ⟨hu,hv,?_,?_⟩
  · intro t
    rw [state_toE, hp.mem_iff, List.mem_append]
    exact ⟨fun h => ⟨Or.inr h,fun g => hd t g t h rfl⟩,
      fun h => h.1.resolve_left h.2⟩
  · intro t
    rw [cnt_perm hp, cnt_append]

theorem extra (a : Local p) (t : Nat) :
    cnt [a.val.2.1.2] (t-off (grows n i)) = sh (state p a) t := by
  rw [cnt_single,sh]
  have hpos := (state p a).valid.1
  change (if (state p a).y ≤ t-(spec p).d then 1 else 0) = _
  split <;> split <;> omega

theorem evenF (a : Local p) (t : Nat)
    (ht : 0 < t) (hu : t ≤ width n (2*i+1))
    (hF : ExactTiles 0 (width n (inactiveAt i)) a.val.2.2 (b.along (inactiveAt i))) :
    t-off (!grows n i) ∈ b.along (inactiveAt i) ↔ DiagF (state p a) t := by
  obtain ⟨_,hn,hv,hs⟩ := side_lemmas p a
  have hsum := hs t
  have hw := (widths p).2
  have hd : off (!grows n i) + (spec p).d = 1 := by
    change off (!grows n i) + off (grows n i) = 1
    cases grows n i <;> rfl
  have hh : ExactTiles 0 (width n (inactiveAt i)) (a.val.2.2 ++ []) (b.along (inactiveAt i)) :=
    by simpa using hF
  rw [diag_link a.property.2.2.2.1 hn ht hh (by omega), hv, DiagF,
    cnt_total (xs := xs) (fun _ => Iff.rfl) (pat_bounds p).nodup]
  have he : (state p a).s t = cnt a.val.1.1 t % 2 := rfl
  have hz : cnt [] (t-off (!grows n i)) = 0 := rfl
  change _ ↔ (t ∈ xs ∧ _ ∧ _) ∨ (t ∉ xs ∧ _)
  by_cases hm : t ∈ xs
  · obtain ⟨_,_,_,_,hk,_⟩ := (pat_cover p).tiling
    have hr := mark_parity hk hm
    by_cases hE : ToE (state p a) t <;> simp [hm,hE] <;> omega
  · simp [hm]
    omega

theorem evenE (a : Local p) (t : Nat)
    (ht : 0 < t) (hu : t ≤ width n (2*i+1))
    (hE : ExactTiles 0 (width n (activeAt i)) (a.val.2.1.1 ++ [a.val.2.1.2])
      (b.along (activeAt i))) :
    t-off (grows n i) ∈ b.along (activeAt i) ↔ DiagE (state p a) t := by
  have hw := (widths p).1
  rw [diag_link a.property.2.1 (side_lemmas p a).1 ht hE (by omega),
    extra, DiagE, state_toE]
  have he : (state p a).s t = cnt a.val.1.1 t % 2 := rfl
  have hd : (spec p).d = off (grows n i) := rfl
  exact and_congr_right fun _ => by omega

end A403080.Reach
