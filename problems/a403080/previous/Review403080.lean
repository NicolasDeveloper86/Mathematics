import DiagonalGrid

/-!
# Reviewer-side checks for OEIS A403080, Lean 4.36.0

Keep this file separate from the submission. Compile DiagonalGrid.lean to
DiagonalGrid.olean first, then run Lean with this directory on LEAN_PATH.
No third-party packages are needed.

The model below fixes the edges, incidence condition, counting convention,
factorials and mark rules. It uses the same diagonal coordinates as the
submission. Both conversions have to type-check, and both round trips
must be identities. The last five results use the submitted proofs with
these fixed targets. This is a regression test, not a sandbox for untrusted
code or a claim of historical priority.
-/

namespace Review403080

def point (n d t : Nat) := (t + (2*n-d), t + (d-2*n))

def neighbors (p q : Nat × Nat) :=
  (q.1 = p.1 ∧ q.2 = p.2+1) ∨ (p.1 = q.1+1 ∧ p.2 = q.2)

def ends (f : Nat → List (Nat × Nat)) (d : Nat) :=
  (f (d-1)).map Prod.snd ++ (f d).map Prod.fst

/-- Crossing edges go right or up. Each diagonal edge joins consecutive
positions on a line. Every vertex is incident to exactly one edge.
The ordering gives each set of edges a single representation. -/
structure Matching (n : Nat) where
  cross : Nat → List (Nat × Nat)
  diag : Nat → List Nat
  sortedCross : ∀ d, (cross d).Pairwise (fun p q => p.1 < q.1)
  sortedDiag : ∀ d, (diag d).Pairwise (· < ·)
  grid : ∀ d, ∀ p ∈ cross d, neighbors (point n d p.1) (point n (d+1) p.2)
  degree : ∀ d t, (ends cross d).count t + (diag d).count t + (diag d).count (t-1) =
    if 0 < t ∧ t ≤ min d (4*n-d) then 1 else 0

variable {n : Nat}

def readBoard (b : A403080.Board n) : Matching n :=
  ⟨b.across, b.along, b.across_order, b.along_order, b.adjacent, b.exactTiles⟩

def writeBoard (m : Matching n) : A403080.Board n :=
  ⟨m.cross, m.diag, m.sortedCross, m.sortedDiag, m.grid, m.degree⟩

theorem read_write (m : Matching n) : readBoard (writeBoard m) = m := rfl
theorem write_read (b : A403080.Board n) : writeBoard (readBoard b) = b := rfl

def cardinal (P : Matching n → Prop) (c : Nat) : Prop :=
  ∃ ms : List (Matching n), ms.Nodup ∧ (∀ m, m ∈ ms ↔ P m) ∧ ms.length = c

private theorem transfer {P : Matching n → Prop} {c : Nat}
    (h : A403080.Counts (fun b => P (readBoard b)) c) : cardinal P c := by
  obtain ⟨bs, hn, hm, hl⟩ := h
  refine ⟨bs.map readBoard, ?_, ?_, by rw [List.length_map, hl]⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ hn
    intro a b hab he
    exact hab (congrArg writeBoard he)
  · intro m
    constructor
    · intro hmem
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmem
      exact (hm b).mp hb
    · intro hp
      exact List.mem_map.mpr ⟨writeBoard m, (hm _).mpr hp, rfl⟩

def diagonals (m : Matching n) := ((List.range (4*n)).map fun d => (m.diag d).length).sum

def fact : Nat → Nat
  | 0 => 1
  | k+1 => fact k * (k+1)

def top (n : Nat) := fact (n-n%2) * fact (n+n%2)

private theorem top_eq (n : Nat) : top n = A403080.M n := by
  have agree (k : Nat) : fact k = A403080.factorial k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [fact, ih, A403080.factorial_succ]
  rw [top, agree, agree, A403080.M]

def marks (m : Matching n) (i : Nat) := (ends m.cross (2*i+1)).mergeSort

def prescribed (i : Nat) (xs : List Nat) (m : Matching n) : Prop :=
  marks m i = xs ∧ ∀ j, j < 2*n → j ≠ i → (marks m j).length = 1

def valid (n i : Nat) (xs : List Nat) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ j (hj : j < xs.length),
    1 ≤ xs[j] ∧ xs[j] ≤ min (2*i+1) (4*n-(2*i+1)) ∧ xs[j]%2 = (j+1)%2

theorem maximum (n : Nat) :
    cardinal (fun m : Matching n => diagonals m = 2*(n*(n-1))) (top n) := by
  rw [top_eq]
  apply transfer
  exact A403080.maximum n

theorem uniform (n i h : Nat) (xs : List Nat) (hi : i < 2*n)
    (hl : xs.length = 2*h+1) (hv : valid n i xs) :
    cardinal (prescribed (n := n) i xs) (4^h * top n / min (i+1) (2*n-i)) := by
  rw [top_eq]
  apply transfer
  exact A403080.uniform n i h xs hi hl hv

theorem uniform_exact (n i h : Nat) (xs : List Nat) (hi : i < 2*n)
    (hl : xs.length = 2*h+1) (hv : valid n i xs) :
    ∃ c, cardinal (prescribed (n := n) i xs) c ∧ min (i+1) (2*n-i)*c = 4^h * top n := by
  rw [top_eq]
  obtain ⟨c, hc, he⟩ := A403080.uniform_exact n i h xs hi hl hv
  refine ⟨c, ?_, he⟩
  apply transfer
  exact hc

theorem penultimate (n : Nat) (hn : 2 ≤ n) :
    cardinal (fun m : Matching n => diagonals m = 2*(n*(n-1)-1))
      (2*n*(n-1)*(2*n+5) * top n / 9) := by
  rw [top_eq]
  apply transfer
  exact A403080.penultimate n hn

theorem penultimate_exact (n : Nat) :
    ∃ c, cardinal (fun m : Matching n => diagonals m + 2 = 2*n*(n-1)) c ∧
      9*c = 2*n*(n-1)*(2*n+5) * top n := by
  rw [top_eq]
  obtain ⟨c, hc, he⟩ := A403080.penultimate_exact n
  refine ⟨c, ?_, he⟩
  apply transfer
  exact hc

#print axioms maximum
#print axioms uniform
#print axioms uniform_exact
#print axioms penultimate
#print axioms penultimate_exact

end Review403080
