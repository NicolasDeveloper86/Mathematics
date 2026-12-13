import Init

/-!
Algebra of the four-fewer coefficient. The inputs are the sums from the
written counting argument, not a model of the board. All divisions are in Rat.
No mathlib dependency. Run with Lean 4.36.0.
-/

namespace A403080.FourFewer

def total (f : Rat → Rat) : Nat → Rat
  | 0 => 0
  | m+1 => total f m + f ((m : Rat) + 1)

def F (x : Rat) := 2*(x^2-1)/3
def G (x : Rat) := 2*(x^2-1)*(x^2-4)/15
def S (x : Rat) := 2*x*(x-1)*(2*x+5)/9
def sameLine (x : Rat) := 2*x*(x-1)*(12*x^3+42*x^2+112*x+187)/675
def flank (x : Rat) := (x-1)*(x-2)*(x+3)/18

theorem sumF (n : Nat) : 2 * total F n = S n := by
  induction n with
  | zero => simp [total, S] <;> grind
  | succ m ih =>
    simp only [total, Rat.natCast_add]
    unfold S at *
    unfold F at *
    grind

theorem sumSame (n : Nat) :
    total (fun r => 2*G r - (F r)^2) n = -sameLine n := by
  induction n with
  | zero => simp [total, sameLine] <;> grind
  | succ m ih =>
    simp only [total, Rat.natCast_add, ih]
    unfold sameLine G F
    grind

theorem sumFlank (n : Nat) :
    total (fun r => (r-1)*(r+2)/6) n = flank ((n : Rat)+1) := by
  induction n with
  | zero => simp [total, flank] <;> grind
  | succ m ih =>
    simp only [total, Rat.natCast_add, ih]
    unfold flank
    grind

def pair (x : Rat) := x*(x-1)/2
def Z (x : Rat) := (x+1)*x*(x-1)/6
def P (x : Rat) := Z x * (3*x^2-2)/10
def Q (x : Rat) := Z x * (x^2-4)/20
def H (x : Rat) := x^2*(x^2-1)/12

theorem sumP (n : Nat) :
    total (fun i => (pair i)^2) n = P n := by
  induction n with
  | zero => simp [total, P, Z] <;> grind
  | succ m ih =>
    simp only [total, Rat.natCast_add, ih]
    unfold pair P Z
    grind

theorem sumQ (n : Nat) :
    total (fun i => pair i * pair ((n : Rat)+1-i)) n = Q n := by
  let x : Rat := n
  have partialSum (m : Nat) :
      total (fun i => pair i * pair (x+1-i)) m =
        pair (x+1-m) * Z m + (x-m) * (Z m * ((m : Rat)-2)/4) + Q m := by
    induction m with
    | zero => simp [total, Z, Q] <;> grind
    | succ m ih =>
      simp only [total, Rat.natCast_add, ih]
      unfold pair Q Z
      grind
  have h := partialSum n
  unfold x at h
  rw [h]
  unfold pair
  grind

theorem sumH (n : Nat) :
    total (fun i => i*((n : Rat)-i)^2) n = H n := by
  let x : Rat := n
  have partialSum (m : Nat) :
      total (fun i => i*(x-i)^2) m =
        x^2*m*(m+1)/2 - x*m*(m+1)*(2*m+1)/3 + (m*(m+1)/2 : Rat)^2 := by
    induction m with
    | zero => simp [total] <;> grind
    | succ m ih =>
      simp only [total, Rat.natCast_add, ih]
      grind
  have h := partialSum n
  unfold x at h
  unfold H
  grind

def oddCorrection (x : Rat) := (x-1)*(x+2)*(4*x-23)/180
def evenCorrection (x : Rat) := (x+1)*(4*x^3-5*x^2+5*x-2)/(12*(x-1))

theorem oddCenter (x : Rat) (hx : x ≠ 0) (hp : x+1 ≠ 0) :
    (8*(P x+Q x)-H x-Z x-16*(Z x)^2/x)/(x*(x+1)) = oddCorrection x := by
  unfold P Q H Z oddCorrection
  grind

theorem evenCenter (x : Rat) (hx : x ≠ 0) (hm : x-1 ≠ 0) :
    (2*(2*x-1)^2*(P x-Q x)+(x^2-2*(x-1)^2)*H x)/(x^2*(x-1)^2) =
      evenCorrection x := by
  unfold P Q H Z evenCorrection
  grind (ringSteps := 500000)

-- Starting point after counting the possible coincidences in Section 3.
def expanded (n : Nat) : Rat :=
  let x : Rat := n
  let p := total (fun i => (pair i)^2) n
  let q := total (fun i => pair i * pair (x+1-i)) n
  let h := total (fun i => i*(x-i)^2) n
  (2 * total F n)^2 / 2 + total (fun r => 2*G r - (F r)^2) n
    - total (fun r => (r-1)*(r+2)/6) (n-1)
    + if n % 2 = 1 then
        (8*(p+q)-h-Z x-16*(Z x)^2/x)/(x*(x+1))
      else
        (2*(2*x-1)^2*(p-q)+(x^2-2*(x-1)^2)*h)/(x^2*(x-1)^2)

def closedForm (n : Nat) : Rat :=
  (S n)^2/2 - sameLine n - flank n
    + if n % 2 = 1 then oddCorrection n else evenCorrection n

theorem evaluate (n : Nat) (hn : 2 ≤ n) : expanded n = closedForm n := by
  have hx : (n : Rat) ≠ 0 := by
    intro h
    have he : n = 0 := Rat.natCast_inj.mp (by simpa using h)
    omega
  have hm : (n : Rat)-1 ≠ 0 := by
    intro h
    have h1 : (n : Rat) = 1 := by grind
    have he : n = 1 := Rat.natCast_inj.mp (by simpa using h1)
    omega
  have hp : (n : Rat)+1 ≠ 0 := by grind
  have hs : ((n-1 : Nat) : Rat)+1 = (n : Rat) := by
    have h : n-1+1 = n := by omega
    simpa using congrArg (fun i : Nat => (i : Rat)) h
  unfold expanded closedForm
  dsimp only
  rw [sumF, sumSame, sumFlank, hs, sumP, sumQ, sumH,
      oddCenter n hx hp, evenCenter n hx hm]
  grind

#print axioms evaluate
#print axioms sumF
#print axioms sumSame
#print axioms sumFlank
#print axioms sumP
#print axioms sumQ
#print axioms sumH
#print axioms oddCenter
#print axioms evenCenter

end A403080.FourFewer
