import ReachSupport

/-! Edges are in diagonal coordinates (line, position). A cycle below
is given in edge order. Each two consecutive edges have a common vertex.
Edges alternate between the two matchings and are pairwise distinct. -/
namespace A403080.Reach

def touches (e : Edge) (v : Nat × Nat) : Prop :=
  match e with
  | .inl (d,x,y) => v = (d,x) ∨ v = (d+1,y)
  | .inr (d,x) => v = (d,x) ∨ v = (d,x+1)

def Meet (e f : Edge) : Prop := ∃ v, touches e v ∧ touches f v

theorem Meet.symm {e f : Edge} (h : Meet e f) : Meet f e := by
  obtain ⟨v,he,hf⟩ := h
  exact ⟨v,hf,he⟩

variable {n : Nat}

def Only (a b : Board n) (e : Edge) : Prop := present a e ∧ ¬ present b e

def Neighbors (a b : Board n) : Prop :=
  ∀ e, Only a b e → ∃ f g, f ≠ g ∧ Only b a f ∧ Only b a g ∧
    Meet e f ∧ Meet e g ∧ ∀ z, Only b a z → Meet e z → z = f ∨ z = g

def Exactly (a b : Board n) (l : List Edge) : Prop :=
  l.Nodup ∧ ∀ e, changed (present a) (present b) e ↔ e ∈ l

def CycleFlip (a b : Board n) : Prop :=
  (∃ e f g h, Exactly a b [e,f,g,h] ∧
    Only a b e ∧ Only b a f ∧ Only a b g ∧ Only b a h ∧
    Meet e f ∧ Meet f g ∧ Meet g h ∧ Meet h e) ∨
  (∃ e f g h j k, Exactly a b [e,f,g,h,j,k] ∧
    Only a b e ∧ Only b a f ∧ Only a b g ∧ Only b a h ∧ Only a b j ∧ Only b a k ∧
    Meet e f ∧ Meet f g ∧ Meet g h ∧ Meet h j ∧ Meet j k ∧ Meet k e)

end A403080.Reach
