import RunBridgeBase

/-!
# Extracting the maximal runs of a physical prescription

Read the prescribed positions in increasing order. The most recent run
is at the head, so extending it or adding a new singleton takes one
step. We check both the geometry and the ranks used by the counters.
-/

namespace A403080.Reach.Fast

private def extend (d : Bool) (j t : Nat) : List Block → List Block
  | [] => [⟨t, ⟨j, 1, d⟩⟩]
  | b :: bs =>
    if t = b.hi + 1 then
      ⟨b.lo, ⟨b.run.rank, b.run.len + 1, b.run.shorter⟩⟩ :: bs
    else ⟨t, ⟨j, 1, d⟩⟩ :: b :: bs

private def push (d : Bool) (a : Nat × List Block) (t : Nat) : Nat × List Block :=
  (a.1 + 1, extend d a.1 t a.2)

/-- Maximal marked intervals, rightmost first. The rank in a block is the
one-based rank of its first mark in the original list. -/
def blocks (d : Bool) (xs : List Nat) : List Block :=
  (xs.foldl (push d) (1, [])).2

private theorem snoc {C : List Nat → Prop} (nil : C [])
    (step : ∀ xs t, C xs → C (xs ++ [t])) (xs : List Nat) : C xs := by
  suffices ∀ ys : List Nat, C ys.reverse by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons y ys ih => rw [List.reverse_cons]; exact step _ y ih

private theorem push_rank (d : Bool) (xs : List Nat) :
    (xs.foldl (push d) (1, [])).1 = xs.length + 1 := by
  induction xs using snoc with
  | nil => rfl
  | step xs t ih => simp [List.foldl_append, push, ih]

private theorem blocks_next (d : Bool) (xs : List Nat) (t : Nat) :
    blocks d (xs ++ [t]) = extend d (xs.length + 1) t (blocks d xs) := by
  simp [blocks, List.foldl_append, push, push_rank]

private def replay (d : Bool) (bs : List Block) :=
  (bs.reverse.map (fun b => b.run.len)).foldl
    (fun (a : Nat × List RunCount.Run) len =>
      (a.1 + len, ⟨a.1, len, d⟩ :: a.2)) (1, [])

private theorem replay_cons (d : Bool) (b : Block) (bs : List Block) :
    replay d (b :: bs) =
      ((replay d bs).1 + b.run.len,
       ⟨(replay d bs).1, b.run.len, d⟩ :: (replay d bs).2) := by
  simp [replay, List.foldl_append]

private theorem replay_eq (d : Bool) (xs : List Nat) :
    replay d (blocks d xs) = (xs.length + 1, (blocks d xs).map Block.run) := by
  induction xs using snoc with
  | nil => rfl
  | step xs t ih =>
    rw [blocks_next]
    simp only [List.length_append, List.length_singleton]
    cases he : blocks d xs with
    | nil =>
      rw [he] at ih
      simp only [extend, replay_cons, ih]; rfl
    | cons b bs =>
      rw [he] at ih
      rw [extend]
      split
      · rw [replay_cons, List.map_cons] at ih
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj ih
        obtain ⟨h₃, h₄⟩ := List.cons.inj h₂
        simp only [replay_cons, List.map_cons, h₄, ← Nat.add_assoc, h₁]
        have hh := congrArg RunCount.Run.rank h₃
        have hd := congrArg RunCount.Run.shorter h₃
        simp only at hh hd
        rw [hh, hd]
      · rw [replay_cons, ih]; rfl

/-- The interval scan and the independent four-counter algorithm give
identical lengths, ranks and active-side flags. -/
theorem blocks_runs (d : Bool) (xs : List Nat) :
    (blocks d xs).map Block.run =
      RunCount.runs d (lengths (blocks d xs)) :=
  (congrArg Prod.snd (replay_eq d xs)).symm

theorem blocks_sum (d : Bool) (xs : List Nat) :
    (lengths (blocks d xs)).sum = xs.length := by
  unfold lengths
  induction xs using snoc with
  | nil => rfl
  | step xs t ih =>
    rw [blocks_next]
    cases he : blocks d xs with
    | nil =>
      rw [he] at ih
      simp [extend, ← ih]
    | cons b bs =>
      rw [he] at ih
      simp only [List.reverse_cons, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton] at ih
      rw [extend]
      split <;> simp [List.sum_append, ← Nat.add_assoc] <;> simpa using ih

private structure Shape (d : Bool) (xs : List Nat) (bs : List Block) : Prop where
  raw : ∀ b ∈ bs, 1 ≤ b.lo ∧ 1 ≤ b.run.len ∧ 1 ≤ b.run.rank ∧
    b.lo % 2 = b.run.rank % 2 ∧ b.run.shorter = d
  order : bs.Pairwise (fun b c => c.hi+2 < b.lo)
  hits : ∀ z, z ∈ xs ↔ ∃ b ∈ bs, b.lo ≤ z ∧ z ≤ b.hi
  last : ∀ b us, bs = b :: us → b.hi % 2 = xs.length % 2

variable {d : Bool} {xs : List Nat} {bs : List Block} {t : Nat}

private theorem Shape.le (s : Shape d xs bs) {b : Block} (hb : b ∈ bs) : b.lo ≤ b.hi := by
  have := (s.raw b hb).2.1
  unfold Block.hi
  omega

private theorem Shape.fresh (s : Shape d xs bs) (pos : 1 ≤ t)
    (parity : t % 2 = (xs.length + 1) % 2) (sep : ∀ b ∈ bs, b.hi + 2 < t) :
    Shape d (xs ++ [t]) (⟨t, ⟨xs.length + 1, 1, d⟩⟩ :: bs) := by
  let new : Block := ⟨t, ⟨xs.length + 1, 1, d⟩⟩
  have tip : new.hi = t := by simp [new, Block.hi]
  change Shape _ _ (new :: bs)
  constructor
  · intro b h
    rcases List.mem_cons.mp h with rfl | hb
    · exact ⟨pos, Nat.le_refl _, by simp [new], parity, rfl⟩
    · exact s.raw _ hb
  · exact List.pairwise_cons.mpr ⟨sep,s.order⟩
  · intro z
    rw [List.mem_append, List.mem_singleton, s.hits]
    constructor
    · rintro (⟨b,hb,hz⟩|rfl)
      · exact ⟨b,List.mem_cons_of_mem _ hb,hz⟩
      · exact ⟨new,by simp,Nat.le_refl _,Nat.le_of_eq tip.symm⟩
    · rintro ⟨b,hb,hlo,hhi⟩
      rcases List.mem_cons.mp hb with he|hm
      · subst b
        change t ≤ z at hlo
        right
        omega
      · exact .inl ⟨b,hm,hlo,hhi⟩
  · intro b us h
    rw [← (List.cons.inj h).1, tip, List.length_append, List.length_singleton]
    exact parity

private theorem Shape.grow {b : Block} (s : Shape d xs (b :: bs))
    (parity : t % 2 = (xs.length + 1) % 2) (tip : t = b.hi + 1) :
    Shape d (xs ++ [t]) (⟨b.lo, ⟨b.run.rank, b.run.len + 1, b.run.shorter⟩⟩ :: bs) := by
  let new : Block := ⟨b.lo, ⟨b.run.rank, b.run.len + 1, b.run.shorter⟩⟩
  have hb := s.le (b := b) (by simp)
  have ht : new.hi = t := by
    have h := (s.raw b (by simp)).2.1
    dsimp [Block.hi, new] at *
    omega
  change Shape _ _ (new :: bs)
  constructor
  · intro c h
    rcases List.mem_cons.mp h with he|hc
    · subst c
      obtain ⟨h₁,_,h₃,h₄,h₅⟩ := s.raw b (by simp)
      exact ⟨h₁, by simp [new], h₃, h₄, h₅⟩
    · exact s.raw c (List.mem_cons_of_mem _ hc)
  · exact List.pairwise_cons.mpr (List.pairwise_cons.mp s.order)
  · intro z
    rw [List.mem_append, List.mem_singleton, s.hits]
    constructor
    · rintro (⟨c,hc,hlo,hhi⟩|rfl)
      · rcases List.mem_cons.mp hc with he|hm
        · subst c
          exact ⟨new,by simp,hlo,by omega⟩
        · exact ⟨c,List.mem_cons_of_mem _ hm,hlo,hhi⟩
      · exact ⟨new,by simp,show b.lo ≤ z by omega,Nat.le_of_eq ht.symm⟩
    · rintro ⟨c,hc,hlo,hhi⟩
      rcases List.mem_cons.mp hc with he|hm
      · subst c
        by_cases eq : z = t
        · exact .inr eq
        · exact .inl ⟨b,by simp,hlo,by omega⟩
      · exact .inl ⟨c,List.mem_cons_of_mem _ hm,hlo,hhi⟩
  · intro c us h
    rw [← (List.cons.inj h).1, ht, List.length_append, List.length_singleton]
    exact parity

private theorem Shape.step (s : Shape d xs bs) (pos : 1 ≤ t)
    (parity : t % 2 = (xs.length + 1) % 2) (gt : ∀ z ∈ xs, z < t) :
    Shape d (xs ++ [t]) (extend d (xs.length+1) t bs) := by
  cases bs with
  | nil => exact s.fresh pos parity (by simp)
  | cons b bs =>
    rw [extend]
    split
    · exact s.grow parity ‹_›
    · apply s.fresh pos parity
      have hb := s.le (b := b) (by simp)
      have prev := s.last b bs rfl
      have ht := gt b.hi ((s.hits _).mpr ⟨b,by simp,hb,Nat.le_refl _⟩)
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hm
      · omega
      · have := (List.pairwise_cons.mp s.order).1 _ hm
        omega

private theorem blocks_shape (d : Bool) {w : Nat} (a : Admissible w xs) :
    Shape d xs (blocks d xs) := by
  induction xs using snoc with
  | nil =>
    change Shape _ [] []
    constructor <;> simp
  | step xs t ih =>
    obtain ⟨hl,_,hg⟩ := List.pairwise_append.mp a.1
    have hp : Admissible w xs := by
      refine ⟨hl,fun j hj => ?_⟩
      have h := a.2 j (by simp; omega)
      rw [List.getElem_append_left hj] at h
      exact h
    have h := a.2 xs.length (by simp)
    rw [List.getElem_append_right (Nat.le_refl _)] at h
    simp only [Nat.sub_self, List.getElem_cons_zero] at h
    rw [blocks_next]
    exact (ih hp).step h.1 h.2.2 (fun z hz => hg z hz t (by simp))

private theorem apart (order : bs.Pairwise (fun b c => c.hi+2 < b.lo)) {b c : Block}
    (hb : b ∈ bs) (hc : c ∈ bs) : b = c ∨ b.hi+2 < c.lo ∨ c.hi+2 < b.lo :=
  List.Pairwise.forall_of_forall_of_flip
    (R := fun b c : Block => b = c ∨ b.hi+2 < c.lo ∨ c.hi+2 < b.lo)
    (fun _ _ => .inl rfl) (order.imp (fun h => .inr (.inr h)))
    (order.imp (fun h => .inr (.inl h))) hb hc

variable {n i h : Nat}

/-- The intervals are exactly the maximal marked runs of every admissible
physical input. In particular two distinct runs leave at least two positions
between them, even for the first and last runs. -/
theorem blocks_layout (p : Switch.Pattern n i h xs) :
    Layout (spec p) (blocks (decide ((spec p).d = 1)) xs) := by
  let d := decide ((spec p).d = 1)
  have s := blocks_shape d p.valid
  refine ⟨?_, ?_, s.order, fun t ht => (s.hits t).mp ht⟩
  · intro e
    have len := blocks_sum d xs
    change blocks d xs = [] at e
    rw [e,p.len] at len
    simp [lengths] at len
  · intro b hb
    obtain ⟨hp,hl,hr,he,hd⟩ := s.raw b hb
    have hb' := s.le hb
    refine ⟨hp,hl,hr,he,?_,?_,?_,fun t lt gt => (s.hits _).mpr ⟨b,hb,lt,gt⟩⟩
    · rw [hd]
      have hbit := (spec p).bit
      by_cases e : (spec p).d = 1
      · simp [d,e]
      · have hzero : (spec p).d = 0 := by omega
        simp [d,hzero]
    · intro ht
      obtain ⟨c,hc,hlo,hhi⟩ := (s.hits _).mp ht
      rcases apart s.order hb hc with rfl | lt | gt <;> omega
    · intro ht
      obtain ⟨c,hc,hlo,hhi⟩ := (s.hits _).mp ht
      rcases apart s.order hb hc with rfl | lt | gt <;> omega

private theorem all_one (ys : List Nat) (one : ∀ u ∈ ys, u = 1) :
    ys = List.replicate ys.sum 1 := by
  induction ys with
  | nil => rfl
  | cons u ys ih =>
    have h := one u (by simp)
    have rest := ih (fun v hv => one v (List.mem_cons_of_mem _ hv))
    rw [h, List.sum_cons, Nat.add_comm, List.replicate_succ, ← rest]

/-- Isolated marks correspond to a list of singleton runs, one per mark. -/
theorem isolated_lengths (p : Switch.Pattern n i h xs) (iso : ∀ t ∈ xs, t+1 ∉ xs) :
    lengths (blocks (decide ((spec p).d = 1)) xs) = List.replicate xs.length 1 := by
  have lay := blocks_layout p
  conv => rhs; rw [← blocks_sum (decide ((spec p).d = 1)) xs]
  apply all_one
  intro u hu
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
  have g := lay.good b (List.mem_reverse.mp hb)
  have hl := g.len
  by_cases h : b.run.len = 1
  · exact h
  · have e : b.lo+1 ≤ b.hi := by unfold Block.hi; omega
    exact False.elim (iso _ (g.inside _ (Nat.le_refl _) g.le)
      (g.inside _ (by omega) e))

/-- The two exterior clipping flags reduce to endpoint membership on
the original prescribed line and the direction of its active neighbor. -/
theorem actual_skipL (p : Switch.Pattern n i h xs) :
    skipL (spec p) (blocks (decide ((spec p).d = 1)) xs) =
      decide ((spec p).d = 1 ∧ 1 ∈ xs) := by
  have lay := blocks_layout p
  have hd := (spec p).bit
  apply Bool.eq_iff_iff.mpr
  simp only [skipL, List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨b,hb,e⟩
    have g := lay.good b hb
    have hp := g.pos
    have hl := g.le
    exact ⟨by omega,g.inside 1 (by omega) (by omega)⟩
  · rintro ⟨e,hx⟩
    obtain ⟨b,hb,hl,_⟩ := lay.cover 1 hx
    have hp := (lay.good b hb).pos
    exact ⟨b,hb,by omega⟩

theorem actual_skipR (p : Switch.Pattern n i h xs) :
    skipR (spec p) (blocks (decide ((spec p).d = 1)) xs) =
      decide ((spec p).d = 1 ∧ width n (2*i+1) ∈ xs) := by
  have lay := blocks_layout p
  have hd := (spec p).bit
  have hn := (spec p).size
  have hw := spec_len p
  unfold Len at hw
  apply Bool.eq_iff_iff.mpr
  simp only [skipR, List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨b,hb,e⟩
    have g := lay.good b hb
    have bound := g.bound
    have hl := g.le
    exact ⟨by omega,g.inside (width n (2*i+1)) (by omega) (by omega)⟩
  · rintro ⟨e,hx⟩
    obtain ⟨b,hb,_,hu⟩ := lay.cover (width n (2*i+1)) hx
    have bound := (lay.good b hb).bound
    exact ⟨b,hb,by omega⟩

end A403080.Reach.Fast
