import RunForward

/-!
# Constructing a normal state from a feasible word

Choose any witnessing gap, then a legal landing inside that gap. Read
the word from right to left. Each row fixes the incoming parity and
the prefix at every position strictly internal to the run. Unmarked
positions copy the preceding parity. We verify the reconstructed state
before using the component theorem.
-/
namespace A403080.Reach.Fast
open RunCount

variable {P : Spec} {bs rs ls : List Block} {r p l : Bool} {w u v : Word} {y t : Nat}

private def paint (P : Spec) : List Block → Bool → Word → Nat → Nat
  | [], r, _, _ => r.toNat
  | _ :: _, _, [], _ => 0
  | b :: bs, r, (p,z) :: w, t =>
      if b.hi ≤ t then r.toNat
      else if b.lo ≤ t then inner P b z t else paint P bs p w t

private inductive Ready (P : Spec) (y : Nat) : List Block → Bool → Word → Prop where
  | nil : Ready P y [] false []
  | cons {b bs p r z w l} (g : Good P b)
      (ord : ∀ c ∈ bs, c.hi+2 < b.lo)
      (left : l = true → b.hi-P.d < y) (right : l = false → y ≤ b.lo-P.d)
      (ok : (mode b.run p r).ok l z = true) (tail : Ready P y bs p w) :
      Ready P y (b :: bs) r ((p,z) :: w)

private theorem add_side
    (h : Side l p (rs.map Block.run) r v)
    (base : Ready P y ls p u)
    (good : ∀ b ∈ rs, Good P b)
    (ord : (rs ++ ls).Pairwise (fun b c => c.hi+2 < b.lo))
    (pos : ∀ b ∈ rs, (l = true → b.hi-P.d < y) ∧ (l = false → y ≤ b.lo-P.d)) :
    Ready P y (rs ++ ls) r (v ++ u) := by
  induction rs generalizing r v with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    exact base
  | cons b rs ih =>
    cases v with
    | nil => contradiction
    | cons e v =>
      obtain ⟨q,z⟩ := e
      obtain ⟨ho,ht⟩ := h
      obtain ⟨hl,hr⟩ := pos b (by simp)
      obtain ⟨top,hb⟩ := List.pairwise_cons.mp ord
      exact .cons (good b (by simp)) top hl hr ho
        (ih ht (fun c hc => good c (by simp [hc])) hb (fun c hc => pos c (by simp [hc])))

private theorem Ready.ending (h : Ready P y bs r w)
    (all : ∀ b ∈ bs, b.hi ≤ t) : paint P bs r w t = r.toNat := by
  cases h with
  | nil => rfl
  | cons => rw [paint, ite_eq_left (all _ (by simp))]

private theorem through_right (h : Side false p (rs.map Block.run) r v)
    (good : ∀ b ∈ rs, Good P b) (all : ∀ b ∈ rs, t < b.lo) :
    paint P (rs ++ ls) r (v ++ u) t = paint P ls p u t := by
  induction rs generalizing r v with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | cons b rs ih =>
    cases v with
    | nil => contradiction
    | cons e v =>
      obtain ⟨q,z⟩ := e
      have lo := all b (by simp)
      have le := (good b (by simp)).le
      rw [List.cons_append,List.cons_append,paint,ite_eq_right (by omega),ite_eq_right (by omega)]
      exact ih h.2 (fun c hc => good c (by simp [hc])) (fun c hc => all c (by simp [hc]))

private theorem Ready.rules (h : Ready P y bs r w) :
    (∀ t, paint P bs r w t ≤ 1) ∧ paint P bs r w 0 = 0 ∧
    ∀ t, ¬ P.mark t → paint P bs r w (t-1) = paint P bs r w t := by
  induction h with
  | nil => exact ⟨fun _ => Nat.zero_le _,rfl,fun _ _ => rfl⟩
  | @cons b bs p r z w l g _ _ _ _ _ ih =>
    have pos := g.pos
    have le := g.le
    refine ⟨?_,?_,?_⟩
    · intro t
      rw [paint]
      split
      · cases r <;> decide
      split
      · unfold inner
        split <;> omega
      exact ih.1 _
    · rw [paint,ite_eq_right (by omega),ite_eq_right (by omega)]
      exact ih.2.1
    · intro t hm
      have : t < b.lo ∨ b.hi < t := by
        by_cases h1 : b.lo ≤ t
        · exact .inr (Nat.lt_of_not_ge fun h2 => hm (g.inside t h1 h2))
        · exact .inl (by omega)
      rw [paint,paint]
      rcases this with lo|hi
      · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
        exact ih.2.2 t hm
      · rw [ite_eq_left (by omega),ite_eq_left (by omega)]

/-- Re-reading the solution gives the input word. For recursion the paint
only needs to agree up to the last block still on the list. -/
private theorem Ready.reread (h : Ready P y bs r w) (a : State P) (hy : y = a.y)
    (agree : ∀ b ∈ bs, ∀ t, t ≤ b.hi → a.s t = paint P bs r w t) :
    encode a bs = w ∧
    ∀ b ∈ bs, ∀ t, b.lo ≤ t → t < b.hi → normal a t = a.s t := by
  induction h with
  | nil => exact ⟨rfl,by simp⟩
  | @cons b bs p r z w l g ord hl hr ok tail ih =>
    have pos := g.pos
    have le := g.le
    have before (t : Nat) (lo : t < b.lo) : a.s t = paint P bs p w t := by
      rw [agree b (by simp) t (by omega),paint,ite_eq_right (by omega),ite_eq_right (by omega)]
    have hp : a.s (b.lo-1) = p.toNat := by
      rw [before _ (by omega)]
      exact tail.ending (fun c hc => by have := ord c hc; omega)
    have hend : a.s b.hi = r.toNat := by
      rw [agree b (by simp) _ (Nat.le_refl _),paint,ite_eq_left (Nat.le_refl _)]
    have hs (t : Nat) (e : b.lo ≤ t) (f : t < b.hi) : a.s t = inner P b z t := by
      rw [agree b (by simp) t (by omega),paint,ite_eq_right (by omega),ite_eq_left e]
    obtain ⟨bit,norm⟩ := local_reverse g a hp hend hs (hy ▸ hl) (hy ▸ hr) ok
    obtain ⟨word,rest⟩ := ih (fun c hc t ht => before t (by have := ord c hc; omega))
    have bitp : decide (a.s (b.lo-1) = 1) = p := by rw [hp]; cases p <;> rfl
    constructor
    · change tag a b :: encode a bs = _
      rw [word,tag,bit,bitp]
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|mem
      · exact norm
      exact rest c mem

private theorem realize_split (h : Layout P (rs ++ ls))
    (hl : skipL P (rs ++ ls) = true → ls ≠ [])
    (hr : skipR P (rs ++ ls) = true → rs ≠ []) (q : Bool)
    (left : Side true false (ls.map Block.run) q u)
    (right : Side false q (rs.map Block.run) true v) :
    ∃ a : State P, normal a = a.s ∧ encode a (rs ++ ls) = v ++ u := by
  have ql : ls = [] → q = false := by rintro rfl; exact left.1
  have qr : rs = [] → q = true := by rintro rfl; exact right.1.symm
  obtain ⟨y,lo,hi,odd,bl,br⟩ := place h rfl hl hr q ql qr
  have hd := P.bit
  have gl (b) (hb : b ∈ ls) := h.good b (List.mem_append_right _ hb)
  have gr (b) (hb : b ∈ rs) := h.good b (List.mem_append_left _ hb)
  have ol := (List.pairwise_append.mp h.order).2.1
  have part : Ready P y ls q u := by
    simpa using add_side left (.nil (P := P) (y := y)) gl (by simpa using ol)
      (fun b hb => ⟨fun _ => bl b hb, by simp⟩)
  have full := add_side right part gr h.order (fun b hb => ⟨by simp,fun _ => br b hb⟩)
  have anchor : paint P (rs ++ ls) true (v ++ u) (y+P.d-1) = q.toNat := by
    rw [through_right right gr (fun b hb => by have := br b hb; have := (gr b hb).pos; omega)]
    exact part.ending (fun b hb => by have := bl b hb; omega)
  obtain ⟨bit,zero,same⟩ := full.rules
  let a : State P := {
    s := paint P (rs ++ ls) true (v ++ u)
    y := y
    bit := bit
    zero := zero
    last := fun t ht => full.ending (fun b hb => Nat.le_trans (h.good b hb).bound ht)
    same := same
    valid := ⟨lo,hi,by rw [anchor]; exact odd⟩
  }
  obtain ⟨e,hn⟩ := full.reread a rfl (fun _ _ _ _ => rfl)
  refine ⟨a,?_,e⟩
  funext t
  by_cases it : Internal P t
  · obtain ⟨b,hb,lb,ub⟩ := h.cover t it.1
    have ne : t ≠ b.hi := by
      intro eq
      exact (h.good b hb).after (eq ▸ it.2)
    exact hn b hb t lb (by omega)
  simp [normal,it]
/-- With no exterior or interior gap, the landing must be inside the
single long run. Place it at 1 and direct only the final mark to E.
Normalization then gives the unique word. -/
private theorem realize_closed (h : Layout P bs) (hc : Closed P bs) :
    ∃ a : State P, normal a = a.s ∧ encode a bs = [(false,false)] := by
  obtain ⟨b,rfl,_,lo,hi⟩ := closed_single h hc
  have hb := h.good b (by simp)
  have hd := P.bit
  have hs := P.size
  have pos := hb.pos
  have m := hb.inside _ hb.le (Nat.le_refl _)
  let a : State P := {
    s := fun t => if t < b.hi then 0 else 1
    y := 1
    bit := by intro t; split <;> omega
    zero := ite_eq_left (by omega)
    last := fun t ht => ite_eq_right (by omega)
    same := by
      intro t ht
      have ne : t ≠ b.hi := by rintro rfl; contradiction
      split <;> split <;> omega
    valid := ⟨Nat.le_refl _,by omega,by simp only; rw [ite_eq_left (by omega)]⟩
  }
  obtain ⟨z,_,_,hz⟩ := attachment_normal a _ (normal_valid a) (SamePiece.refl _ _)
  exact ⟨z,hz,encode_closed h hc z⟩

theorem realize_word (h : Layout P bs) (hw : Accept P bs w) :
    ∃ a : State P, normal a = a.s ∧ encode a bs = w := by
  unfold Accept at hw
  split at hw
  · subst w
    exact realize_closed h ‹_›
  obtain ⟨left,right,u,v,q,eq,rfl,hl,hr,sL,sR⟩ := hw
  obtain ⟨rs,ls,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp eq
  exact realize_split h (fun e he => hl e (by rw [he]; rfl))
    (fun e he => hr e (by rw [he]; rfl)) q sL sR

end A403080.Reach.Fast
