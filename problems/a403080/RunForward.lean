import RunEncode
import RunGaps

/-!
A normal state supplies a four-counter word. The cut between the two
lists of runs is allowed to slide past a run containing the attachment.
Only the weak inequalities from split_gap are needed in this direction.
-/
namespace A403080.Reach.Fast
open RunCount

variable {P : Spec} {bs ls rs : List Block} {u v : Nat}

private structure Zone (P : Spec) (bs : List Block) (u v : Nat) : Prop where
  le : u ≤ v
  good : ∀ b ∈ bs, Good P b
  order : bs.Pairwise (fun b c => c.hi+2 < b.lo)
  bounds : ∀ b ∈ bs, u < b.lo ∧ b.hi ≤ v
  cover : ∀ t, u < t → t ≤ v → P.mark t → ∃ b ∈ bs, b.lo ≤ t ∧ t ≤ b.hi

private theorem entire (h : Layout P bs) : Zone P bs 0 (Len P) :=
  ⟨Nat.zero_le _,h.good,h.order,fun b hb => ⟨(h.good b hb).pos,(h.good b hb).bound⟩,
    fun t _ _ ht => h.cover t ht⟩

private theorem divide (h : Zone P (rs ++ ls) u v) :
    ∃ k, Zone P ls u k ∧ Zone P rs k v := by
  obtain ⟨orR,orL,cross⟩ := List.pairwise_append.mp h.order
  have left (b) (hb : b ∈ ls) := h.bounds b (List.mem_append_right _ hb)
  have right (b) (hb : b ∈ rs) := h.bounds b (List.mem_append_left _ hb)
  have gl (b) (hb : b ∈ ls) := h.good b (List.mem_append_right _ hb)
  have gr (b) (hb : b ∈ rs) := h.good b (List.mem_append_left _ hb)
  have cut : ∃ k, u ≤ k ∧ k ≤ v ∧ (∀ b ∈ ls, b.hi ≤ k) ∧ (∀ b ∈ rs, k < b.lo) := by
    cases ls with
    | nil => exact ⟨u, Nat.le_refl _, h.le, by simp, fun b hb => (right b hb).1⟩
    | cons c cs =>
      have hc := left c (by simp)
      have hle := (gl c (by simp)).le
      refine ⟨c.hi,by omega,hc.2,?_,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|hm
        · exact Nat.le_refl _
        · have := (List.pairwise_cons.mp orL).1 b hm
          omega
      · intro b hb
        have := cross b hb c (by simp)
        omega
  obtain ⟨k,uk,kv,bl,br⟩ := cut
  refine ⟨k,⟨uk,gl,orL,fun b hb => ⟨(left b hb).1,bl b hb⟩,?_⟩,
    ⟨kv,gr,orR,fun b hb => ⟨br b hb,(right b hb).2⟩,?_⟩⟩
  · intro t lo hi ht
    obtain ⟨b,hb,e,f⟩ := h.cover t lo (by omega) ht
    rcases List.mem_append.mp hb with hr|hl
    · have := br b hr
      omega
    exact ⟨b,hl,e,f⟩
  · intro t lo hi ht
    obtain ⟨b,hb,e,f⟩ := h.cover t (by omega) hi ht
    rcases List.mem_append.mp hb with hr|hl
    · exact ⟨b,hr,e,f⟩
    have := bl b hl
    omega

private theorem empty_span (a : State P) (e : u ≤ v)
    (h : ∀ t, u < t → t ≤ v → ¬ P.mark t) : a.s u = a.s v := by
  induction v with
  | zero => rw [show u = 0 by omega]
  | succ v ih =>
    by_cases same : u = v+1
    · exact congrArg _ same
    have last := a.same (v+1) (h _ (by omega) (Nat.le_refl _))
    exact (ih (by omega) (fun t ht hv => h _ ht (by omega))).trans last

private def parity (a : State P) (t : Nat) := decide (a.s t = 1)

private theorem val (a : State P) (t : Nat) : a.s t = (parity a t).toNat := by
  have := a.bit t
  simp [parity, Bool.toNat]
  split <;> omega
private theorem read_side (a : State P) (ha : normal a = a.s) (l : Bool)
    (z : Zone P bs u v)
    (weak : ∀ b ∈ bs, (l = true → b.lo-P.d < a.y) ∧ (l = false → a.y ≤ b.hi-P.d)) :
    Side l (parity a u) (bs.map Block.run) (parity a v) (encode a bs) := by
  induction bs generalizing v with
  | nil =>
    have e : a.s u = a.s v := empty_span a z.le fun t lo hi m => by
      obtain ⟨_,hh,_⟩ := z.cover t lo hi m
      contradiction
    exact ⟨by simp [parity,e], rfl⟩
  | cons b bs ih =>
    have hb := z.good b (by simp)
    have hd := z.bounds b (by simp)
    have sep := (List.pairwise_cons.mp z.order).1
    have ev : a.s b.hi = a.s v := by
      apply empty_span _ hd.2
      intro t ht hv m
      obtain ⟨c,hc,h1,h2⟩ := z.cover t (by have := hb.le; omega) hv m
      rcases List.mem_cons.mp hc with rfl|hc
      · omega
      have := sep c hc
      have := hb.le
      omega
    have tail : Zone P bs u (b.lo-1) := by
      refine ⟨by omega,fun c hc => z.good c (by simp [hc]),(List.pairwise_cons.mp z.order).2,
        fun c hc => ⟨(z.bounds c (by simp [hc])).1,by have := sep c hc; omega⟩,?_⟩
      intro t lo hi m
      obtain ⟨c,hc,h1,h2⟩ := z.cover t lo (by have := hb.le; omega) m
      rcases List.mem_cons.mp hc with rfl|hc
      · omega
      exact ⟨c,hc,h1,h2⟩
    have hw := weak b (by simp)
    exact ⟨local_forward hb a ha (val a _) (ev.trans (val a _)) hw.1 hw.2,
      ih tail (fun c hc => weak c (by simp [hc]))⟩

instance (P : Spec) (bs : List Block) : Decidable (Closed P bs) := by
  unfold Closed
  infer_instance

def Accept (P : Spec) (bs : List Block) (w : Word) : Prop :=
  if Closed P bs then w = [(false,false)]
  else AtGap (skipL P bs) (skipR P bs) (bs.map Block.run) true w

theorem encode_closed (h : Layout P bs) (hc : Closed P bs) (a : State P) :
    encode a bs = [(false,false)] := by
  obtain ⟨b,rfl,big,lo,_⟩ := closed_single h hc
  have e : b.lo-1 = 0 := by have := P.bit; omega
  simp [encode,tag,test,e,a.zero,show b.run.len ≠ 1 by omega,show b.run.len ≠ 2 by omega]

theorem accepts (h : Layout P bs) (a : State P) (ha : normal a = a.s) :
    Accept P bs (encode a bs) := by
  unfold Accept
  split
  · exact encode_closed h ‹_› a
  next hn =>
    obtain ⟨rs,ls,rfl,hl,hr,wl,wr⟩ := split_gap h hn a.y a.valid.1 a.valid.2.1
    obtain ⟨k,zoneL,zoneR⟩ := divide (rs := rs) (ls := ls) (entire h)
    have l := read_side a ha true zoneL (fun b hb => ⟨fun _ => wl b hb,by simp⟩)
    have r := read_side a ha false zoneR (fun b hb => ⟨by simp,fun _ => wr b hb⟩)
    rw [show parity a 0 = false by simp [parity,a.zero]] at l
    rw [show parity a (Len P) = true by simp [parity,a.last _ (Nat.le_refl _ : Len P ≤ Len P)]] at r
    exact ⟨_,_,_,_,parity a k,List.map_append, List.map_append,
      fun hh eq => hl hh (List.map_eq_nil_iff.mp eq),
      fun hh eq => hr hh (List.map_eq_nil_iff.mp eq),l,r⟩

end A403080.Reach.Fast
