import SwitchPlacement

/-!
Pass from the two neighboring lines to perfect matchings on the whole
square. The relation compares the data extracted from the actual edges.
All the other ordinary blocks are held fixed, in their original order.
-/

namespace A403080.Switch

variable {n i : Nat} {xs : List Nat} {b c d : Board n}

def observed (i : Nat) (xs : List Nat) (b : Board n) : Route :=
  observe xs (b.extract i)

/-- Equality of the mark and complete placement data in every other block. -/
def SameOutside (i : Nat) (b c : Board n) : Prop :=
  ∀ k, k < n → k ≠ i/2 →
    b.marks (2*shortIndex n k+1) = c.marks (2*shortIndex n k+1) ∧
    b.extract (shortIndex n k) = c.extract (shortIndex n k)

theorem SameOutside.symm (h : SameOutside i b c) : SameOutside i c b :=
  fun k hk hn => ⟨(h k hk hn).1.symm, (h k hk hn).2.symm⟩

theorem SameOutside.trans (h : SameOutside i b c) (g : SameOutside i c d) :
    SameOutside i b d :=
  fun k hk hn => ⟨(h k hk hn).1.trans (g k hk hn).1, (h k hk hn).2.trans (g k hk hn).2⟩

theorem SameOutside.reads {bs : List Block} (h : SameOutside i b c) (hc : c.Reads i bs) :
    b.Reads i bs :=
  fun k hk hn => ⟨(h k hk hn).1.trans (hc k hk hn).1, (h k hk hn).2.trans (hc k hk hn).2⟩

theorem same_of_reads {bs : List Block} (hb : b.Reads i bs) (hc : c.Reads i bs) :
    SameOutside i b c :=
  fun k hk hn => ⟨(hb k hk hn).1.trans (hc k hk hn).1.symm,
    (hb k hk hn).2.trans (hc k hk hn).2.symm⟩

private structure Chart (n i : Nat) (xs : List Nat) : Prop where
  good : ∀ b : Board n, b.PrescribedMarks i xs →
    Good (rankAt n i) (grows n i) xs (observed i xs b)
  rest : ∀ b : Board n, b.PrescribedMarks i xs →
    ∃ bs, ordinaryBoard (others n i) bs ∧ b.Reads i bs
  build : ∀ z bs, Good (rankAt n i) (grows n i) xs z → ordinaryBoard (others n i) bs →
    ∃ b : Board n, b.PrescribedMarks i xs ∧ observed i xs b = z ∧ b.Reads i bs
  unique : ∀ b c : Board n, b.PrescribedMarks i xs → c.PrescribedMarks i xs →
    observed i xs b = observed i xs c → SameOutside i b c → b = c

private theorem chart (hi : i < 2*n) (hc : Cover 0 (width n (2*i+1)) xs)
    (hb : InBounds (rankAt n i) 0 xs) (ho : xs.length % 2 = 1) : Chart n i xs := by
  have e := prescribed_corresponds i xs hi hc
  have f := placement_chart (rankAt n i) (grows n i) xs hb ho
  have legal (b : Board n) (hp : b.PrescribedMarks i xs) :
      Legal (rankAt n i) (grows n i) xs (b.extract i) := by
    obtain ⟨z, hz, he, _⟩ := e.read b hp
    rw [he]
    exact hz.2.2.1
  have good (b : Board n) (hp : b.PrescribedMarks i xs) :
      Good (rankAt n i) (grows n i) xs (observed i xs b) := by
    obtain ⟨z, hz, he⟩ := f.realize _ (legal b hp)
    unfold observed
    rw [he]
    exact hz
  have rest (b : Board n) (hp : b.PrescribedMarks i xs) :
      ∃ bs, ordinaryBoard (others n i) bs ∧ b.Reads i bs := by
    obtain ⟨z, hz, _, hr⟩ := e.read b hp
    exact ⟨z.2, hz.2.2.2, hr⟩
  refine ⟨good, rest, ?_, ?_⟩
  · intro z bs hz hbs
    obtain ⟨p, hp, he⟩ := f.read z hz
    obtain ⟨b, h, he', hr⟩ := e.realize (p,bs) ⟨hi,hc,hp,hbs⟩
    refine ⟨b, h, ?_, hr⟩
    unfold observed
    rw [he']
    exact he
  · intro b c hp hq he hs
    obtain ⟨bs, _, hr⟩ := rest c hq
    exact b.determined c hp.2 hq.2 (hs.reads hr) hr fun _ =>
      f.data_eq _ _ _ (legal b hp) (legal c hq) (good c hq) he rfl

theorem observed_good (hi : i < 2*n) (hc : Cover 0 (width n (2*i+1)) xs)
    (hb : InBounds (rankAt n i) 0 xs) (ho : xs.length % 2 = 1)
    (hp : b.PrescribedMarks i xs) :
    Good (rankAt n i) (grows n i) xs (observed i xs b) :=
  (chart hi hc hb ho).good b hp

/-- The chosen encoder is applied to the observed edges, with all other
blocks unchanged. This is stronger than equinumerosity. -/
def Via (i : Nat) (xs : List Nat) (enc : Route → Route × List Bool)
    (b : Board n) (w : Board n × List Bool) : Prop :=
  enc (observed i xs b) = (observed i [xs.headD 0] w.1, w.2) ∧ SameOutside i b w.1

theorem lift_routes {enc : Route → Route × List Bool} {m : Nat}
    (hi : i < 2*n) (hc : Cover 0 (width n (2*i+1)) xs)
    (hb : InBounds (rankAt n i) 0 xs) (ho : xs.length % 2 = 1)
    (hc' : Cover 0 (width n (2*i+1)) [xs.headD 0])
    (hb' : InBounds (rankAt n i) 0 [xs.headD 0])
    (code : Corresponds (Good (rankAt n i) (grows n i) xs)
      (fun w : Route × List Bool =>
        Good (rankAt n i) (grows n i) [xs.headD 0] w.1 ∧ w.2.length = m)
      (fun z w => enc z = w)) :
    Corresponds (fun b : Board n => b.PrescribedMarks i xs)
      (fun w : Board n × List Bool => w.1.PrescribedMarks i [xs.headD 0] ∧ w.2.length = m)
      (Via i xs enc) := by
  have A := chart hi hc hb ho
  have B := chart hi hc' hb' rfl
  constructor
  · intro b hp
    obtain ⟨bs,hbs,hr⟩ := A.rest b hp
    obtain ⟨w, ⟨hw, hl⟩, he⟩ := code.realize _ (A.good b hp)
    obtain ⟨c,hq,he',hs⟩ := B.build w.1 bs hw hbs
    refine ⟨(c,w.2), ⟨hq,hl⟩, ?_, same_of_reads hr hs⟩
    exact he.trans (Prod.ext he'.symm rfl)
  · rintro ⟨c,bits⟩ ⟨hq,hl⟩
    obtain ⟨bs,hbs,hs⟩ := B.rest c hq
    obtain ⟨z,hz,he⟩ := code.read (observed i [xs.headD 0] c,bits) ⟨B.good c hq,hl⟩
    obtain ⟨b,hp,he',hr⟩ := A.build z bs hz hbs
    exact ⟨b,hp,(congrArg enc he').trans he,same_of_reads hr hs⟩
  · intro b w v _ hw hv h k
    have he := h.1.symm.trans k.1
    exact Prod.ext (B.unique _ _ hw.1 hv.1 (congrArg Prod.fst he) (h.2.symm.trans k.2))
      (congrArg (@Prod.snd Route (List Bool)) he)
  · intro b c w hp hq hw h k
    exact A.unique b c hp hq
      (code.data_eq _ _ (observed i [xs.headD 0] w.1,w.2) (A.good b hp) (A.good c hq)
        ⟨B.good _ hw.1,hw.2⟩ h.1 k.1) (h.2.trans k.2.symm)

end A403080.Switch
