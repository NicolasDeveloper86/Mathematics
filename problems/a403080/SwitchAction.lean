import DiagonalGrid

/-!
A bijection to one baseline object and a word of m bits induces a free
action by bit flips. Choice extracts unique witnesses of the relation.
The action does not use any cardinality theorem or enumeration.
-/

namespace A403080.Switch.Action

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {m : Nat}
  {R : α → (β × List Bool) → Prop}

private theorem word_exists (bs : List Bool) (h : bs.length = m) :
    ∃ f : Fin m → Bool, List.ofFn f = bs := by
  refine ⟨fun i => bs[i.val]'(by rw [h]; exact i.isLt), ?_⟩
  apply List.ext_getElem (List.length_ofFn.trans h.symm)
  intro i hi _
  rw [List.getElem_ofFn]

private theorem word_injective {f g : Fin m → Bool} (h : List.ofFn f = List.ofFn g) :
    f = g := by
  funext i
  have hi := congrArg (fun bs : List Bool => bs[i.val]?) h
  simpa [List.getElem?_ofFn, i.isLt] using hi

variable (e : Corresponds P (fun w : β × List Bool => Q w.1 ∧ w.2.length = m) R)

include e in
private theorem has_code (x : {a // P a}) :
    ∃ w : {b // Q b} × (Fin m → Bool), R x.val (w.1.val, List.ofFn w.2) := by
  obtain ⟨⟨b, bs⟩, ⟨hb, hbs⟩, hr⟩ := e.realize x.val x.property
  obtain ⟨f, hf⟩ := word_exists bs (m := m) hbs
  exact ⟨(⟨b, hb⟩, f), by simpa only [hf] using hr⟩

include e in
private theorem has_object (w : {b // Q b} × (Fin m → Bool)) :
    ∃ x : {a // P a}, R x.val (w.1.val, List.ofFn w.2) := by
  obtain ⟨a, ha, hr⟩ := e.read (w.1.val, List.ofFn w.2) ⟨w.1.property, List.length_ofFn⟩
  exact ⟨⟨a, ha⟩, hr⟩

noncomputable def pack (x : {a // P a}) : {b // Q b} × (Fin m → Bool) :=
  Classical.choose (has_code e x)

noncomputable def unpack (w : {b // Q b} × (Fin m → Bool)) : {a // P a} :=
  Classical.choose (has_object e w)

theorem spec (x : {a // P a}) :
    R x.val ((pack e x).1.val, List.ofFn (pack e x).2) :=
  Classical.choose_spec (has_code e x)

theorem unpack_spec (w : {b // Q b} × (Fin m → Bool)) :
    R (unpack e w).val (w.1.val, List.ofFn w.2) :=
  Classical.choose_spec (has_object e w)

/-- A code represents a given object precisely when the original relation holds. -/
theorem pack_eq_iff (x : {a // P a}) (w : {b // Q b} × (Fin m → Bool)) :
    pack e x = w ↔ R x.val (w.1.val, List.ofFn w.2) := by
  constructor
  · rintro rfl
    exact spec e x
  · intro hr
    have he := e.board_eq x.val _ _ x.property
      ⟨(pack e x).1.property, List.length_ofFn⟩ ⟨w.1.property, List.length_ofFn⟩
      (spec e x) hr
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (word_injective (congrArg Prod.snd he))

theorem unpack_pack (x : {a // P a}) : unpack e (pack e x) = x := by
  exact Subtype.ext (e.data_eq _ _ _ (unpack e (pack e x)).property x.property
    ⟨(pack e x).1.property, List.length_ofFn⟩ (unpack_spec e _) (spec e x))

theorem pack_unpack (w : {b // Q b} × (Fin m → Bool)) : pack e (unpack e w) = w :=
  (pack_eq_iff e _ w).mpr (unpack_spec e w)

theorem pack_inj {x y : {a // P a}} (h : pack e x = pack e y) : x = y := by
  simpa only [unpack_pack] using congrArg (unpack e) h

/-- A mask selects an arbitrary subset of coordinates, including the empty subset. -/
noncomputable def act (s : Fin m → Bool) (x : {a // P a}) : {a // P a} :=
  unpack e ((pack e x).1, fun i => s i ^^ (pack e x).2 i)

theorem pack_act (s : Fin m → Bool) (x : {a // P a}) :
    pack e (act e s x) = ((pack e x).1, fun i => s i ^^ (pack e x).2 i) :=
  pack_unpack e _

theorem act_zero (x : {a // P a}) : act e (fun _ => false) x = x := by
  apply pack_inj e
  simp [pack_act]

theorem act_xor (s t : Fin m → Bool) (x : {a // P a}) :
    act e s (act e t x) = act e (fun i => s i ^^ t i) x := by
  apply pack_inj e
  simp only [pack_act, Bool.xor_assoc]

theorem act_twice (s : Fin m → Bool) (x : {a // P a}) : act e s (act e s x) = x := by
  simp only [act_xor, Bool.xor_self, act_zero]

theorem act_comm (s t : Fin m → Bool) (x : {a // P a}) :
    act e s (act e t x) = act e t (act e s x) := by
  rw [act_xor, act_xor e t s]
  exact congrArg (fun u => act e u x) (funext fun i => Bool.xor_comm (s i) (t i))

theorem act_inj (s t : Fin m → Bool) (x : {a // P a}) :
    act e s x = act e t x ↔ s = t := by
  constructor
  · intro h
    funext i
    have hi := congrArg (fun y => (pack e y).2 i) h
    simpa only [pack_act, Bool.xor_left_inj] using hi
  · rintro rfl
    rfl

theorem act_free (s : Fin m → Bool) (x : {a // P a}) :
    act e s x = x ↔ s = (fun _ => false) := by
  simpa only [act_zero] using act_inj e s (fun _ => false) x

/-- Equal baselines characterize exactly the orbits, even for an empty word. -/
theorem orbit_iff (x y : {a // P a}) :
    (∃ s, act e s x = y) ↔ (pack e x).1 = (pack e y).1 := by
  constructor
  · rintro ⟨s, rfl⟩
    rw [pack_act]
  · intro h
    refine ⟨fun i => (pack e y).2 i ^^ (pack e x).2 i, pack_inj e ?_⟩
    rw [pack_act]
    apply Prod.ext
    · exact h
    funext i
    simp

def single (i j : Fin m) : Bool := decide (i = j)

noncomputable def flip (i : Fin m) (x : {a // P a}) : {a // P a} :=
  act e (single i) x

theorem flip_at (i j : Fin m) (x : {a // P a}) :
    (pack e (flip e i x)).2 j =
      if i = j then !(pack e x).2 j else (pack e x).2 j := by
  by_cases h : i = j <;> simp [flip, pack_act, single, h]

theorem flip_comm (i j : Fin m) (x : {a // P a}) :
    flip e i (flip e j x) = flip e j (flip e i x) := act_comm e _ _ _

theorem flip_twice (i : Fin m) (x : {a // P a}) :
    flip e i (flip e i x) = x := act_twice e _ _

theorem flip_ne (i : Fin m) (x : {a // P a}) : flip e i x ≠ x := by
  intro h
  have hs := (act_free e (single i) x).mp h
  simpa [single] using congrFun hs i

end A403080.Switch.Action
