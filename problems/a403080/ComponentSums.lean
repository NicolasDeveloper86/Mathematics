import Reachability

/-! Disjoint sums for the project's list-based finite cardinalities. -/
namespace A403080.Reach

variable {α : Type} {A B : α → Prop} {m n : Nat}

theorem counts_iff (ha : Counts A m) (e : ∀ x, A x ↔ B x) : Counts B m :=
  (funext fun x => propext (e x) : A = B) ▸ ha

theorem counts_none (h : ∀ x, ¬ A x) : Counts A 0 :=
  ⟨[], by simp, fun x => by simp [h x], rfl⟩

theorem counts_one (x : α) (hx : A x) (h : ∀ z, A z → z = x) : Counts A 1 := by
  refine ⟨[x], by simp, fun z => ?_, rfl⟩
  simp only [List.mem_singleton]
  exact ⟨fun e => e.symm ▸ hx, h z⟩

theorem counts_or (ha : Counts A m) (hb : Counts B n) (hd : ∀ x, A x → B x → False) :
    Counts (fun x => A x ∨ B x) (m+n) := by
  obtain ⟨xs,hx,ex,rfl⟩ := ha
  obtain ⟨ys,hy,ey,rfl⟩ := hb
  refine ⟨xs ++ ys, List.nodup_append.mpr ⟨hx,hy,?_⟩, fun x => ?_, List.length_append⟩
  · intro x h₁ y h₂ he
    subst y
    exact hd x ((ex x).mp h₁) ((ey x).mp h₂)
  · exact List.mem_append.trans (or_congr (ex x) (ey x))

theorem counts_by (A : α → Prop) (f : α → Nat) (N : Nat) (g : Nat → Nat)
    (bd : ∀ x, A x → 1 ≤ f x ∧ f x ≤ N)
    (sub : ∀ y, 1 ≤ y → y ≤ N → Counts (fun x => A x ∧ f x = y) (g y)) :
    Counts A ((List.range N).map (fun i => g (i+1))).sum := by
  have aux (k : Nat) (hk : k ≤ N) :
      Counts (fun x => A x ∧ f x ≤ k) ((List.range k).map (fun i => g (i+1))).sum := by
    induction k with
    | zero =>
      apply counts_none
      rintro x ⟨h,le⟩
      have := bd x h
      omega
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      apply counts_iff (counts_or (ih (by omega)) (sub (k+1) (by omega) hk)
        (by rintro x ⟨_,h⟩ ⟨_,e⟩; omega))
      intro x
      exact ⟨fun h => h.elim (fun ⟨a,b⟩ => ⟨a, by omega⟩) (fun ⟨a,b⟩ => ⟨a, by omega⟩),
        fun ⟨a,b⟩ => if e : f x = k+1 then .inr ⟨a,e⟩ else .inl ⟨a, by omega⟩⟩
  exact counts_iff (aux N (Nat.le_refl _)) fun x => ⟨And.left, fun h => ⟨h,(bd x h).2⟩⟩

end A403080.Reach
