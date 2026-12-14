module

public import P.M33392

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace v746865
namespace w674267
variable {A : v746865} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem w208474 {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (Submodule.ext h)

omit [Fintype κ] in
theorem w830422 (t : Matrix κ ι ℚ) (x : ι → A.M.W) (k : κ) : v089970 A.M.W t x k = ∑ i, t k i • x i := rfl

theorem v501117 (t : Matrix κ ι ℚ) (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (v747052.Sub.map t S).1 ↔ ∃ y ∈ S.1, v089970 A.M.W t y = x := Submodule.mem_map

theorem v205885 (t : Matrix κ ι ℚ) (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (v747052.Sub.v663963 t S).1 ↔ v089970 A.M.W t x ∈ S.1 := Submodule.mem_comap

theorem w081799 (S : A.M.Sub ι) (S' : A.M.Sub κ) (x : ι ⊕ κ → A.M.W) :
    x ∈ (w550236 S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

theorem v089462 {J : Type} [Fintype J] (S : J → A.M.Sub ι) (x : ι × J → A.M.W) :
    x ∈ (v747052.Sub.v361912 S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  Submodule.mem_iInf _

theorem v860310 (x : ι → A.M.W) : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ

theorem v695908 (S S' : A.M.Sub ι) (x : ι → A.M.W) : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

omit [Fintype κ] in
theorem w536719 (e : ι ≃ κ) (x : ι → A.M.W) : v089970 A.M.W (w223589 ℚ e) x = fun k => x (e.symm k) := by
  ext k
  rw [w830422, Finset.sum_eq_single (e.symm k)]
  · simp [w223589]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by simp [← h])
    simp [w223589, this]
  · simp

theorem w655294 (x : ι ⊕ κ → A.M.W) : v089970 A.M.W (w837720 ℚ (w179921 ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [w830422, w179921, apply_ite (Int.cast (R := ℚ))]

omit [Fintype ι] in
theorem w830084 (x : κ → A.M.W) : v089970 A.M.W (w837720 ℚ (w788089 ι κ)) x = Sum.elim (fun _ => 0) x := by
  classical
  ext (i | k) <;> simp [w830422, w788089, apply_ite (Int.cast (R := ℚ))]

theorem w805911 (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (v639631 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [v501117]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [w536719] using hy
  · intro h
    exact ⟨_, h, by simp [w536719]⟩

theorem w113936 (S : A.M.Sub (ι ⊕ κ)) (x : ι → A.M.W) : x ∈ (w771921 S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [v501117]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    ext (i | k) <;> simp [w655294]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by simp [w655294]⟩

theorem w799330 (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  rw [v205885, w830084]

open Classical in
theorem w617170 (j : ι) (x : ι → A.M.W) :
    v089970 A.M.W (fun (_ : Unit) i => if i = j then (1 : ℚ) else 0) x = fun _ => x j := by
  ext u
  change ∑ i, (if i = j then (1 : ℚ) else 0) • x i = x j
  simp

theorem w286086 (U : ι → A.M.Sub Unit) : w904492.w264436 U = v639631 (Equiv.uniqueProd ι Unit) (v747052.Sub.v361912 U) := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun j x hx => ?_)
  · rw [w805911, v089462]
    intro j
    have := (v205885 _ _ _).1 ((iInf_le _ j : w904492.w264436 U ≤ _) hx)
    rwa [w617170] at this
  · rw [w805911, v089462] at hx
    refine (v205885 _ _ _).2 ?_
    rw [w617170]
    exact hx j

theorem w380618 (U : ι → A.M.Sub Unit) (x : ι → A.M.W) : x ∈ (w904492.w264436 U).1 ↔ ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [w286086, w805911, v089462]
  rfl

end w674267
end v746865
end w357961
