import Mathlib
set_option autoImplicit false
namespace w341306.w007136
variable {L : Type} [Field L] {O : ValuationSubring L}
theorem v791575 {a : L} : O.valuation a = 1 ↔ a ≠ 0 ∧ a ∈ O ∧ a⁻¹ ∈ O := by
  rcases eq_or_ne a 0 with rfl | n
  · simp
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using n)), le_antisymm_iff, and_iff_right n]
theorem w305471 {a : L} (h : a ∈ O) : ∃ z, O.valuation z = 1 ∧ (z = a ∨ z = 1 + a) :=
  ((O.valuation_le_one_iff a).2 h).eq_or_lt.elim (fun e => ⟨a, e, .inl rfl⟩) fun l => ⟨_, O.valuation.map_one_add_of_lt l, .inr rfl⟩
theorem fin {σ : Type} (G : MvPolynomial σ L) : (Set.range fun α => G.coeff α).Finite :=
  ((G.support.finite_toSet.image fun α => G.coeff α).insert 0).subset (Set.range_subset_iff.2 fun α =>
    (em (α ∈ G.support)).symm.imp MvPolynomial.notMem_support_iff.1 fun m => ⟨α, m, rfl⟩)
theorem w733344 {n : ℕ} {g : GL (Fin n) L} (h : ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) : ∃ g₀ : GL (Fin n) O, g₀.val.map O.subtype = g.val := by
  have i : Function.Injective (O.subtype.mapMatrix (m := Fin n)) := Matrix.map_injective Subtype.val_injective
  exact ⟨⟨.of fun i j => ⟨_, (h i j).1⟩, .of fun i j => ⟨_, (h i j).2⟩, i (by rw [map_mul, map_one]; exact g.mul_inv), i (by rw [map_mul, map_one]; exact g.inv_mul)⟩, rfl⟩
theorem w310956 {k K σ : Type} [Field k] [Field K] [Algebra k L] (j : K →+* L) (s : Finset σ) {a : σ → K} (h : ∀ β, j (a β) ∈ O) : ∃ (q : ℕ) (z : Fin q → K),
    (∀ i, (O.comap j).valuation (z i) = 1) ∧ ∀ c : σ → L, (∀ β, c β ∈ O) → ∃ c' : Fin q → L, (∀ i, c' i ∈ O) ∧
      ∀ D : Derivation k L L, ∑ β ∈ s, c β * D (j (a β)) = ∑ i, c' i * (D (j (z i)) / j (z i)) := by
  choose z h1 h2 using fun β => w305471 (O := O.comap j) (h β)
  refine ⟨_, fun i => z (s.equivFin.symm i), fun i => h1 _, fun c m => ⟨fun i => c (s.equivFin.symm i) * j (z (s.equivFin.symm i)), fun i => mul_mem (m _) (v791575.1 (h1 _)).2.1, fun D => ?_⟩⟩
  rw [← s.sum_coe_sort, ← s.equivFin.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, mul_div_cancel₀ _ ((map_ne_zero j).2 (v791575.1 (h1 _)).1)]
  rcases h2 (s.equivFin.symm i) with e | e <;> simp [e]
theorem v738330 {X T : Type} {𝒯 : Set T} (f : 𝒯.Finite) (A : T → X → Prop) {ι : Type} (R : ι → X → Prop) (h : ∀ t ∈ 𝒯, ∃ s : Finset ι, ∀ x, A t x → ∃ i ∈ s, R i x) :
    ∃ (q : ℕ) (e : Fin q → ι), ∀ x, ∀ t ∈ 𝒯, A t x → ∃ j, R (e j) x := by
  classical
  choose! s hs using h
  refine ⟨_, fun j => (f.toFinset.biUnion s).equivFin.symm j, fun x t m a => ?_⟩
  obtain ⟨i, u, r⟩ := hs t m x a
  exact ⟨(f.toFinset.biUnion s).equivFin ⟨i, Finset.mem_biUnion.2 ⟨t, f.mem_toFinset.2 m, u⟩⟩, by simpa using r⟩
end w341306.w007136
