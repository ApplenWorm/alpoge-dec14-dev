import P.M04546
import P.M55537
import P.M02791

namespace w823596

open NumberField Module

theorem w755915 : ∃ Φ, v692636 Φ ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), finrank ℚ F ≤ n →
    (discr F).natAbs ≤ n → ∃ b : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F), ∀ i, w117227 (Φ n) (b i : F) := by
  obtain ⟨G, cG, hG⟩ := w174879
  obtain ⟨R, w229224, hR⟩ := w676786
  obtain ⟨E, w879939, hE⟩ := w685742
  obtain ⟨P, -, hP⟩ := w690892
  have w667526 := cG.1
  have w111335 := w229224.1
  have w566954 := w879939.1
  obtain ⟨Φ, c, h⟩ := w177381 (Φ := fun n => E (n + n * (R (G n + n) + 1))) (by fun_prop)
  refine ⟨Φ, c, fun F _ _ n d e => ?_⟩
  obtain ⟨a, i, g, s⟩ := hG F n d e
  obtain ⟨v, w573381⟩ : ∃ v : Basis (Fin (finrank ℚ F)) ℚ F, ∀ j, v j = a ^ j.1 := by
    let B := PowerBasis.ofAdjoinEqTop (i.tower_top (A := ℚ)) (by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), g]
      rfl)
    exact ⟨B.basis.reindex (finCongr B.finrank.symm), fun j => by
      rw [Basis.reindex_apply, B.basis_eq_pow]; rfl⟩
  have w743629 : ∀ j, w117227 (R (G n + n)) (v j) := fun j => w573381 j ▸
    (hR F _ a a (s.mono le_self_add) (s.mono le_self_add)).2.2.2.2 j (by omega)
  have w136914 : ∀ j, IsIntegral ℤ (v j) := fun j => w573381 j ▸ i.pow _
  have n1 : 1 ≤ n := finrank_pos.trans_le d
  have l := h n n le_rfl
  generalize R (G n + n) = N at w743629 l
  have key : ∀ q : Fin (finrank ℚ F) → ℚ, (∀ j, |q j| ≤ 1) → IsIntegral ℤ (∑ j, q j • v j) →
      w117227 (E (n + n * (N + 1))) (∑ j, q j • v j) := fun q l k =>
    hE F _ 1 _ (by omega) one_ne_zero (by omega) (by simpa using k) fun σ => by
      rw [map_sum]
      refine (norm_sum_le_of_le _ (n := fun _ => (N + 1 : ℝ)) fun j _ => ?_).trans ?_
      · rw [Rat.smul_def, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast l j)).trans ((w743629 j).v602423 σ).1
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact_mod_cast (Nat.mul_le_mul_right _ d).trans le_add_self
  obtain ⟨D, w109557, hD⟩ : ∃ D : ℕ, D ≠ 0 ∧ ∀ x : F, IsIntegral ℤ x → ∀ j, ∃ z : ℤ, v.repr x j = z / D := by
    refine ⟨(P (n + N + E (n + n * (N + 1)))).factorial, Nat.factorial_ne_zero _, fun x k j => ?_⟩
    have := hP F (n + N + E (n + n * (N + 1))) _ v _ (by omega) (fun j => (w743629 j).mono (by omega))
      ((key (fun j => Int.fract (v.repr x j)) (fun j => by
        rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le) (by
        simp only [Int.fract, sub_smul, Finset.sum_sub_distrib, v.sum_repr, Int.cast_smul_eq_zsmul]
        exact k.sub (.sum _ fun j _ => (w136914 j).smul _))).mono le_add_self) j
    rw [v.repr_sum_self] at this
    obtain ⟨r, hr⟩ := Nat.dvd_factorial (Rat.den_pos _) this.1
    refine ⟨⌊v.repr x j⌋ * (P (n + N + E (n + n * (N + 1)))).factorial + (Int.fract (v.repr x j)).num * r, ?_⟩
    rw [eq_div_iff (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), hr]
    push_cast
    rw [← Rat.mul_den_eq_num, Int.fract]
    ring
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w109557
  let ψ : (Fin (finrank ℚ F) → ℤ) →ₗ[ℤ] F := Fintype.linearCombination ℤ fun j => (D : ℚ)⁻¹ • v j
  have hψ : ∀ y, ψ y = ∑ j, ((y j : ℚ) / D) • v j := fun y => by
    simp only [ψ, Fintype.linearCombination_apply, div_eq_mul_inv, mul_smul, Int.cast_smul_eq_zsmul]
  obtain ⟨b, lb, sp⟩ := w581550 _ D w109557 ((integralClosure ℤ F).toSubmodule.comap ψ) fun j => by
    change IsIntegral ℤ (ψ _)
    rw [Fintype.linearCombination_apply_single, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast,
      mul_inv_cancel₀ D1, one_smul]
    exact w136914 j
  have m : ∀ j, IsIntegral ℤ (ψ (b j)) := fun j => sp.le (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨w, hw⟩ : ∃ w : _ → 𝓞 F, ∀ j, algebraMap (𝓞 F) F (w j) = ψ (b j) := ⟨fun j => ⟨_, m j⟩, fun _ => rfl⟩
  refine ⟨basisOfTopLeSpanOfCardEqFinrank w (fun x _ => ?_)
    (by rw [Fintype.card_fin, RingOfIntegers.rank]), fun j => ?_⟩
  · choose y hy using hD x x.isIntegral_coe
    have q : ψ y = x := by simp only [hψ, ← hy, v.sum_repr]
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
      (sp.ge (show IsIntegral ℤ (ψ y) from q ▸ x.isIntegral_coe))
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨t, RingOfIntegers.coe_injective ?_⟩
    rw [map_sum]
    refine Eq.trans ?_ q
    rw [← ht, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, map_zsmul, hw]
  · rw [coe_basisOfTopLeSpanOfCardEqFinrank]
    change w117227 _ (algebraMap (𝓞 F) F (w j))
    rw [hw, hψ]
    refine (key _ (fun k => ?_) (hψ _ ▸ m j)).mono ?_
    · rw [abs_div, Nat.abs_cast, div_le_one (by positivity), ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast lb j k
    · exact l

end w823596
