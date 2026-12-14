import Mathlib
set_option autoImplicit false

namespace w249175.P.Sub
open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Λ : AddSubgroup E} {U : Submodule ℂ E}

theorem gen [FiniteDimensional ℂ E] (d : DiscreteTopology Λ) : ∃ (k : ℕ) (v : Fin k → E), ∀ l, l ∈ Λ ↔ ∃ a : Fin k → ℤ, ∑ j, a j • v j = l := by
  have : DiscreteTopology Λ.toIntSubmodule := d
  obtain ⟨k, v, h⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 (inferInstance : Module.Finite ℤ Λ.toIntSubmodule))
  exact ⟨k, v, fun l => (SetLike.ext_iff.1 h l).symm.trans (Submodule.mem_span_range_iff_exists_fun ℤ)⟩
theorem v651521 [FiniteDimensional ℂ E] (d : DiscreteTopology Λ) (h : ∀ x ∈ Λ, ∃ l ∈ Λ, x - 2 • l ∈ U) : ∀ x ∈ Λ, x ∈ U := fun x m => by
  have : DiscreteTopology Λ.toIntSubmodule := d
  obtain ⟨r, r1, r2⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (Ideal.span {(2 : ℤ)}) (Λ.toIntSubmodule.map (U.mkQ.restrictScalars ℤ))
    ((Module.Finite.iff_fg.1 inferInstance).map _) (by
      rintro _ ⟨x, m, rfl⟩
      obtain ⟨l, a, b⟩ := h x m
      rw [show U.mkQ.restrictScalars ℤ x = (2 : ℤ) • U.mkQ.restrictScalars ℤ l from ((Submodule.Quotient.eq U).2 b).trans (by simp [two_smul])]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ⟨l, a, rfl⟩)
  have w575353 : (r : ℂ) ≠ 0 := Int.cast_ne_zero.2 fun z => by have := Ideal.mem_span_singleton.1 r1; omega
  have := r2 _ ⟨x, m, rfl⟩
  rw [← Int.cast_smul_eq_zsmul ℂ, smul_eq_zero_iff_right w575353] at this
  exact (Submodule.Quotient.mk_eq_zero U).1 this
theorem v500975 [FiniteDimensional ℂ E] (d : DiscreteTopology Λ) {n : ℕ} (n0 : n ≠ 0) : ∃ (T : Type) (_ : Fintype T) (t : T → E), (∀ i, n • t i ∈ Λ) ∧
    ∀ z, ∀ l ∈ Λ, n • z - l ∈ U → ∃ i, ∃ w : U, z - (t i + w) ∈ Λ := by
  obtain ⟨k, v, h⟩ := gen d
  have c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n0
  have p : (0 : ℤ) < n := by omega
  refine ⟨Fin k → Finset.Ico (0 : ℤ) n, inferInstance, fun r => (n : ℂ)⁻¹ • ∑ j, (r j).1 • v j, fun r => ?_, fun z l m u => ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ c]
    exact (h _).2 ⟨_, rfl⟩
  obtain ⟨a, rfl⟩ := (h l).1 m
  refine ⟨fun j => ⟨a j % n, Finset.mem_Ico.2 ⟨Int.emod_nonneg _ p.ne', Int.emod_lt_of_pos _ p⟩⟩, ⟨_, U.smul_mem (n : ℂ)⁻¹ u⟩, (h _).2 ⟨fun j => a j / n, smul_right_injective E c ?_⟩⟩
  simp only [smul_sub, smul_add, smul_inv_smul₀ c]
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, Finset.smul_sum, add_sub_left_comm, sub_add_cancel_left, neg_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [← natCast_zsmul, smul_smul, ← sub_smul, Int.emod_def, sub_sub_cancel]
theorem w115587 [FiniteDimensional ℂ E] (h : ∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set E)) : ∃ C : Set U, IsCompact C ∧ ∀ w : U, ∃ x ∈ C, (w : E) - x ∈ Λ := by
  obtain ⟨v, m, s, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (U ∩ Λ : Set E)
  have := FiniteDimensional.proper ℂ U
  refine ⟨_, isCompact_closedBall 0 (∑ j, ‖v j‖), fun w => ?_⟩
  obtain ⟨t, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (s.ge (h w w.2))
  refine ⟨⟨∑ j, Int.fract (t j) • v j, U.sum_mem fun j _ => U.smul_of_tower_mem _ (m j).1⟩, mem_closedBall_zero_iff.2 (show ‖∑ j, Int.fract (t j) • v j‖ ≤ _ from norm_sum_le_of_le _ fun j _ =>
    (norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le)), ?_⟩
  rw [← e, ← Finset.sum_sub_distrib]
  exact Λ.sum_mem fun j _ => by rw [← sub_smul, Int.self_sub_fract, Int.cast_smul_eq_zsmul]; exact Λ.zsmul_mem (m j).2 _

variable {K ι : Type} [Field K]
theorem w479638 {σ : Type} (π : σ → ι) (c : K) (m : MvPolynomial σ K) : ∃ q : MvPolynomial ι K, ∀ P : ι → K, eval P q = eval₂ (RingHom.id K) (fun x => c * P (π x)) m :=
  ⟨eval₂Hom C (fun x => C c * X (π x)) m, fun P => RingHom.congr_fun (f := (eval P).comp _) (g := eval₂Hom _ _) (ringHom_ext (by simp) (by simp)) m⟩
theorem v333374 (α : ι →₀ ℕ) {d : ℕ} (h : α.degree = d) : ∃ w : Fin d → ι, ∀ x : ι → K, ∏ s, x (w s) = ∏ i ∈ α.support, x i ^ α i := by
  obtain rfl : α.toMultiset.toList.length = d := by rw [Multiset.length_toList, Finsupp.card_toMultiset]; exact h
  refine ⟨fun s => α.toMultiset.toList[s.1], fun x => ?_⟩
  rw [Fin.prod_univ_fun_getElem, Multiset.prod_map_toList, Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index pow_zero pow_add]
  rfl
theorem v489398 [Fintype ι] [Infinite K] (P : MvPolynomial ι K) {b : ι → K} (h : eval b P ≠ 0) : ∃ (d : ℕ) (φ : (Fin d → ι) → K), ∑ w, φ w * ∏ s, b (w s) ≠ 0 ∧
    ∀ a : ι → K, (∀ t : K, eval (t • a) P = 0) → ∑ w, φ w * ∏ s, a (w s) = 0 := by
  classical
  rw [eval_eq, ← Finset.sum_fiberwise_of_maps_to (g := Finsupp.degree) fun α m => Finset.mem_image_of_mem _ m] at h
  obtain ⟨d, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  choose w hw using fun α : P.support.filter (Finsupp.degree · = d) => v333374 (K := K) α.1 (Finset.mem_filter.1 α.2).2
  have e : ∀ x : ι → K, ∑ u, (∑ α, if w α = u then P.coeff α.1 else 0) * ∏ s, x (u s) = ∑ α ∈ P.support.filter (Finsupp.degree · = d), P.coeff α * ∏ i ∈ α.support, x i ^ α i := fun x => by
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm, ← Finset.sum_coe_sort (Finset.filter _ _)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, hw]
  refine ⟨d, _, (e b).trans_ne h, fun a z => (e a).trans ?_⟩
  have : ∑ α ∈ P.support, Polynomial.monomial α.degree (P.coeff α * ∏ i ∈ α.support, a i ^ α i) = 0 := Polynomial.funext fun t => by
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← z t, eval_eq]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Polynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    ring
  simpa [Polynomial.coeff_monomial, Finset.sum_filter] using congrArg (Polynomial.coeff · d) this
end w249175.P.Sub
