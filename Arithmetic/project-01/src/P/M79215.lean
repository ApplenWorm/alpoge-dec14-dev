import Mathlib
set_option autoImplicit false

namespace w249175.P.w851393
open Set
theorem w502884 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Λ : AddSubgroup E} (h : Submodule.span ℝ (Λ : Set E) = ⊤) :
    (∃ C, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ) ∧ Dense {z : E | ∃ n : ℕ, n ≠ 0 ∧ n • z ∈ Λ} := by
  obtain ⟨s, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) (Λ : Set E)).1 (h ▸ Module.Finite.fg_top)
  let φ : (s → ℝ) → E := fun t => ∑ i, t i • i.1
  have w130284 : Continuous φ := by fun_prop
  have sj : Function.Surjective φ := fun z => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (by rw [Subtype.range_coe_subtype, Finset.setOf_mem, ← e, h]; trivial)
  have w846178 : ∀ m : s → ℤ, φ (fun i => m i) ∈ Λ := fun m => sum_mem fun i _ => by
    rw [Int.cast_smul_eq_zsmul]
    exact zsmul_mem (sub i.2) _
  refine ⟨⟨φ '' Icc 0 1, isCompact_Icc.image w130284, fun z => ?_⟩,
    Dense.mono ?_ (sj.denseRange.comp (DenseRange.piMap fun _ : s => Rat.denseRange_cast (𝕜 := ℝ)) w130284)⟩
  · obtain ⟨t, rfl⟩ := sj z
    refine ⟨_, ⟨fun i => Int.fract (t i), ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, rfl⟩, ?_⟩
    convert w846178 fun i => ⌊t i⌋ using 1
    simp only [φ, ← Finset.sum_sub_distrib, ← sub_smul, Int.self_sub_fract]
  · rintro _ ⟨q, rfl⟩
    choose m hm using fun i => Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨∏ i, (q i).den, Finset.prod_ne_zero_iff.2 fun i _ => (q i).den_nz, ?_⟩
    convert w846178 fun i => m i * (q i).num using 1
    refine Finset.smul_sum.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hm i]
    congr 1
    have : ((q i).den : ℝ) * q i = (q i).num := by exact_mod_cast Rat.den_mul_eq_num (q i)
    push_cast
    rw [← this, Pi.map_apply]
    ring
theorem v037707 {k I : Type} [Field k] {e : k →+* ℂ} {σ : ℂ →+* ℂ} (s : σ.comp e = e) {x v : I → ℂ} {y : I → k} {a c : ℂ} (x0 : x ≠ 0) (h : x = a • (e ∘ y))
    (h' : (fun i => σ (x i)) = c • v) : x = (a / σ a * c) • v := by
  have a0 : σ a ≠ 0 := (map_ne_zero σ).2 fun z => x0 (by rw [h, z, zero_smul])
  funext i
  have p : σ (x i) = c * v i := congrFun h' i
  have q : x i = a * e (y i) := congrFun h i
  rw [q, map_mul, show σ (e (y i)) = e (y i) from DFunLike.congr_fun s _] at p
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← p, ← mul_assoc, div_mul_cancel₀ _ a0, q]
theorem v343061 {k I : Type} [Field k] {e : k →+* ℂ} (fix : ∀ x : ℂ, (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ e.fieldRange, σ a = a) → σ x = x) → ∃ n, x ^ 1 ^ n ∈ e.fieldRange) {x : I → ℂ}
    (x0 : x ≠ 0) (h : ∀ σ : ℂ →+* ℂ, σ.comp e = e → ∃ c : ℂ, (fun i => σ (x i)) = c • x) : ∃ (c : ℂ) (η : I → k), x = c • (e ∘ η) := by
  obtain ⟨j, n⟩ := Function.ne_iff.1 x0
  replace n : x j ≠ 0 := n
  choose η hη using fun i => (fix (x i / x j) fun σ s => by
    obtain ⟨c, p⟩ := h σ (RingHom.ext fun a => s _ ⟨a, rfl⟩)
    have q : ∀ i, σ (x i) = c * x i := congrFun p
    rw [map_div₀, q i, q j, mul_div_mul_left _ _ (left_ne_zero_of_mul ((q j).symm.trans_ne ((map_ne_zero σ).2 n)))]).choose_spec
  refine ⟨x j, η, funext fun i => ?_⟩
  rw [Pi.smul_apply, Function.comp_apply, hη, one_pow, pow_one, smul_eq_mul, mul_div_cancel₀ _ n]
end w249175.P.w851393
