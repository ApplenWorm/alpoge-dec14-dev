module

public import P.M88671

@[expose] public section

noncomputable section

namespace w387988.w623502

open Polynomial w387988.w897473

variable {k E : Type} [Field k] [Field E] [Algebra k E]

private theorem w737200 {t : E} (ht : t ≠ 0) {p : k[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) : aeval t p * t⁻¹ ^ n = aeval t⁻¹ (reflect n p) := by
  let _ : Invertible t := invertibleOfNonzero ht
  have h := eval₂_reflect_mul_pow (algebraMap k E) t n p hp
  rw [invOf_eq_inv] at h
  rw [aeval_def, aeval_def, ← h, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]

private theorem w033785 (A : Subalgebra k E) {G : k[X][X]} {t y θ : E} {n : ℕ}
    (hA : ∀ p : k[X], p.natDegree ≤ n → aeval t p / θ ∈ A) (hG : w027929 G n)
    (hy : w492717 G t y = 0) : IsIntegral A (aeval t G.leadingCoeff * y / θ) := by
  by_cases hℓ : aeval t G.leadingCoeff = 0
  · rw [hℓ, zero_mul, zero_div]
    exact isIntegral_zero
  have hlifts : C θ⁻¹ * G.map (aeval t : k[X] →ₐ[k] E).toRingHom ∈ lifts (algebraMap A E) := by
    rw [lifts_iff_coeff_lifts]
    intro a
    rw [coeff_C_mul, coeff_map, mul_comm, ← div_eq_mul_inv]
    exact ⟨⟨_, hA _ (hG.2 a)⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := mem_lifts _ |>.1 hlifts
  have w432456 : aeval y Q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hQ, eval_mul, eval_C, eval_map]
    rw [w492717] at hy
    rw [hy, mul_zero]
  have hlead : algebraMap A E Q.leadingCoeff = aeval t G.leadingCoeff / θ := by
    rw [← leadingCoeff_map_of_injective Subtype.val_injective, hQ, leadingCoeff_mul,
      leadingCoeff_C, leadingCoeff_map_of_leadingCoeff_ne_zero _ hℓ, mul_comm, div_eq_mul_inv]
    rfl
  have h := isIntegral_leadingCoeff_smul Q y w432456
  rwa [Algebra.smul_def, hlead, div_mul_eq_mul_div] at h

private theorem w611760 (A : Subalgebra k E) {G φ : k[X][X]} {t y r θ : E}
    {n : ℕ} (hθ : θ ≠ 0) (hA : ∀ p : k[X], p.natDegree ≤ n → aeval t p / θ ∈ A)
    (hinv : θ⁻¹ ∈ A) (hG : w027929 G n) (hφ : w027929 φ n) (hy : w492717 G t y = 0)
    (hr : r ^ 2 = w492717 φ t y) :
    IsIntegral A (aeval t G.leadingCoeff ^ n * r / θ ^ (n + 1)) := by
  set ℓ := aeval t G.leadingCoeff
  have hz := w033785 A hA hG hy
  have hsum : (ℓ ^ n * r / θ ^ (n + 1)) ^ 2 * θ = ∑ b ∈ Finset.range (n + 1),
      aeval t (φ.coeff b) / θ * (ℓ / θ) ^ (2 * n - b) * (ℓ * y / θ) ^ b := by
    have h2 : (ℓ ^ n * r / θ ^ (n + 1)) ^ 2 * θ = ℓ ^ (2 * n) * r ^ 2 / θ ^ (2 * n + 1) := by
      field_simp
      ring
    rw [h2, hr, w492717, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hφ.1), Finset.mul_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨c, hc⟩ : ∃ c, 2 * n = b + c := ⟨2 * n - b, by grind⟩
    rw [hc, Nat.add_sub_cancel_left]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  have w220495 : IsIntegral A ((ℓ ^ n * r / θ ^ (n + 1)) ^ 2 * θ) := by
    rw [hsum]
    refine IsIntegral.sum _ fun b _ => IsIntegral.mul ?_ (hz.pow b)
    have hc := A.mul_mem (hA _ (hφ.2 b)) (A.pow_mem (hA _ (hG.2 G.natDegree)) (2 * n - b))
    exact isIntegral_algebraMap (x := (⟨_, hc⟩ : A))
  refine IsIntegral.of_pow two_pos ?_
  have hsq : (ℓ ^ n * r / θ ^ (n + 1)) ^ 2 = θ⁻¹ * ((ℓ ^ n * r / θ ^ (n + 1)) ^ 2 * θ) := by
    field_simp
  rw [hsq]
  exact (isIntegral_algebraMap (x := (⟨_, hinv⟩ : A))).mul w220495

theorem w293280 : w686055 := by
  intro k E _ _ _ G φ t y r n i j ht _ hG hφ hy hr hi hj
  set ℓ := aeval t G.leadingCoeff
  constructor
  · set A := Algebra.adjoin k {t}
    have hA : ∀ p : k[X], p.natDegree ≤ n → aeval t p / 1 ∈ A := fun p _ => by
      rw [div_one]
      exact aeval_mem_adjoin_singleton k t
    have hinv : (1 : E)⁻¹ ∈ A := by
      rw [inv_one]
      exact A.one_mem
    have hz := w033785 A hA hG hy
    have hw := w611760 A one_ne_zero hA hinv hG hφ hy hr
    simpa only [div_one, one_pow] using (hz.pow i).mul (hw.pow j)
  · set A := Algebra.adjoin k {t⁻¹}
    have hA : ∀ p : k[X], p.natDegree ≤ n → aeval t p / t ^ n ∈ A := fun p hp => by
      rw [div_eq_mul_inv, ← inv_pow, w737200 ht hp]
      exact aeval_mem_adjoin_singleton k _
    have hinv : (t ^ n)⁻¹ ∈ A := by
      rw [← inv_pow]
      exact A.pow_mem (Algebra.self_mem_adjoin_singleton k _) n
    have hz := w033785 A hA hG hy
    have hw := w611760 A (pow_ne_zero n ht) hA hinv hG hφ hy hr
    obtain ⟨e, he⟩ : ∃ e, 2 * n ^ 2 = n * i + n * (n + 1) * j + e := by
      refine ⟨2 * n ^ 2 - (n * i + n * (n + 1) * j), ?_⟩
      have : n * i + n * (n + 1) * j ≤ 2 * n ^ 2 := by
        interval_cases j <;> nlinarith
      omega
    have heq : (ℓ * y) ^ i * (ℓ ^ n * r) ^ j / t ^ (2 * n ^ 2) =
        (ℓ * y / t ^ n) ^ i * (ℓ ^ n * r / (t ^ n) ^ (n + 1)) ^ j * t⁻¹ ^ e := by
      rw [he]
      ring
    rw [heq]
    refine ((hz.pow i).mul (hw.pow j)).mul ?_
    exact isIntegral_algebraMap
      (x := (⟨_, A.pow_mem (Algebra.self_mem_adjoin_singleton k _) e⟩ : A))

end w387988.w623502
