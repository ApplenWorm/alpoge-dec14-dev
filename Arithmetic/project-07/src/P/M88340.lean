module
public import P.M09210

public section

namespace w439130.v262029.v131027

open w387988 Complex Matrix
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Real

variable {p : ℕ} [Fact p.Prime]

private lemma w778161 (τ : ℍ) (s k : ℕ) (hsk : 3 + s = 2 * k) :
    (-I * (τ : ℂ)) ^ (3 / 2 : ℂ) * Complex.sqrt (τ : ℂ) ^ s * (τ : ℂ) ^ (-(k : ℤ)) =
      exp (log (-I) * (3 / 2)) := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  have w379370 : arg (-I) + arg (τ : ℂ) ∈ Set.Ioc (-π) π := by
    rw [arg_neg_I]
    have h0 : 0 ≤ arg (τ : ℂ) := arg_nonneg_iff.mpr τ.im_pos.le
    have h1 : arg (τ : ℂ) ≤ π := arg_le_pi _
    constructor <;> linarith [Real.pi_pos]
  have hk : (τ : ℂ) ^ k = exp (k * log τ) := by rw [exp_nat_mul, exp_log hτ]
  rw [cpow_def_of_ne_zero (mul_ne_zero hI hτ), log_mul hI hτ w379370, sqrt_eq_exp hτ, ← exp_nat_mul,
    _root_.zpow_neg, zpow_natCast, hk, ← exp_neg, ← exp_add, ← exp_add]
  congr 1
  have h : (3 : ℂ) + s = 2 * k := by exact_mod_cast hsk
  linear_combination (log (τ : ℂ) / 2) * h

private lemma w427542 (τ : ℍ) :
    ModularForm.eta ((ModularGroup.S • τ : ℍ) : ℂ) =
      (Complex.sqrt I)⁻¹ * (Complex.sqrt τ * ModularForm.eta τ) := by
  rw [modular_S_smul]
  simpa [neg_div, inv_neg] using ModularForm.eta_comp_eq_csqrt_I_inv τ.2

private lemma w443964 {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : w106290 ρ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x y,
      ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S) x y =
        c * w341795 (-2 * x * y) := by
  obtain ⟨c, hc⟩ := hρ.2.2.1 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S)
    (by simp [ModularGroup.coe_S])
  refine ⟨c, fun hc0 => ?_, fun x y => ?_⟩
  swap
  · rw [hc]
    congr 2
    simp [ModularGroup.coe_S]
  have hu := hρ.1 (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S)
  have hz : ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S) = 0 := by
    ext x y
    simp [hc x y, hc0]
  rw [hz, zero_mul] at hu
  exact zero_ne_one hu

private lemma w103140 (x y : Fin 3 → ZMod p) :
    ∏ i, w341795 (-2 * x i * y i) = w341795 (-2 * (x ⬝ᵥ y)) := by
  simp only [w341795, Fin.prod_univ_three, dotProduct, Fin.sum_univ_three,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem w697344 (h : w476612) : w975396 := by
  intro p n s k _ κ ρ hp hθ hκ hρ
  obtain ⟨C₀, hC₀⟩ := h p n κ hp hθ.1 hκ
  obtain ⟨c, hc, w753317⟩ := w443964 hρ
  have hsk : 3 + s = 2 * k := by
    rcases hθ.2.2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rfl
  refine ⟨C₀ * exp (log (-I) * (3 / 2)) * (Complex.sqrt I)⁻¹ ^ s / c ^ 3, fun τ x => ?_⟩
  have w570746 : w849359 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S)
      (w349535 κ s τ) x = c ^ 3 * (ModularForm.eta τ ^ s *
        ∑ y, w341795 (-2 * (x ⬝ᵥ y)) * w453003 κ τ y) := by
    simp only [w849359, w349535, w753317, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, w103140, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have w651705 : ∀ D X : ℂ, D / c ^ 3 * (c ^ 3 * X) = D * X := fun D X => by field_simp
  rw [ModularForm.SL_slash_apply, w570746, w651705]
  simp only [w349535]
  rw [hC₀, w427542, ModularGroup.denom_S, mul_pow, mul_pow]
  linear_combination (C₀ * (∑ y, w341795 (-2 * (x ⬝ᵥ y)) * w453003 κ τ y) *
    (Complex.sqrt I)⁻¹ ^ s * ModularForm.eta τ ^ s) * w778161 τ s k hsk

end w439130.v262029.v131027
