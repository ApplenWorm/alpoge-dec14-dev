import Mathlib
import P.M88794
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w468798

private lemma w508667 (hJ1 : w585370) {g : ℕ} {τ : w300491 g} (hτ : τ ∈ w499241 g)
    {a : v460876 g ℝ} (ha : a ∈ pp (w473444 τ)) (w000881 : ev τ (a.map ofReal) = 0) : a = 0 := by
  obtain ⟨hcx, -, hinj⟩ := hJ1 g τ hτ
  apply hinj
  set P : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ := fromRows τ (1 : w300491 g) with hP
  set M := a.map ofReal * P with w357003
  have hanti : a * w473444 τ + w473444 τ * a = 0 := by simpa [pp] using ha
  have w674141 : (w473444 τ).map ofReal * a.map ofReal = -(a.map ofReal * (w473444 τ).map ofReal) := by
    have h := congrArg ofRealHom.mapMatrix hanti
    rw [map_add, map_mul, map_mul, map_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have htop : M.toRows₁ = τ * M.toRows₂ := by
    have h : fromCols (1 : w300491 g) (-τ) * fromRows M.toRows₁ M.toRows₂ = 0 := by
      rw [fromRows_toRows, w357003, ← Matrix.mul_assoc]
      exact w000881
    rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul] at h
    exact sub_eq_zero.mp h
  have hM : M = P * M.toRows₂ := by
    conv_lhs => rw [← fromRows_toRows M, htop]
    rw [hP, fromRows_mul, Matrix.one_mul]
  have h1 : (w473444 τ).map ofReal * M = -(I • M) := by
    rw [w357003, ← Matrix.mul_assoc, w674141, Matrix.neg_mul, Matrix.mul_assoc, hcx, Matrix.mul_smul]
  have h2 : (w473444 τ).map ofReal * M = I • M := by
    calc (w473444 τ).map ofReal * M = (w473444 τ).map ofReal * (P * M.toRows₂) := by rw [← hM]
      _ = I • (P * M.toRows₂) := by rw [← Matrix.mul_assoc, hcx, Matrix.smul_mul]
      _ = I • M := by rw [← hM]
  have h3 : (2 * I) • M = 0 := by
    rw [mul_smul, two_smul]
    nth_rewrite 1 [← h2]
    rw [h1, neg_add_cancel]
  exact (smul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)

theorem w646060 : w645978 := by
  intro hJ1 g τ hτ L E hL hE
  let φ : L →ₗ[ℝ] E :=
    { toFun := fun a => ⟨ev τ ((a : v460876 g ℝ).map ofReal), hE a a.2⟩
      map_add' := fun a b => by
        ext1
        simp [ev, Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by
        ext1
        have w428092 : ((c • (a : v460876 g ℝ)).map ofReal) = (c : ℂ) • (a : v460876 g ℝ).map ofReal := by
          ext i j
          simp
        show ev τ (((c • a : L) : v460876 g ℝ).map ofReal) = c • ev τ ((a : v460876 g ℝ).map ofReal)
        rw [Submodule.coe_smul, w428092, ev, ev, Matrix.mul_smul, Matrix.smul_mul, Complex.coe_smul] }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have w000881 : ev τ ((a : v460876 g ℝ).map ofReal) = 0 := congrArg Subtype.val ha
    exact Subtype.ext (w508667 hJ1 hτ (hL a.2) w000881)
  calc Module.finrank ℝ L ≤ Module.finrank ℝ E := LinearMap.finrank_le_finrank_of_injective hφ
    _ = Module.finrank ℝ ℂ * Module.finrank ℂ E := (Module.finrank_mul_finrank ℝ ℂ E).symm
    _ = 2 * Module.finrank ℂ E := by rw [Complex.finrank_real_complex]

end w810138.w468798
