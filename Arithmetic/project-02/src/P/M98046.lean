module
public import P.M84852

@[expose] public section

noncomputable section
namespace w387988.w607049.w726380
open MvPolynomial w439130.V.w618655

theorem w248803 {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (P : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w P) = aeval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw0]

theorem v686540.w339244 {ι T F : Type} [Field F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    {J : MvPolynomial ι ℤ} (w513829 : aeval x J ≠ 0) {N b : ℕ}
    {f : MvPowerSeries T F} (h : v686540 w J N b f) (hf : f ≠ 0)
    (hnew : ∀ P : MvPolynomial ι ℤ, v992012 b P →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) P ≠ 0 →
        aeval x P ≠ 0) :
    MvPowerSeries.constantCoeff f ≠ 0 := by
  obtain ⟨A, hA, hfA⟩ := h
  have hj0 : MvPowerSeries.constantCoeff (aeval w J) = aeval x J := w248803 hw0 J
  have hj : IsUnit (aeval w J) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hj0]
    exact w513829.isUnit
  have w056385 : aeval w A ≠ 0 := by
    rw [← hfA]
    exact fun h0 => hf ((hj.pow N).mul_left_eq_zero.mp h0)
  have hfr : aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) A ≠ 0 := by
    have w428092 : aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) A =
        algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w A) := by
      rw [← MvPolynomial.aeval_algebraMap_apply]
      rfl
    rw [w428092]
    exact fun h0 => w056385 (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  have hxA := hnew A hA hfr
  have hc := congrArg MvPowerSeries.constantCoeff hfA
  rw [map_mul, map_pow, hj0, w248803 hw0] at hc
  intro h0
  rw [h0, zero_mul] at hc
  exact hxA hc.symm

theorem w423179 {σ F : Type} [Field F] {g : MvPowerSeries σ F}
    (hg : MvPowerSeries.constantCoeff g ≠ 0) (f : MvPowerSeries σ F) (t : σ) :
    g ^ 2 * MvPowerSeries.pderiv t (f * g⁻¹) =
      g * MvPowerSeries.pderiv t f - f * MvPowerSeries.pderiv t g := by
  have e : g * g⁻¹ = 1 := MvPowerSeries.mul_inv_cancel g hg
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPowerSeries.pderiv_inv']
  linear_combination (g * MvPowerSeries.pderiv t f -
    f * MvPowerSeries.pderiv t g * (g * g⁻¹ + 1)) * e

end w387988.w607049.w726380
