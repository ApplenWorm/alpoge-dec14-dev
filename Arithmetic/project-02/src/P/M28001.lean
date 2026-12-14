import P.M83199
import P.M92195
import P.M88815

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w152914
open w541206

variable {R : Type} [CommRing R]

private lemma w385889 {σ : Type} (u : σ → PowerSeries R) (P : MvPolynomial σ R) :
    HahnSeries.ofPowerSeries ℤ R (aeval u P) = aeval (fun i => HahnSeries.ofPowerSeries ℤ R (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, w752861, PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => simp [map_mul, hp]

private lemma w248803 {σ : Type} (u : σ → PowerSeries R) (P : MvPolynomial σ R) :
    PowerSeries.constantCoeff (aeval u P) = eval (fun i => PowerSeries.constantCoeff (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => simp [map_mul, hp]

private lemma w495092 (p : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  simpa [hn] using this

private lemma w977480 (p : PowerSeries R) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff 0 = PowerSeries.constantCoeff p := by
  have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) p 0
  simpa using this

theorem w723125 (δ : ℕ) (G : w042895 R) (hG : G.IsHomogeneous δ) (h0 : eval ![0, 1, 0] G = 0)
    (hu : IsUnit (w466165 G (![0, 1, 0] : Fin 3 → R) 2)) :
    ∃ X ρ, X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ w863326 G ![0, 1, 0] X ρ := by
  classical
  set φ := HahnSeries.ofPowerSeries ℤ R with hφ
  let v : Fin 3 → PowerSeries R := ![PowerSeries.X, 1, 0]
  let f := MvPolynomial.aeval (fun j => if j = 2 then Polynomial.X else Polynomial.C (v j)) G
  have w144612 : ∀ a : PowerSeries R, PowerSeries.constantCoeff a = 0 →
      (fun i => PowerSeries.constantCoeff (Function.update v 2 a i)) = ![0, 1, 0] := by
    intro a ha
    funext j; fin_cases j <;> simp [v, ha]
  have w564680 : w466165 G (![0, 1, 0] : Fin 3 → R) 2 = eval ![0, 1, 0] (pderiv 2 G) := by
    simp [w466165]
  have h₁ : f.eval 0 ∈ Ideal.span {(PowerSeries.X : PowerSeries R)} := by
    rw [w438592.w226772.w675404.w165198, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
      w248803, w144612 0 (map_zero _), h0]
  have h₂ : IsUnit (f.derivative.eval 0) := by
    rw [w438592.w226772.w675404.w409434, w438592.w226772.w675404.w165198, PowerSeries.isUnit_iff_constantCoeff,
      w248803, w144612 0 (map_zero _), ← w564680]
    exact hu
  obtain ⟨a, ha, ha0⟩ := w438592.w226772.w675404.w122068 _ f 0 h₁ h₂
  rw [sub_zero, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at ha0
  rw [Polynomial.IsRoot, w438592.w226772.w675404.w165198] at ha
  set u := Function.update v 2 a with hu'
  have hcu := w144612 a ha0
  have hg2 : IsUnit (aeval u (pderiv 2 G)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, w248803, hcu, ← w564680]
    exact hu
  set X : Fin 3 → R⸨X⸩ := fun i => φ (u i) with hX
  set w : R⸨X⸩ := φ ↑(hg2.unit⁻¹) with hw
  have w966046 : X 0 = HahnSeries.single 1 1 := by
    simp [hX, u, v, hφ, HahnSeries.ofPowerSeries_X]
  have hX1 : X 1 = 1 := by simp [hX, u, v]
  have hGX : aeval X G = 0 := by
    rw [hX, ← w385889, ha, map_zero]
  have w711106 : ∀ i, aeval X (pderiv i G) = φ (aeval u (pderiv i G)) := fun i => by
    rw [hX, w385889]
  have w316762 : w * aeval X (pderiv 2 G) = 1 := by
    rw [w711106, hw, ← map_mul, IsUnit.val_inv_mul, map_one]
  have hD1 : LaurentSeries.hasseDeriv R 1 (HahnSeries.single (1 : ℤ) (1 : R)) = 1 := by
    rw [LaurentSeries.hasseDeriv_single]
    simp
  have hD0 : LaurentSeries.hasseDeriv R 1 (1 : R⸨X⸩) = 0 := by
    rw [← HahnSeries.single_zero_one, LaurentSeries.hasseDeriv_single]
    simp
  have hchain := w438592.w226772.w885059.w165383 X G
  simp only [hGX, map_zero, Fin.sum_univ_three, w966046, hX1, LaurentSeries.derivative_apply, hD1, hD0,
    mul_one, mul_zero, add_zero] at hchain
  have w280543 := congrArg (aeval X) hG.sum_X_mul_pderiv
  rw [map_nsmul, hGX, smul_zero, map_sum, Fin.sum_univ_three] at w280543
  simp only [map_mul, aeval_X, w966046, hX1, one_mul] at w280543
  refine ⟨X, -w, w966046, hX1, hGX, fun i => ⟨?_, fun n hn => w495092 _ hn⟩,
    fun n hn => ?_, ?_, ?_⟩
  · rw [w977480]
    exact congrFun hcu i
  · rw [HahnSeries.coeff_neg, hw, w495092 _ hn, neg_zero]
  · rw [HahnSeries.coeff_neg, hw, w977480]
    exact ((hg2.unit⁻¹).isUnit.map _).neg
  · funext j
    fin_cases j <;> simp [cross_apply, w466165, w966046, hX1, hD0, hD1]
    · linear_combination (-(LaurentSeries.hasseDeriv R 1 (X 2))) * w316762 + (-w) * hchain
    · linear_combination (-(X 2) + HahnSeries.single 1 1 * LaurentSeries.hasseDeriv R 1 (X 2)) * w316762 +
        w * w280543 + (HahnSeries.single 1 1 * w) * hchain
    · linear_combination (-1 : R⸨X⸩) * w316762

end w439130.w705092.w151119.w152914
