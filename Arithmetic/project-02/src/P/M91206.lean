import P.M35663

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : w209440 k d}

theorem v359387.w756187 (hb : v359387 φ b) {h : Fin k → A} (hh : v359387 φ h) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') : ∃ c ≠ (0 : ℂ), M.det = C c := by
  obtain ⟨M', hM'⟩ := hh.w227578 b
  have h1 : M' * M = 1 := by
    ext1 a a'
    refine congrFun (hb.w092355 (q := (M' * M) a) (q' := (1 : Matrix (Fin k) (Fin k) ℂ[X]) a) ?_) a'
    have h2 : ∑ l, aeval φ ((1 : Matrix (Fin k) (Fin k) ℂ[X]) a l) * b l = b a := by
      simp [Matrix.one_apply, apply_ite (aeval φ)]
    rw [h2, hM' a]
    simp only [hM, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  obtain ⟨c, hc, e⟩ := Polynomial.isUnit_iff.1 (Matrix.isUnit_det_of_left_inverse h1)
  exact ⟨c, hc.ne_zero, e.symm⟩

theorem w184541.w156719 (hF : w443776) (hA : w060579 A γ) (hk : 0 < k) (hφ : w371391 k φ.1)
    (hf : w371391 (k + 1) f.1) {D : ℂ[X]} (hD : w184541 k φ D) (hb : v359387 φ b) :
    ∃ c ≠ (0 : ℂ), ∀ T, (w715738 φ T).ncard = k → v376252 φ b T = c * D.eval T := by
  obtain ⟨b₀, c, hb₀, hc, w000881⟩ := hD
  obtain ⟨M, hM⟩ := hb₀.w227578 b
  obtain ⟨c', hc', w557112⟩ := hb₀.w756187 hb hM
  obtain ⟨G, hG⟩ := hb₀.w805554 hk
  obtain rfl : G = C c * D := w640262 <| by
    filter_upwards [w000881, w058383 hF hA hk hφ hf] with T h₁ h₂
    rw [← hG T h₂, h₁, eval_C_mul]
  refine ⟨c' ^ 2 * c, mul_ne_zero (pow_ne_zero _ hc') hc, fun T hT => ?_⟩
  rw [w099466 (finite_of_ncard_ne_zero (by omega)) hM, hG T hT, w557112, eval_C, eval_C_mul, mul_assoc]

theorem w219427 (hF : w443776) (hA : w060579 A γ) (hk : 0 < k) (hφ : w371391 k φ.1)
    (hf : w371391 (k + 1) f.1) : ∃! D : ℂ[X], D.Monic ∧ w184541 k φ D := by
  obtain ⟨b, hb⟩ := (hF A γ k φ f hA hk hφ hf).1
  have w000881 := w058383 hF hA hk hφ hf
  refine existsUnique_of_exists_of_unique ?_ fun D D' ⟨hm, hD⟩ ⟨hm', hD'⟩ => ?_
  · obtain ⟨G, hG⟩ := hb.w805554 hk
    obtain ⟨T, hT⟩ := w000881.exists
    have w736210 : G ≠ 0 := fun e => hb.w188318 hk hT (by rw [hG T hT, e, eval_zero])
    have hc := leadingCoeff_ne_zero.2 w736210
    refine ⟨_, monic_mul_leadingCoeff_inv w736210, b, G.leadingCoeff, hb, hc, w000881.mono fun T hT => ?_⟩
    rw [hG T hT, eval_mul, eval_C, mul_left_comm, mul_inv_cancel₀ hc, mul_one]
  · obtain ⟨c, hc, h⟩ := hD.w156719 hF hA hk hφ hf hb
    obtain ⟨c', -, h'⟩ := hD'.w156719 hF hA hk hφ hf hb
    have e : C c * D = C c' * D' := w640262 <| w000881.mono fun T hT => by
      rw [eval_C_mul, eval_C_mul, ← h T hT, h' T hT]
    obtain rfl : c = c' := by simpa [hm.leadingCoeff, hm'.leadingCoeff] using congrArg leadingCoeff e
    exact mul_left_cancel₀ (C_ne_zero.2 hc) e

end w439130.w705092.w742786
