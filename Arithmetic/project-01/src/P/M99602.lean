import P.M55593

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013

namespace w935227

variable {A : v166225} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem w073068 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : w837720 A.F (s * t) = w837720 A.F s * w837720 A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem w650706 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ v747052.Sub.v663963 (w837720 A.F t) (⊥ : A.M.Sub κ) =
      S ⊓ v747052.Sub.v663963 (w837720 A.F t) (⊥ : A.M.Sub κ) := by
  rw [w073068, ← v747052.Sub.v915491, inf_assoc, ← v747052.Sub.v584414, inf_bot_eq]

theorem w158811 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ)).map (w837720 A.F t) =
      S.map (w837720 A.F t) ⊓ v747052.Sub.v663963 (w837720 A.F s) (⊥ : A.M.Sub μ) := by
  rw [w073068, ← v747052.Sub.v915491, v747052.Sub.w394889]

theorem v373724 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (w837720 A.F (s * t)) = (S.map (w837720 A.F t)).map (w837720 A.F s) := by
  rw [w073068, v747052.Sub.v708928]

theorem w106418 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.w752167 t S ≠ ∞) :
    A.B.v918804 t S = (A.B.w752167 t S).toReal := by
  rw [w585747.w752167, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), w585747.v918804]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem w434081 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.tow058570.v968609 S) (hS' : A.B.tow058570.v968609 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.B.v918804 t S + A.B.v918804 t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * (A.B.w546686 ℓ t S + A.B.w546686 ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [w106418 h, w106418 h', ← ENNReal.toReal_add h h', w585747.w752167, w585747.w752167,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem w553196 (mul : w900469) {S : A.M.Sub ι} (hS : A.B.tow058570.v968609 S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.v918804 (s * t) S + A.B.v918804 t (S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.v918804 s (S.map (w837720 A.F t)) + A.B.v918804 t S := by
  have hK : A.B.tow058570.v968609 (S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    v747052.v968609.inf hS (v747052.v968609.comap _ (v747052.v968609.bot μ))
  rw [w434081 hS hK, w434081 (v747052.v968609.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ => (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end w935227

theorem w267425 (mul : w900469) : w935227 := by
  intro A ι κ μ _ _ _ s t S hS
  have := w935227.w553196 mul hS s t
  simp only [v542752, w935227.w650706, w935227.w158811, w935227.v373724]
  linarith

end w439130.w906888.v602443.w514021.v262492
