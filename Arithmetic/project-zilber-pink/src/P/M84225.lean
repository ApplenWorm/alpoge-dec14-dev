import P.M82933
import P.M03563
import P.M19944
import P.M12715

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w209888.w417231
open Matrix Filter w581521.L w581521.H
open Module (finrank)

open Polynomial in
theorem w917848 (w109143 : w810138.F.w781405) (red : w883958) (w038768 : w149537) (w222901 : w112019) (w130284 : v783488.w832119) (w457948 : v783488.v824674) (cn : w964983.w731612) (lo : Z.w687506) (w526082 : w790329)
    (w779923 : w473236) (w777923 : w220970) (S : w911996) : w044606 S := fun D => by
  generalize S.C D = M
  obtain ⟨c, -⟩ := w130284 D
  have b := (M.base 3 three_pos dvd_rfl).1
  obtain ⟨k, hk⟩ := w008820 w038768 w222901 w457948 cn lo w526082 w777923 c b
  obtain ⟨c₀, PP, c0, w511153⟩ := red D
  obtain ⟨k₁, w456038, h1⟩ := ((eventually_ge_atTop 1).and ((eventually_all_finset PP).2 fun P _ => hk P c₀ c0)).exists
  obtain ⟨c₁, h2⟩ := w106452 (D := D) w779923 ((w825663 D.L ℤ).det.natAbs ^ 2)
  obtain ⟨e, he⟩ := w240538 (((C (k : ℝ) + 1) * (C (M.r 3 : ℝ) * (X * X) + X) ^ k₁ + X) ^ c₁)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one] at he
  refine ⟨e, fun y F η V B hi ho o d => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := w511153 y hi.1
  have g := v783488.w851393.w206181 hγ
  obtain ⟨o', ws', md'⟩ := v286093.v159054 w229411 w748808 g o
  have w512593 := ho.1
  have d0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have w858269 : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = finrank ℚ F + η + B + 2 := ⟨_, rfl⟩
  have w468464 : 2 ≤ X₀ := by linarith
  have w575353 : 0 ≤ (M.r 3 : ℝ) * (X₀ * X₀) := by positivity
  have r1 : (M.r 3 : ℝ) * (finrank ℚ F * η) ≤ M.r 3 * (X₀ * X₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) w512593 (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨Y, w223984, w408590⟩ := h1 P hP _ _ B (M.r 3 * (X₀ * X₀) + X₀) r o' (v286093.w497516 g d) (by linarith) (by linarith) (by
    rw [Z.w384949.w004847 b hi.1 hγ]
    exact (Real.exp_le_exp.2 (by linarith)).trans (depth w109143 hi ho))
  rw [md'] at w408590
  have w749787 : 2 ≤ (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have mono : ∀ j : ℕ, ((k + 1) * (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ + j) ^ c₁ ≤ (finrank ℚ F + η + B + j + 2) ^ e := fun j => by
    have w271445 : (0 : ℝ) ≤ j := j.cast_nonneg
    refine le_trans ?_ (he _ (by linarith))
    have a1 : X₀ ≤ finrank ℚ F + η + B + j + 2 := by linarith
    have a2 : (j : ℝ) ≤ finrank ℚ F + η + B + j + 2 := by linarith
    generalize (finrank ℚ F + η + B + j + 2 : ℝ) = X₁ at a1 a2
    have a3 : 0 ≤ X₁ := by linarith
    gcongr
  generalize (M.r 3 * (X₀ * X₀) + X₀) ^ k₁ = Z at w223984 w408590 w749787 mono
  have w078149 : 0 ≤ k * Z := by positivity
  obtain ⟨I, hI⟩ := h2 _ _ _ _ _ ((k + 1) * Z) _ Y (by linarith) (by linarith) (one_le_pow₀ (Real.one_le_exp (by linarith)))
    ((Real.exp_nat_mul Z k).symm.trans_le (Real.exp_le_exp.2 (by linarith))) w408590
  refine ⟨I, fun j Φ hΦ z => hI j Φ hΦ fun α N w425014 n m => ?_⟩
  obtain ⟨x, x1, w838305⟩ := ws'.ge ⟨w425014.hom.2 _ o'.1, m⟩
  replace w838305 : v089970 γ x = w343542 α *ᵥ v089970 γ y := w838305
  have w744003 := (w833697.w430843 (v783488.w851393.w206181 (inv_mem hγ))).mul (w425014.mul (w833697.w430843 g))
  rw [one_mul, mul_one] at w744003
  have ex : W.w039537 (w430843 γ⁻¹ * (α * w430843 γ)) y = x := by
    show w343542 (w430843 γ⁻¹ * (α * w430843 γ)) *ᵥ y = x
    rw [w932100, w932100, ← mulVec_mulVec, ← mulVec_mulVec, v286093.w555126, v286093.w555126, ← w838305, ← v286093.w963817, inv_mul_cancel, v286093.v834731]
  have w617143 := z _ _ w744003.hom w744003.w807418 (((Real.log_le_iff_le_exp (Nat.cast_pos.2 w744003.w807418.1)).2 n).trans (mono j)) (by rwa [ex])
  obtain ⟨s, -, w410163⟩ := (b.sep x x1.1 _ (v286093.w688049 g x1.1)).2 ⟨γ, hγ, rfl⟩
  rw [ex] at w617143
  rw [← w838305, w410163]
  exact (w615984 hΦ s (M.θ 3 x ∘ I)).trans (by rw [w617143, mul_zero])

end w581521.w209888.w417231
