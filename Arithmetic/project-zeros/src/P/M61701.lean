module

public import P.M09698
public import P.M38689
public import P.M52753
public import P.M54249
public import P.M14974
public import P.M44795

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w598763

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w154711 : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)],
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ X : w131897 → w799124 𝓔 N, w369767 X →
      w225675 ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y X) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  refine ⟨0, 5000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 Q _ hQ J X hX
  classical
  have hΘ : (100 : ℝ) ≤ Θ := hS.w076532
  have w017821 : Θ ^ 5000 ≤ sc.T := hS.w241964
  have w404670 : 0 ≤ sc.T := le_trans (pow_nonneg (by linarith) _) w017821
  have w846707 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670 _
  have w404545 : 4 * Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (4 * Θ ^ 4) ^ 1000 ≤ Θ ^ 5000 := by
      have e1 : (4 * Θ ^ 4) ^ 1000 = 4 ^ 1000 * Θ ^ 4000 := by ring
      have e2 : Θ ^ 5000 = Θ ^ 1000 * Θ ^ 4000 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) 1000) (by positivity)
    have h2 : (0 : ℝ) ≤ 4 * Θ ^ 4 := by positivity
    have h3 : ((4 * Θ ^ 4) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ = 4 * Θ ^ 4 :=
      Real.pow_rpow_inv_natCast h2 (by norm_num)
    calc 4 * Θ ^ 4 = ((4 * Θ ^ 4) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ := h3.symm
      _ ≤ sc.T ^ ((1000 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) (h1.trans w017821) (by positivity)
      _ = sc.T ^ (1 / 1000 : ℝ) := by norm_num
  have hcard : (Fintype.card (w536022 κ m) : ℝ) ≤ Θ ^ 4 := by
    have hm : (m : ℝ) ≤ r := by exact_mod_cast hS.w340158
    have h1 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (2 * Θ) :=
      mul_le_mul hS.w823281 (by linarith [hS.r_le]) (by positivity) (by linarith)
    have h2 : Θ ^ 2 * 2 ≤ Θ ^ 2 * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg Θ)
    simp only [w536022, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have w463900 : Real.log (Fintype.card (w231710 (κ := κ) Q)) ≤
      Fintype.card (w536022 κ m) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
    simp only [w231710, Fintype.card_pi, ZMod.card]
    push_cast
    rw [Real.log_prod (fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α.2)))]
    calc ∑ α : w536022 κ m, Real.log (Q α.2 : ℝ) ≤ ∑ _α : w536022 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 :=
          Finset.sum_le_sum fun α _ => hQ α.2
      _ = Fintype.card (w536022 κ m) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hC : ∃ C : w131897 → w231710 (κ := κ) Q, w369767 (v908891 C X)
  · obtain ⟨C, hCX⟩ := hC
    have e := w889322.w636330 (v477383.w062687 1 Prod.fst
      (v477383.v663963 (fun p : w231710 (κ := κ) Q × w799124 𝓔 N => w345773 1 p.1 p.2) w889345
        (w889322.v361912 fun α => (J α).tow223076.tow889322))) C X hCX
    unfold w518276
    rw [e]
    have hB : w369767 fun o => w345773 (𝓔 := 𝓔) (N := N) 1 (C o) (X o) :=
      v477383.w723595 w889345 (v908891 C X) hCX
    have hpi := w482768.w062719 hE.w350050 hS J _ hB
    have w792005 : w369767 C := (w250976.1 hCX).1
    have hF := w717963.w005249 w.A.tow058570 w792005 (Z := C) (fun _ _ h => h)
    have w392273 : w225675 (w851296 w.A.tow058570 C) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by
      have h1 : Real.log (Fintype.card (w231710 (κ := κ) Q)) ≤ (sc.T ^ (1 / 1000 : ℝ) / 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (hcard.trans (by linarith : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) / 2))
          (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
        nlinarith
      nlinarith [w603083 (w851296 w.A.tow058570 C)]
    have w604393 : ∀ u : w.A.M.F, w225675 (w831599 X u) ≤ w225675 u := by
      intro u
      have h := w849039.w207485 (W := w.A.tow058570) X u 0
      rw [w565168.w606451 (v477383.w549490 X)] at h
      unfold w225675
      exact h
    refine (w604393 _).trans ((w648824.w662499.w342624 _ _).trans ?_)
    rw [w889675, NNReal.coe_one, one_mul]
    have w785134 : w225675 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y fun o => w345773 (𝓔 := 𝓔) (N := N) 1 (C o) (X o)) ≤
        Θ ^ 4 := hpi
    show w225675 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y fun o => w345773 (𝓔 := 𝓔) (N := N) 1 (C o) (X o)) +
      w225675 (w851296 w.A.tow058570 C) ≤ _
    linarith
  · unfold w518276
    show w225675 (w889322.w642889 _ X) ≤ _
    rw [w889322.w642889, dif_neg hC]
    simpa using w846707

end w920300.Filter.w598763

end
