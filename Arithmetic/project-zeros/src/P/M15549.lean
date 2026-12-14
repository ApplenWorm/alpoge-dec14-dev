module

public import P.M09698
public import P.M29802
public import P.M48861
public import P.M48174
public import P.M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w702336

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w357046 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ (B' : w131897 → w231710 (κ := κ) Q) (X : w131897 → w799124 𝓔 N), w369767 (v908891 B' X) →
      |w530770 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => w345773 1 (B' o) (X o)))
        (w851296 w.A.tow058570 B')| ≤ w648824.v670591 sc 5 := by
  obtain ⟨C₀, c₀, hF⟩ := w920300.Filter.w661659.w950929 hH 1
  refine ⟨C₀, max c₀ 4, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w594416 Q _ hQ w869645 J B' X hBX
  have w974735 := hF C₀ (max c₀ 4) le_rfl (le_max_left _ _) w sc g hE ε Θ r κ m N ϖ i₀ kl w202795 hS 𝓔 hinj w223642
    w279686 w594416 Q hQ w869645 J B' X hBX
  clear hF
  obtain ⟨w017283, -, w904120⟩ := hE.w350050
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w017283
  have w297106 : (400 : ℝ) ≤ sc.T := le_trans ((by norm_num : (400 : ℝ) ≤ 10 ^ 3).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) w017283
  clear w017283
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one w857782
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.w076532
  have w472762 : Θ ^ 4 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ w650868 (le_max_right c₀ 4)) hS.w241964
  have hcard : (Fintype.card (w536022 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
    have hm : ((m : ℝ) + 1) ≤ 2 * Θ := by
      have : (m : ℝ) ≤ r := by exact_mod_cast hS.w340158
      linarith [hS.r_le]
    have w336326 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith [hS.w823281]
  have w565682 : sc.T⁻¹ ≤ w648824.v670591 sc 5 := by
    unfold w648824.v670591
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w305320 : w530770 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => w345773 1 (B' o) (X o)))
      (w851296 w.A.tow058570 B') ≤ w648824.v670591 sc 5 := by
    refine w974735.trans (le_trans (le_of_eq ?_) w565682)
    simp
  have hAdd : w369767 (fun o => w345773 1 (B' o) (X o)) := hBX.comp w889345
  have w111153 : ∀ α : w536022 κ m, w369767 (fun o => w345773 1 (B' o) (X o) α) := by
    intro α
    have hs : Function.Surjective (Pi.evalAddMonoidHom (fun α : w536022 κ m => ZMod (Q α.2)) α) :=
      Function.surjective_eval α
    exact hAdd.comp (w904530 _ hs)
  have hB : w369767 B' := hBX.comp (w883580.w140910.w484689 (Equiv.refl _))
  have w252779 : H B' ≤ sc.T := by
    rw [hB.H, Fintype.card_pi]
    simp only [ZMod.card, Nat.cast_prod]
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
    have h1 : ∀ α : w536022 κ m, Real.log (Q α.2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) / 2 := fun α =>
      (w869645 α.2).trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)) (by norm_num))
    calc ∑ α, Real.log (Q α.2 : ℝ) ≤ ∑ _α : w536022 κ m, sc.T ^ (1 / 2 : ℝ) / 2 := Finset.sum_le_sum fun α _ => h1 α
      _ = (Fintype.card (w536022 κ m) : ℝ) * (sc.T ^ (1 / 2 : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 * Θ ^ 2) * (sc.T ^ (1 / 2 : ℝ) / 2) := by
        gcongr
      _ ≤ sc.T := by
        have hs : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
          rw [← Real.rpow_add w404670]; norm_num
        have w876940 : Θ ^ 2 ≤ sc.T ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          apply Real.le_sqrt_of_sq_le
          nlinarith
        have hp : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg w404670.le _
        nlinarith
  have w800715 := w.w230320 J (fun α o => w345773 1 (B' o) (X o) α) w111153 B' hB.1 w252779
  have w740289 : 100 * (Fintype.card (w536022 κ m) : ℝ) * sc.e * sc.T ≤ w648824.v670591 sc 5 := by
    refine le_trans ?_ w565682
    have he0 : 0 ≤ sc.e := sc.w126749.le
    have w706548 : sc.e * sc.T ^ 20 ≤ 1 := by
      have w739633 : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
        rw [Real.rpow_neg w404670.le]; norm_cast
      have hp : 0 < sc.T ^ 20 := by positivity
      have := mul_le_mul_of_nonneg_right (w904120.trans_eq w739633) hp.le
      rwa [inv_mul_cancel₀ hp.ne'] at this
    have w787238 : 200 * sc.T ^ 3 ≤ sc.T ^ 20 := by
      have h1 : sc.T ^ 3 * 200 ≤ sc.T ^ 3 * sc.T := by
        have : (0 : ℝ) ≤ sc.T ^ 3 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
      have h2 : sc.T ^ 4 ≤ sc.T ^ 20 := pow_le_pow_right₀ w857782 (by norm_num)
      nlinarith [h1, h2]
    have w155282 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 (by norm_num)) w472762
    have hc : (Fintype.card (w536022 κ m) : ℝ) ≤ 2 * sc.T := hcard.trans (by linarith)
    have key : 100 * (Fintype.card (w536022 κ m) : ℝ) * sc.e * sc.T * sc.T ≤ 1 := by
      have hc0 : (0 : ℝ) ≤ Fintype.card (w536022 κ m) := Nat.cast_nonneg _
      calc 100 * (Fintype.card (w536022 κ m) : ℝ) * sc.e * sc.T * sc.T
          ≤ 100 * (2 * sc.T) * sc.e * sc.T * sc.T := by gcongr
        _ = sc.e * (200 * sc.T ^ 3) := by ring
        _ ≤ sc.e * sc.T ^ 20 := mul_le_mul_of_nonneg_left w787238 he0
        _ ≤ 1 := w706548
    calc 100 * (Fintype.card (w536022 κ m) : ℝ) * sc.e * sc.T
        = (100 * (Fintype.card (w536022 κ m) : ℝ) * sc.e * sc.T * sc.T) * sc.T⁻¹ := by
          field_simp
      _ ≤ 1 * sc.T⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 w404670.le)
      _ = sc.T⁻¹ := one_mul _
  rw [abs_le]
  refine ⟨?_, w305320⟩
  have : -(w648824.v670591 sc 5) ≤ -(100 * (Fintype.card (w536022 κ m) : ℝ) * sc.e * sc.T) := neg_le_neg w740289
  exact this.trans w800715

end w920300.Filter.w702336
