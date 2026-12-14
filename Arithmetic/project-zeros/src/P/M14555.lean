module

public import P.M91130
public import P.M09247
public import P.M34069
public import P.M43701
public import P.M23067
public import P.M00916
public import P.M11926
public import P.M05341
public import P.M10658
public import P.M34013
public import P.M23901
public import P.M85940
public import P.M54800

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.v476997

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter

theorem w492767 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 2) ≤ Θ ^ 3 := by
  have h1 : Θ + 2 ≤ Θ ^ 2 := by nlinarith
  calc Θ * (Θ + 2) ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Θ ^ 3 := by ring

theorem w780244 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N],
    w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : w889322 w (w502244.Box fun _ : w536022 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      v542217 y R' D o → v974137 y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      w974681 sc (fun α : w536022 κ m => (w891380 η m α.2).w321324 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : w536022 κ m, w551197 w sc W ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η), (∀ α, w464626 (ζ α)) →
        Le w961946 y (w889322.v361912 fun α => (ζ α).tow889322) e₁) →
      w117493 (v243971 1 (fun _ : w536022 κ m => q) y) ≤
        Real.sqrt (Fintype.card (w536022 κ m) * (m * (Real.log ε⁻¹ + 2))) + e₁ + e + v670591 sc 9 := by
  obtain ⟨w269188, hC⟩ := w699070.w980157 hH
  refine ⟨w269188, fun ce hce => ?_⟩
  obtain ⟨c₀, hC⟩ := hC ce hce
  refine ⟨0, max c₀ 3000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hS W q q₁ _ _ _ w556780 hqW w181936 hq₁ y R' D o U δ e₁ Λ e w513716 hD0 hD1 w116903
    w981542 hδ he₁ he w437587 w453616 w721042 w315701 w775088 w245098 w726839 hcell
  have hc0 : c₀ ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w216720 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
  have w786132 : (q : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) hqW
  have w419573 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) w556780
  have w073561 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) w181936
  have w097741 : (16 / ε) ^ m * sc.T ^ c ≤ W := hq₁.trans (w073561.trans w786132)
  have w133437 : W ≤ N := by exact_mod_cast w419573
  obtain ⟨ζ, hζ⟩ := hC C c hc0 B x w sc h η ε Θ m κ kl w202795 N R hS W w097741 w133437
  have w285456 : (100 : ℝ) ≤ Θ := hS.w076532
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) w285456
  have w462571 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 hc3) hS.w817031
  have w058641 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 w404670.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact w462571
  have hε0 : 0 < ε := hS.ε_pos
  have w376066 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by
    rw [one_le_inv₀ hε0]; exact le_trans hS.w421817 (by norm_num))
  have w708888 : Real.log ε⁻¹ ≤ Θ :=
    le_trans (le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hε0)) (by linarith)) hS.w973488
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have w394628 : (m : ℝ) ≤ Θ := hS.w937904
  have w263410 : (κ : ℝ) ≤ Θ := hS.w592938
  have w498617 : 0 < κ := by
    rw [hS.w219194]; exact Nat.ceil_pos.mpr (by positivity)
  have hcard : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by
    simp only [w536022, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have w646646 : (0 : ℝ) < Fintype.card (w536022 κ m) := by
    rw [hcard]; have : (0 : ℝ) < κ := by exact_mod_cast w498617
    positivity
  have hσ : (Fintype.card (w536022 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hcard]
    refine le_trans ?_ w058641
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 2) :=
      mul_le_mul w263410 (by linarith) (by positivity) (by linarith)
    exact h1.trans (w492767 w285456)
  set w219439 : ℝ := Real.sqrt (m * (Real.log ε⁻¹ + 2)) with w790263
  have w153981 : 0 ≤ (m : ℝ) * (Real.log ε⁻¹ + 2) := by positivity
  have w225140 : w219439 ^ 2 = m * (Real.log ε⁻¹ + 2) := Real.sq_sqrt w153981
  have w775035 : 1 ≤ w219439 := by
    rw [w790263, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num : (1 : ℝ) ≤ 1 * 2)
      (mul_le_mul hm1 (by linarith) (by norm_num) (by linarith)))
  have w682156 : w219439 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ w058641
    have h1 : w219439 ≤ w219439 ^ 2 := le_self_pow₀ w775035 (by norm_num)
    have h2 : (m : ℝ) * (Real.log ε⁻¹ + 2) ≤ Θ * (Θ + 2) :=
      mul_le_mul w394628 (by linarith) (by positivity) (by linarith)
    rw [w225140] at h1
    exact h1.trans (h2.trans (w492767 w285456))
  have w156420 := fun α : w536022 κ m => (w492903.w658109 hS.hh hS.hη hS.w018422 hε0 hS.w421817 hS.m_pos hS.w510850 hS.w875444
    α.2).2.2.2 sc.n hS.w206267
  have w591310 : ∀ α : w536022 κ m, w081091 sc.n ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η)
      ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η) ≤ w219439 ^ 2 := fun α => w225140 ▸ w156420 α
  have hsq : Real.sqrt (Fintype.card (w536022 κ m)) ≠ 0 := (Real.sqrt_pos.mpr w646646).ne'
  have hle : Le w961946 y (w889322.v361912 fun α => (ζ α).tow889322)
      (e₁ / Real.sqrt (Fintype.card (w536022 κ m)) * Real.sqrt (Fintype.card (w536022 κ m))) := by
    rw [div_mul_cancel₀ _ hsq]
    exact hcell ζ hζ
  have w865778 : ∀ X : w131897 → ∀ α : w536022 κ m, ZMod ((fun _ : w536022 κ m => N) α), w369767 X →
      w225675 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    rw [← w865476 y X hX]
    exact (w855313.w626253 w513716 w116903 w775088).trans w981542
  have w032394 := w887342.w809792 hS.w350050 w646646.le hσ w437587 w453616
  have hsum : ∑ α : w536022 κ m, w081091 sc.n ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η)
      ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η) ≤ Fintype.card (w536022 κ m) * (m * (Real.log ε⁻¹ + 2)) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun α : w536022 κ m => w081091 sc.n
      ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η) ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η)) (m * (Real.log ε⁻¹ + 2))
      (fun α _ => w156420 α)
    simpa [Finset.card_univ, nsmul_eq_mul] using this
  have w977415 := Real.sqrt_le_sqrt hsum
  have w671132 : 0 ≤ v670591 sc 9 := Real.rpow_nonneg w404670.le _
  unfold w117493
  split_ifs with hX
  · have hb := w184827.w825582 (w := w) (sc := sc) hS.w350050 hσ w775035 w682156 (q := fun _ : w536022 κ m => N)
      (D := fun _ : w536022 κ m => W) (q' := fun _ : w536022 κ m => q)
      (p' := fun α : w536022 κ m => (w929785 m η (-(kl : ℤ)) α.2).w321324 h η) w591310
      (fun _ => le_trans (mul_le_mul_of_nonneg_left w216720 (Nat.cast_nonneg _)) hqW)
      (fun _ => le_trans (mul_le_mul_of_nonneg_left w216720 (Nat.cast_nonneg _)) w556780) y w865778 hζ hle w245098
      hX.choose_spec
    refine hb.trans ?_
    have w354342 : (e₁ / Real.sqrt (Fintype.card (w536022 κ m)) + w729643 sc / 2) * Real.sqrt (Fintype.card (w536022 κ m)) =
        e₁ + w729643 sc / 2 * Real.sqrt (Fintype.card (w536022 κ m)) := by
      rw [add_mul, div_mul_cancel₀ _ hsq]
    rw [w354342]
    linarith
  · have := Real.sqrt_nonneg (Fintype.card (w536022 κ m) * (m * (Real.log ε⁻¹ + 2)))
    linarith

end w920300.Base.v476997
