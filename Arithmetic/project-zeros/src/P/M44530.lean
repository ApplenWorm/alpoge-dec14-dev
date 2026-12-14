module

public import P.M09698
public import P.M86104

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

private theorem w577655 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Real.log Θ ≤ Θ / 5 := by
  have h := Real.log_le_rpow_div (x := Θ) (ε := 1 / 2) (by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ Θ by linarith)
  have w754179 : (10 : ℝ) ≤ Real.sqrt Θ := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hΘ
  nlinarith

private theorem w105052 {Θ : ℝ} {C κ m N : ℕ} (hN : 1 ≤ N) (hC : 1 ≤ C) (hκ : 1 ≤ κ) (hm : 1 ≤ m)
    (hΘ : 100 ≤ Θ) (w641282 : (C : ℝ) ≤ Θ) (w263410 : (κ : ℝ) ≤ Θ) (w394628 : (m : ℝ) ≤ Θ)
    (w105442 : Real.log N ≤ Θ) :
    Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ≤ Θ ^ 2 := by
  have w595136 : (0 : ℝ) < N := by exact_mod_cast hN
  have w821773 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have w169478 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w428159 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le w169478 hm1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have w980973 : Real.log C ≤ Real.log Θ := Real.log_le_log (by linarith) w641282
  have w987653 : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
    have h2 : Real.log ((κ : ℝ) * m) ≤ Real.log (Θ ^ 2) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have h1 : (m : ℝ) * Real.log C ≤ Θ * Real.log Θ :=
    mul_le_mul w394628 w980973 (Real.log_nonneg w821773) (by linarith)
  have h2 : (C : ℝ) * Real.log ((κ : ℝ) * m) ≤ Θ * (2 * Real.log Θ) :=
    mul_le_mul w641282 w987653 (Real.log_nonneg w428159) (by linarith)
  have h5 := w577655 hΘ
  have w911673 : Θ * Real.log Θ ≤ Θ * (Θ / 5) := mul_le_mul_of_nonneg_left h5 (by linarith)
  nlinarith

private theorem w496418 {κ m : ℕ} {E : Finset (Fin κ → Fin (m + 1) → ℤ)} {w494532 : ℝ}
    (w700477 : ∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ w494532) :
    ∀ z ∈ w141851 E, ∀ α, |((z α : ℤ) : ℝ)| ≤ w494532 := by
  intro z hz α
  simp only [w141851, Finset.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact w700477 a ha α.1 α.2

private theorem w931359 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) :
    Function.Injective (w877402 𝓔 N) := by
  intro x y hxy
  have h : ∀ α, (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ) = (N : ℤ) * y.1.1 α + ((y.2 α).val : ℤ) :=
    fun α => congrFun hxy α
  have hξ : ∀ α, x.2 α = y.2 α := by
    intro α
    have h' := congrArg (fun z : ℤ => (z : ZMod N)) (h α)
    simpa using h'
  have he : ∀ α, x.1.1 α = y.1.1 α := by
    intro α
    have h' := h α
    rw [hξ α] at h'
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_left_cancel₀ hN (by linarith)
  exact Prod.ext (Subtype.ext (funext he)) (funext hξ)

theorem w442816 : ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ (Θ : ℝ) (κ m N : ℕ) [NeZero N], 1 ≤ κ → 1 ≤ m →
    100 ≤ Θ → (C : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → (m : ℝ) ≤ Θ → Real.log N ≤ Θ →
    ∃ E : Finset (Fin κ → Fin (m + 1) → ℤ), (w141851 E).Nonempty ∧
      Function.Injective (w877402 (w141851 E) N) ∧
      (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) ∧
      (∀ x α, |(w877402 (w141851 E) N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      1 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ∧
      Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ≤ Θ ^ 2 ∧
      (∑ v, v599770 v * ∑ i : Fin m,
          w357961.w932335.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              v996149 v (w934137 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * w357961.w932335.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (w625294 m : ℝ) * w868153 + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) := by
  obtain ⟨w954241, w304170, hreg⟩ := w349048
  refine ⟨⌈8 * w954241⌉₊, ?_⟩
  intro C hC Θ κ m N _ hκ hm hΘ w641282 w263410 w394628 w105442
  obtain ⟨E, w494532, w713276, hRb, w700477, hH⟩ := hreg m κ hκ
  have w067852 : 8 * w954241 ≤ (C : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hC)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have w821773 : 1 ≤ C := by exact_mod_cast (show (1 : ℝ) ≤ C by linarith)
  have w169478 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w428159 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le w169478 hm1
  have w463900 := w105052 (N := N) (by exact_mod_cast hN1) w821773 hκ hm hΘ w641282 w263410 w394628 w105442
  have w175968 : 0 ≤ w494532 := by
    obtain ⟨y, hy⟩ := w713276
    exact (abs_nonneg _).trans (w700477 y hy ⟨0, hκ⟩ 0)
  have hsq : (((m + 1) * κ : ℕ) : ℝ) ^ 2 ≤ 4 * ((κ : ℝ) * m) ^ 2 := by
    push_cast
    have h1 : ((m : ℝ) + 1) * κ ≤ 2 * ((κ : ℝ) * m) := by nlinarith
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * κ := by positivity
    calc (((m : ℝ) + 1) * κ) ^ 2 ≤ (2 * ((κ : ℝ) * m)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 4 * ((κ : ℝ) * m) ^ 2 := by ring
  have w906346 : 8 * w954241 ^ m ≤ (C : ℝ) ^ m := by
    have w376869 : (8 : ℝ) ≤ 8 ^ m := by
      calc (8 : ℝ) = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hm
    calc 8 * w954241 ^ m ≤ 8 ^ m * w954241 ^ m :=
          mul_le_mul_of_nonneg_right w376869 (by positivity)
      _ = (8 * w954241) ^ m := (mul_pow _ _ _).symm
      _ ≤ (C : ℝ) ^ m := pow_le_pow_left₀ (by positivity) w067852 m
  have w221389 : 2 ≤ C := by exact_mod_cast (show (2 : ℝ) ≤ C by linarith)
  have w349738 : ((κ : ℝ) * m) ^ 2 ≤ ((κ : ℝ) * m) ^ C := pow_le_pow_right₀ w428159 w221389
  have hX1 : 1 ≤ ((κ : ℝ) * m) ^ 2 * w954241 ^ m := one_le_mul_of_one_le_of_one_le (one_le_pow₀ w428159) (one_le_pow₀ w304170)
  have w513006 : w494532 ≤ 4 * ((κ : ℝ) * m) ^ 2 * w954241 ^ m :=
    hRb.trans (mul_le_mul_of_nonneg_right hsq (by positivity))
  have w676989 : w494532 + 1 ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C :=
    calc w494532 + 1 ≤ ((κ : ℝ) * m) ^ 2 * (8 * w954241 ^ m) := by nlinarith
      _ ≤ ((κ : ℝ) * m) ^ C * (C : ℝ) ^ m := mul_le_mul w349738     w906346 (by positivity) (by positivity)
      _ = (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := mul_comm _ _
  have w082688 : 1 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by linarith
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) := mul_le_mul hN1 h1 (by norm_num) (by linarith)
      _ = (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by ring
  have w086077 : w494532 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    have h1 : (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) :=
      le_mul_of_one_le_left (by positivity) hN1
    rw [← mul_assoc] at h1
    linarith
  refine ⟨E, w713276.map, w931359 _, ?_, ?_, w082688, w463900, hH N⟩
  · intro y hy k l
    calc |((y k l : ℤ) : ℝ)| ≤ w494532 := w700477 y hy k l
      _ ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := w086077
      _ = Real.exp (Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)) :=
          (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Θ ^ 2) := Real.exp_le_exp.mpr w463900
  · intro x α
    have hz := w496418 w700477 x.1.1 x.1.2 α
    have w961853 : (0 : ℝ) ≤ ((x.2 α).val : ℝ) := by positivity
    have w974297 : ((x.2 α).val : ℝ) < N := by exact_mod_cast ZMod.val_lt (x.2 α)
    have hT : (w877402 (w141851 E) N x α : ℝ) = (N : ℝ) * (x.1.1 α : ℝ) + ((x.2 α).val : ℝ) := by
      simp [w877402]
    rw [hT]
    have w595136 : (0 : ℝ) ≤ N := by linarith
    calc |(N : ℝ) * (x.1.1 α : ℝ) + ((x.2 α).val : ℝ)|
        ≤ |(N : ℝ) * (x.1.1 α : ℝ)| + |((x.2 α).val : ℝ)| := abs_add_le _ _
      _ = (N : ℝ) * |(x.1.1 α : ℝ)| + ((x.2 α).val : ℝ) := by
          rw [abs_mul, abs_of_nonneg w595136, abs_of_nonneg w961853]
      _ ≤ (N : ℝ) * w494532 + N := by nlinarith
      _ = (N : ℝ) * (w494532 + 1) := by ring
      _ ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) := mul_le_mul_of_nonneg_left w676989 w595136
      _ = (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by ring

end w920300.Filter
