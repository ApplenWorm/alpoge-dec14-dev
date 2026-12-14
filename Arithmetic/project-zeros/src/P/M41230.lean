module
public import P.M24752
public import P.M48366
public import P.M24467

@[expose] public section

noncomputable section

namespace w920300.v359527.w664613.w647883

open w883580

theorem w401922 {A C₀ w110973 C c m κ : ℕ} (hC : C = 2 * (A + C₀ + w110973 + 10)) (hc : 3 ^ 8 * (A + C₀ + 10) ≤ c)
    {sc : w816080} {Θ ε : ℝ} (hΘ : 100 ≤ Θ) (w671688 : Θ ^ c ≤ sc.T) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ)
    (hκ : 1 ≤ κ) :
    ((C₀ : ℝ) * ((w110973 : ℝ) * (m : ℝ) ^ 3 * √ε + w648824.v670591 sc 5 + w648824.v670591 sc 5 + w648824.v670591 sc 7) *
        √(Fintype.card (w920300.v193216.w049437 Unit κ m) : ℝ) + 2 * w648824.v670591 sc 6) / √(κ : ℝ) ≤ Θ ^ (-(A : ℝ)) := by
  subst hC
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w966046 : (0 : ℝ) < Θ ^ A := pow_pos w423507 _
  have w722820 : (1 : ℝ) ≤ Θ ^ C₀ := one_le_pow₀ w650868
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (pow_pos w423507 _) w671688
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ w650868) w671688
  have w083233 : ∀ x : ℕ, (x : ℝ) ≤ Θ ^ x := by
    intro x
    induction x with
    | zero => simp
    | succ k ih =>
      have h1 : (1 : ℝ) ≤ Θ ^ k := one_le_pow₀ w650868
      have h2 : 100 * Θ ^ k ≤ Θ ^ k * Θ := by nlinarith
      push_cast
      rw [pow_succ]
      nlinarith
  have hA : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg w423507.le, Real.rpow_natCast]
  have hs : √ε = (Θ ^ A * Θ ^ C₀ * Θ ^ w110973 * Θ ^ 10)⁻¹ := by
    rw [hε, Real.sqrt_eq_rpow, ← Real.rpow_mul w423507.le]
    rw [show (-(((2 * (A + C₀ + w110973 + 10) : ℕ) : ℝ)) * (1 / 2 : ℝ)) = -(((A + C₀ + w110973 + 10 : ℕ)) : ℝ) by
      push_cast; ring]
    rw [Real.rpow_neg w423507.le, Real.rpow_natCast]
    congr 1
    ring
  have hs0 : 0 ≤ √ε := Real.sqrt_nonneg _
  have w032394 : ∀ j ≤ 7, w648824.v670591 sc j ≤ (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ := by
    intro j hj
    unfold w648824.v670591
    have hc' : (3 : ℝ) ^ 8 * ((A : ℝ) + C₀ + 10) ≤ c := by exact_mod_cast hc
    have w671926 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have w819175 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
    have w128852 : (0 : ℝ) ≤ (1 / 3) ^ 7 := by positivity
    calc sc.T ^ (-((1 / 3 : ℝ) ^ j)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 7)) := by
          apply Real.rpow_le_rpow_of_exponent_le w857782
          have : (1 / 3 : ℝ) ^ 7 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          linarith
      _ ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 7)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos w423507 _) w671688 (by linarith)
      _ = Θ ^ ((c : ℝ) * (-((1 / 3 : ℝ) ^ 7))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul w423507.le]
      _ ≤ Θ ^ (-(((A + C₀ + 10 : ℕ)) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le w650868
          push_cast
          norm_num at hc' ⊢
          linarith
      _ = (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ := by
          rw [Real.rpow_neg w423507.le, Real.rpow_natCast]
          congr 1
          ring
  have w076856 : ∀ j, 0 ≤ w648824.v670591 sc j := fun j => Real.rpow_nonneg w404670.le _
  have hcard : (Fintype.card (w920300.v193216.w049437 Unit κ m) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by
    simp [w920300.v193216.w049437, Fintype.card_prod]
  have hK1 : (1 : ℝ) ≤ √(κ : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hκ
  have hK0 : (0 : ℝ) < √(κ : ℝ) := by linarith
  have w221876 : (0 : ℝ) ≤ √((m : ℝ) + 1) := Real.sqrt_nonneg _
  have hR : √((m : ℝ) + 1) ≤ Θ := by
    rw [Real.sqrt_le_left w423507.le]
    nlinarith
  rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), hA]
  set K := √(κ : ℝ) with w423438
  set R := √((m : ℝ) + 1) with w726349
  set w574061 := w648824.v670591 sc 5
  set w727708 := w648824.v670591 sc 6
  set w586233 := w648824.v670591 sc 7
  set E := (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ with w730890
  have w337467 : w574061 ≤ E := w032394 5 (by norm_num)
  have w439291 : w727708 ≤ E := w032394 6 (by norm_num)
  have w726358 : w586233 ≤ E := w032394 7 (by norm_num)
  have he : w574061 + w574061 + w586233 ≤ 3 * E := by linarith
  have w277240 : 0 ≤ w727708 := w076856 6
  have w796217 : 0 ≤ E := by positivity
  have w653481 : (C₀ : ℝ) * w110973 * (m : ℝ) ^ 3 * √ε * R ≤ Θ ^ C₀ * Θ ^ w110973 * Θ ^ 3 * √ε * Θ := by
    have h3 : (m : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 3
    have := w083233 C₀
    have := w083233 w110973
    gcongr
  have w729859 : Θ ^ C₀ * Θ ^ w110973 * Θ ^ 3 * √ε * Θ = (Θ ^ A * Θ ^ 6)⁻¹ := by
    rw [hs]
    field_simp
  have w815385 : (C₀ : ℝ) * (w574061 + w574061 + w586233) * R ≤ Θ ^ C₀ * (3 * E) * Θ := by
    have hC := w083233 C₀
    have h5 : 0 ≤ w574061 := w076856 5
    have h7 : 0 ≤ w586233 := w076856 7
    have hb : 0 ≤ Θ ^ C₀ * (3 * E) := mul_nonneg (by positivity) (by linarith)
    exact mul_le_mul (mul_le_mul hC he (by linarith) (by positivity)) hR w221876 hb
  have hsum : (C₀ : ℝ) * (w110973 * (m : ℝ) ^ 3 * √ε + w574061 + w574061 + w586233) * R + 2 * w727708 ≤ (Θ ^ A)⁻¹ := by
    have hsplit : (C₀ : ℝ) * (w110973 * (m : ℝ) ^ 3 * √ε + w574061 + w574061 + w586233) * R =
        (C₀ : ℝ) * w110973 * (m : ℝ) ^ 3 * √ε * R + (C₀ : ℝ) * (w574061 + w574061 + w586233) * R := by ring
    have w754179 : Θ ^ 4 + 3 * Θ + 2 ≤ Θ ^ 10 := by
      have h4 : Θ ≤ Θ ^ 4 := by
        calc Θ = Θ ^ 1 := (pow_one Θ).symm
          _ ≤ Θ ^ 4 := pow_le_pow_right₀ w650868 (by norm_num)
      have w911673 : 100 ≤ Θ ^ 6 := by
        calc (100 : ℝ) ≤ Θ := hΘ
          _ = Θ ^ 1 := (pow_one Θ).symm
          _ ≤ Θ ^ 6 := pow_le_pow_right₀ w650868 (by norm_num)
      have w006114 : 100 * Θ ^ 4 ≤ Θ ^ 6 * Θ ^ 4 :=
        mul_le_mul_of_nonneg_right w911673 (by positivity)
      have : Θ ^ 10 = Θ ^ 6 * Θ ^ 4 := by ring
      nlinarith
    have hfin : (Θ ^ A * Θ ^ 6)⁻¹ + Θ ^ C₀ * (3 * E) * Θ + 2 * E ≤ (Θ ^ A)⁻¹ := by
      have w597482 : (0 : ℝ) < Θ ^ C₀ := by positivity
      calc (Θ ^ A * Θ ^ 6)⁻¹ + Θ ^ C₀ * (3 * E) * Θ + 2 * E
          = (Θ ^ 4 * Θ ^ C₀ + 3 * Θ * Θ ^ C₀ + 2) / (Θ ^ A * Θ ^ C₀ * Θ ^ 10) := by
            rw [w730890]
            field_simp
        _ ≤ (Θ ^ C₀ * Θ ^ 10) / (Θ ^ A * Θ ^ C₀ * Θ ^ 10) := by
            gcongr
            nlinarith [mul_le_mul_of_nonneg_left w754179 w597482.le]
        _ = (Θ ^ A)⁻¹ := by
            field_simp
    rw [hsplit]
    linarith
  rw [div_le_iff₀ hK0]
  have w036682 : (C₀ : ℝ) * (w110973 * (m : ℝ) ^ 3 * √ε + w574061 + w574061 + w586233) * (K * R) + 2 * w727708 ≤
      ((C₀ : ℝ) * (w110973 * (m : ℝ) ^ 3 * √ε + w574061 + w574061 + w586233) * R + 2 * w727708) * K := by
    nlinarith [mul_nonneg w277240 (sub_nonneg.2 hK1)]
  calc _ ≤ _ := w036682
    _ ≤ (Θ ^ A)⁻¹ * K := mul_le_mul_of_nonneg_right hsum hK0.le

end w920300.v359527.w664613.w647883

end
