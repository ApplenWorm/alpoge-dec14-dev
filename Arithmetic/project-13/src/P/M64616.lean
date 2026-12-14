import P.M82468
import P.M46731

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v902892.w727035.w996690
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099 w439130.E.v902892

theorem w211622 {J : ℝ} (w513829 : 0 ≤ J) (m : ℕ) : J ^ ((m : ℝ) / 20) =
    (J ^ (1 / 20 : ℝ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul w513829]; congr 1; ring

theorem w479142 {A : v746865} {d : v622112 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : w143928 d n)
    {Z : σ → v936915} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p m m' : ℝ}
    (h : w710721 S Z a y e p m) (he : e ≤ e') (hm : m ≤ m') : w710721 S Z a y e' p m' := by
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP w982678 E hE => (hq P hP w982678 E hE).trans he⟩

theorem v537254 {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → v936915} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w194980 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ} (S : w143928 d n)
    (b C : ℕ)
    (J t X : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ)
    (hN : v037641 S b J t) (hB : w524132 n b C S.c₀ J t) (w966046 : 0 ≤ X) (w178899 : X ≤ t)
    (ha : ∑ x, (a x : ℝ) ≤ X ^ 3) (w532320 : 0 < k) (w012985 : (k : ℝ) ≤ X ^ 9) (hH : (H : ℝ) ≤ X ^ 10)
    (hρ : (ρ : ℝ) ≤ X ^ (b + 16)) (hD : d.D y ≤ J ^ (5 / 4 : ℝ)) (w082701 : ht s ≤ J ^ (3 / 2 : ℝ))
    (w749115 : v296260 n S.κ (fun j => a (α, j)) - v296260 n S.κ (fun j => a (γ, j)) ≤ n * S.κ)
    (hfin : d.D (F.v892529 s) ≤ F.v764731 S + (k * ρ : ℝ) ^ 2 * ht s)
    (hrep : ∀ T : ℝ, ht s + Real.log (H + 1) ≤ T → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin →
      w710721 S (w519805 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.v892529 s)
        ((k * e + √(4 * (k * ρ) * S.η)) / k +
            √(2 * (v296260 n S.κ (fun j => a (α, j)) - v296260 n S.κ (fun j => a (γ, j))
          + S.w553183 k (∑ x, (a x : ℝ))) / k)) (p - π')
              (m + 4 * (k * ρ) * F.v764731 S / S.η + 2 * (k + 1) * T)) :
    F.v764731 S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.v892529 s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      w710721 S (w519805 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.v892529 s) (e + 1 + S.lam * √(n / k)) (p - π')
          (m + J ^ 5) := by
  have w906024 : (20 : ℝ) ≤ J := hB.w144903
  have w632629 : (0 : ℝ) ≤ J := by linarith
  have w579674 : (20 : ℝ) ≤ t := by
    have h1 := hB.w115822.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have w038255 : (1 : ℝ) ≤ t := by linarith
  have w846707 : (0 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ) with w428303
  have hu0 : 0 ≤ u := Real.rpow_nonneg w632629 _
  have w462571 : ∀ j : ℕ, J ^ ((j : ℝ) / 20) = u ^ j := fun j => w211622 w632629 j
  have w149917 : J = u ^ 20 := by rw [← w462571 20]; norm_num
  have w666177 : J ^ (5 / 4 : ℝ) = u ^ 25 := by rw [← w462571 25]; norm_num
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← w462571 30]; norm_num
  have w891574 : J ^ (1 / 10 : ℝ) = u ^ 2 := by rw [← w462571 2]; norm_num
  have hJ2 : J ^ 2 = u ^ 40 := by rw [w149917]; ring
  have w697661 : J ^ 5 = u ^ 100 := by rw [w149917]; ring
  have w365400 : J ^ 10 = u ^ 200 := by rw [w149917]; ring
  have w619423 : t ^ (10 * (b + 30)) ≤ u ^ 20 := by rw [← w149917]; exact hB.w006057
  have w802162 : t ^ (b + 30) ≤ u ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ u ^ 20 := w619423
        _ = (u ^ 2) ^ 10 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have htu : t ^ 25 ≤ u := by
    have hb20 : 20 ≤ b := hB.w233750
    have h1 : (t ^ 25) ^ 20 ≤ u ^ 20 := by
      calc (t ^ 25) ^ 20 = t ^ 500 := by ring
        _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ w038255 (by omega)
        _ ≤ u ^ 20 := w619423
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have w654578 : ∀ j : ℕ, j ≤ 25 → t ^ j ≤ u := fun j hj => (pow_le_pow_right₀ w038255 hj).trans htu
  have w814052 : (20 : ℝ) ≤ u := by
    have := w654578 1 (by norm_num); rw [pow_one] at this; linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have w391890 : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have w982313 : ∀ j : ℕ, X ^ j ≤ t ^ j := fun j => pow_le_pow_left₀ w966046 w178899 j
  have w037248 : (0 : ℝ) ≤ k := k.cast_nonneg
  have w401770 : (0 : ℝ) ≤ ρ := ρ.cast_nonneg
  have w152520 : (0 : ℝ) ≤ H := H.cast_nonneg
  have hku : (k : ℝ) ≤ u := w012985.trans ((w982313 9).trans (w654578 9 (by norm_num)))
  have w774246 : (H : ℝ) ≤ u := hH.trans ((w982313 10).trans (w654578 10 (by norm_num)))
  have hau : ∑ x, (a x : ℝ) ≤ u := ha.trans ((w982313 3).trans (w654578 3 (by norm_num)))
  have w615223 : (k : ℝ) * ρ ≤ u ^ 2 := by
    calc (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) :=
          mul_le_mul (w012985.trans (w982313 9)) (hρ.trans (w982313 (b + 16))) w401770 (by positivity)
      _ = t ^ (b + 25) := by ring
      _ ≤ t ^ (b + 30) := pow_le_pow_right₀ w038255 (by omega)
      _ ≤ u ^ 2 := w802162
  have hP0 : (0 : ℝ) ≤ (k : ℝ) * ρ := by positivity
  have w337848 : 0 ≤ Real.log (2 * H * (k * ρ)) := by
    have := Real.log_natCast_nonneg (2 * H * (k * ρ)); push_cast at this; exact this
  have hlg : Real.log (2 * H * (k * ρ)) ≤ 2 * u * u ^ 2 := by
    calc Real.log (2 * H * (k * ρ)) ≤ 2 * H * (k * ρ) := Real.log_le_self (by positivity)
      _ ≤ 2 * u * u ^ 2 := by gcongr
  have hc₀ : S.c₀ * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ)) ≤ 2 * u ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_right hN.c₀ (mul_nonneg (sq_nonneg ((k : ℝ) * ρ)) w337848)
    have h2 : t ^ 2 * (((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ))) ≤
        u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) := by
      gcongr
      exact w654578 2 (by norm_num)
    have h3 : u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) = 2 * u ^ 8 := by ring
    linarith
  have w352744 : (k : ℝ) * d.D y ≤ u ^ 26 := by
    calc (k : ℝ) * d.D y ≤ k * u ^ 25 := mul_le_mul_of_nonneg_left (hD.trans w666177.le) w037248
      _ ≤ u * u ^ 25 := mul_le_mul_of_nonneg_right hku (by positivity)
      _ = u ^ 26 := by ring
  have w475648 : F.v764731 S ≤ u ^ 30 := by
    unfold w194980.v764731
    have a1 := w391890 26 29 (by norm_num)
    have a2 := w391890 8 29 (by norm_num)
    have a3 : 3 * u ^ 29 ≤ u ^ 30 := by
      have : u ^ 30 = u * u ^ 29 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have w446516 : F.v764731 S ≤ J ^ (3 / 2 : ℝ) := h32 ▸ w475648
  have hts' : ht s ≤ u ^ 30 := h32 ▸ w082701
  have w423081 : d.D (F.v892529 s) ≤ J ^ 2 := by
    rw [hJ2]
    have h1 : ((k : ℝ) * ρ) ^ 2 * ht s ≤ (u ^ 2) ^ 2 * u ^ 30 := by
      calc ((k : ℝ) * ρ) ^ 2 * ht s ≤ ((k : ℝ) * ρ) ^ 2 * u ^ 30 :=
            mul_le_mul_of_nonneg_left hts' (sq_nonneg _)
        _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    have h2 : (u ^ 2) ^ 2 * u ^ 30 = u ^ 34 := by ring
    have a1 := w391890 30 39 (by norm_num)
    have a2 := w391890 34 39 (by norm_num)
    have a3 : 2 * u ^ 39 ≤ u ^ 40 := by
      have : u ^ 40 = u * u ^ 39 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have w432886 : ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by rw [w891574]; push_cast; exact w615223
  have hu2 : 20 * u ≤ u ^ 200 := by
    have : 20 * u ≤ u * u := mul_le_mul_of_nonneg_right w814052 hu0
    have h2 := w391890 2 200 (by norm_num)
    calc 20 * u ≤ u * u := this
      _ = u ^ 2 := by ring
      _ ≤ u ^ 200 := h2
  have w527694 : (u ^ 200 : ℝ) ≤ S.pmin := by rw [← w365400]; exact hN.pmin
  have hp1 : 2 * k + 8 ≤ S.pmin := by
    have : ((2 * k + 8 : ℕ) : ℝ) ≤ S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hp2 : 2 * H < S.pmin := by
    have : ((2 * H : ℕ) : ℝ) < S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hR := hrep _ le_rfl ⟨hp1, hp2⟩
  refine ⟨w446516, w423081, w432886, w479142 S hR ?_ ?_⟩
  ·
    have w306636 : (0 : ℝ) < k := Nat.cast_pos.mpr w532320
    have w578897 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr w532320
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, w149917, inv_pow, ← pow_mul]
    have hr : √(4 * (k * ρ) * S.η) ≤ 1 := by
      rw [Real.sqrt_le_one, hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have := w391890 3 40 (by norm_num)
      have : 4 * u ^ 2 ≤ u ^ 3 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hδ : ((k : ℝ) * e + √(4 * (k * ρ) * S.η)) / k ≤ e + 1 := by
      rw [div_le_iff₀ w306636]
      have h1 : (e + 1) * (k : ℝ) = k * e + k := by ring
      rw [h1]
      linarith only [hr, w578897]
    obtain ⟨-, hκκ', -, hκ'⟩ := hN.w927159
    obtain ⟨-, hcb⟩ := hN.w553183 k (∑ x, (a x : ℝ))
        (hku.trans (by rw [w149917]; simpa using w391890 1 20 (by norm_num)))
      (Finset.sum_nonneg fun x _ => (a x).coe_nonneg)
          (hau.trans (by rw [w149917]; simpa using w391890 1 20 (by norm_num)))
    have hL2 : (0 : ℝ) ≤ (S.lam : ℝ) ^ 2 := sq_nonneg _
    have w143865 : (0 : ℝ) ≤ n := n.cast_nonneg
    have w607361 : 0 ≤ (n : ℝ) * (S.lam : ℝ) ^ 2 := mul_nonneg w143865 hL2
    have hc1 : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
      gcongr; nlinarith only [w579674]
    have w009678 : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hκκ'.trans hκ') w143865
    have hμ : 2 * (v296260 n S.κ (fun j => a (α, j)) - v296260 n S.κ (fun j => a (γ, j)) + S.w553183 k
        (∑ x, (a x : ℝ)))
        ≤ (S.lam : ℝ) ^ 2 * n := by
      linarith only [w749115, hcb, hc1, w009678, w607361]
    have hsq : √(2 * (v296260 n S.κ (fun j => a (α, j)) - v296260 n S.κ (fun j => a (γ, j))
          + S.w553183 k (∑ x, (a x : ℝ))) / k) ≤ S.lam * √(n / k) := by
      calc _ ≤ √((S.lam : ℝ) ^ 2 * n / k) := Real.sqrt_le_sqrt (by gcongr)
        _ = √((S.lam : ℝ) ^ 2 * (n / k)) := by rw [mul_div_assoc]
        _ = S.lam * √(n / k) := by rw [Real.sqrt_mul (by positivity),
                                     Real.sqrt_sq (S.lam.coe_nonneg)]
    linarith only [hδ, hsq]
  ·
    rw [w697661]
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, w149917, inv_pow, ← pow_mul]
    have h1 : 4 * ((k : ℝ) * ρ) * F.v764731 S / S.η ≤ 4 * u ^ 72 := by
      rw [hη, div_inv_eq_mul]
      calc 4 * ((k : ℝ) * ρ) * F.v764731 S * u ^ 40 ≤ 4 * ((k : ℝ) * ρ) * u ^ 30 * u ^ 40 := by gcongr
        _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
        _ = 4 * u ^ 72 := by ring
    have w463900 : Real.log ((H : ℝ) + 1) ≤ H := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity); linarith only [this]
    have hT : ht s + Real.log ((H : ℝ) + 1) ≤ 2 * u ^ 30 := by
      have := w391890 1 30 (by norm_num); rw [pow_one] at this; linarith only [this, hts', w463900, w774246]
    have h2 : 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 8 * u ^ 31 := by
      calc 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤
            2 * ((k : ℝ) + 1) * (2 * u ^ 30) := by gcongr
        _ ≤ 2 * (u + u) * (2 * u ^ 30) := by gcongr
        _ = 8 * u ^ 31 := by ring
    have a1 := w391890 72 99 (by norm_num)
    have a2 := w391890 31 99 (by norm_num)
    have a3 : 12 * u ^ 99 ≤ u ^ 100 := by
      have : u ^ 100 = u * u ^ 99 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [w814052]) (by positivity)
    linarith only [h1, h2, a1, a2, a3]

end w439130.E.v902892.w727035.w996690
