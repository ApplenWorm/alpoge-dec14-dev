import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400

theorem w584702 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    w075803.v296260 n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold w075803.v296260
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

theorem w009076 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) : 0 ≤ w075803.v296260 n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (a j).2 (by positivity)) hκ

theorem v479324.w530308 {A : v746865} {d : v622112 A} {n : ℕ} (K : v479324 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.v818239 z a ∧ K.v818239 z a ≤ B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.S.w963999
  unfold v479324.v818239
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (w009076 hκ _) (hz α).1, ?_⟩
  calc ∑ α, w075803.v296260 n K.S.κ (fun j => a (α, j)) * z α
      ≤ ∑ α, (n * K.S.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        Finset.sum_le_sum fun α _ => mul_le_mul (w584702 hκ _) (hz α).2 (hz α).1
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hκ) (Finset.sum_nonneg fun j _ => (a (α, j)).2))
    _ = B * (n * K.S.κ) * ∑ α, ∑ j, (a (α, j) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ = B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by rw [Fintype.sum_prod_type]

theorem w895203 : w480548 := by
  intro w763812 w982678 w003307 A d n S b C J t Q hpre
  have hN : (w997149 S b J t Q).w306008 := w003307 S b C J t Q hpre
  obtain ⟨w747676, -, hlt, w802162, -⟩ := w982678 S b C J t Q hpre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, w546358, _⟩ := w763812.rep
  obtain ⟨_, w986768⟩ := w763812.w740541
  intro σ _ _ Z z a hz hcard hsum
  have hQ : (1 : ℝ) ≤ Q := hN.w521076
  have w332728 : (0 : ℝ) < Q := hN.w955518
  have w941654 : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hN.w654653
  have w313712 : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hN.v523752
  have w876976 : ∀ {i j : ℕ}, i ≤ j → (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.v321964
  have w100796 : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.w189020
  have w951197 : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hN.v170258 hx hij
  have w575744 : ∀ (x : ℝ) {a i j : ℕ}, j = i + a → (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hN.w628091 x e
  have ht : (Q : ℝ) ^ 200 ≤ t := hpre.w115822
  have w038255 : (1 : ℝ) ≤ t := by linarith
  have w217079 : (0 : ℝ) < t := by linarith
  have hJ1 : (1 : ℝ) ≤ J := hN.w388164
  have w281186 : (0 : ℝ) < J := by linarith
  have w262360 : (0 : ℝ) ≤ (S.lam : ℝ) := S.lam.2
  set L : ℝ := (S.lam : ℝ) with w842274
  set s : ℝ := ∑ x, (a x : ℝ) with w039754
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have w034466 : s ≤ (Q : ℝ) ^ 28 := hsum
  have w717004 : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (w876976 hi).trans ht
  have w559366 : (Fintype.card σ : ℝ) ≤ (Q : ℝ) ^ 15 := by exact_mod_cast hcard
  have w621878 : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := by
    calc (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
          mul_le_mul w559366 hN.w719420 (Nat.cast_nonneg n) (w941654 15).le
      _ = (Q : ℝ) ^ 16 := by ring
      _ ≤ t := w717004 16 (by norm_num)
      _ ≤ t ^ 7 := le_self_pow₀ w038255 (by norm_num)
  have hst : s ≤ t ^ 3 := w034466.trans ((w717004 28 (by norm_num)).trans (le_self_pow₀ w038255 (by norm_num)))
  obtain ⟨y, w674138, w410011, -, hD, w188411⟩ :=
    w986768 S b C J t Z z 0 a hpre.num hpre.w641148 hz (Real.rpow_nonneg w281186.le _) w621878 hst
  have w032394 : L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith) w217079 (le_self_pow₀ w038255 (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ 2 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith [w313712 28]) w217079 (le_self_pow₀ w038255 (by norm_num))
    have h3 : 6 * (Q : ℝ) ^ 28 / t ≤ 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 :=
      div_le_div_of_nonneg_left (by positivity) (w941654 200) ht
    have h4 : 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ (w941654 200) (w941654 60)]
      calc 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ 100 * (Q : ℝ) ^ 88 := by linarith [w941654 88]
        _ ≤ (Q : ℝ) ^ 200 := w100796 (by norm_num)
        _ = 1 * (Q : ℝ) ^ 200 := (one_mul _).symm
    calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) := by
          refine mul_le_mul_of_nonneg_left ?_ w262360
          have : 4 * (Q : ℝ) ^ 28 / t + 2 * (Q : ℝ) ^ 28 / t = 6 * (Q : ℝ) ^ 28 / t := by ring
          linarith
      _ = L / (Q : ℝ) ^ 60 := by ring
  have w446369 : (100 : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : (4000 : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      w747676.trans ((le_self_pow₀ w038255 (by omega : b + 30 ≠ 0)).trans w802162)
    have h2 : J ^ (1 / 10 : ℝ) ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h3 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add w281186]; norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg w281186.le _)
  have w552476 : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.w261875 _ (hz α).1, (hpre.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := (w997149 S b J t Q).w530308 z a w552476
  set X : ℝ := L ^ 2 * J with w836095
  have w966046 : 0 ≤ X := by positivity
  have w711106 : (w997149 S b J t Q).v818239 z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hN.w086607
    calc (w997149 S b J t Q).v818239 z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) w034466 hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by rw [w836095]; ring
      _ ≤ (Q : ℝ) ^ 29 * X := by linarith [mul_nonneg (w941654 29).le w966046]
  have w977415 : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact ht)
  have w321220 : d.D y ≤ (w997149 S b J t Q).v818239 z a + X / (Q : ℝ) ^ 60 := by
    have e1 : 3 / √t * (w997149 S b J t Q).v818239 z a ≤ 3 * (X / (Q : ℝ) ^ 71) := by
      calc 3 / √t * (w997149 S b J t Q).v818239 z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (w941654 100) w977415) w711106 hg0 (by positivity)
        _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
        _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [w575744 X (by norm_num : 100 = 71 + 29)]
    have e2 : L ^ 2 * J / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left w966046 (w941654 71) ((w717004 71 (by norm_num)).trans (le_self_pow₀ w038255 (by norm_num)))
    have w694113 : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 := w951197 w966046 (by norm_num)
    have w033666 : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg w966046 (w941654 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * (w997149 S b J t Q).v818239 z a + L ^ 2 * J / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have w788170 : L * t ^ 29 ≤ J ^ (1 / 10 : ℝ) := hlt
    have w887557 : 1 ≤ t ^ 29 := one_le_pow₀ w038255
    have w065034 : L ≤ J ^ (1 / 10 : ℝ) := le_trans (le_mul_of_one_le_right w262360 w887557) w788170
    have w268380 : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := by
      calc 2 * (Q : ℝ) ^ 29 ≤ 100 * (Q : ℝ) ^ 29 := by linarith [w941654 29]
        _ ≤ (Q : ℝ) ^ 30 := w100796 (by norm_num)
        _ ≤ t := w717004 30 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ w038255 (by norm_num)
    have w740289 : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X := by
      calc X / (Q : ℝ) ^ 60 ≤ X := div_le_self w966046 (w313712 60)
        _ ≤ (Q : ℝ) ^ 29 * X := le_mul_of_one_le_left w966046 (w313712 29)
    calc d.D y ≤ (w997149 S b J t Q).v818239 z a + X / (Q : ℝ) ^ 60 := w321220
      _ ≤ 2 * (Q : ℝ) ^ 29 * X := by linarith
      _ = (2 * (Q : ℝ) ^ 29 * L) * L * J := by rw [w836095]; ring
      _ ≤ (L * t ^ 29) * L * J := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ w262360) w281186.le
          nlinarith
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J :=
          mul_le_mul_of_nonneg_right (mul_le_mul w788170 w065034 w262360 (Real.rpow_nonneg w281186.le _)) w281186.le
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add w281186, ← Real.rpow_add_one w281186.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have w750152 : d.D y ≤ J ^ 2 := by
    calc d.D y ≤ J ^ (5 / 4 : ℝ) := hD1
      _ ≤ J ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      _ = J ^ 2 := Real.rpow_two J
  have hρ : ⌊t ^ (b + 16)⌋₊ ≤ 1 * ⌊J ^ (1 / 10 : ℝ)⌋₊ := by
    rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ w038255 (by omega)).trans w802162)
  refine ⟨y, ⟨w410011, hD1⟩, ⟨⟨w674138, w410011.mono hρ, ?_⟩, ?_⟩, ?_⟩
  · show d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul]
    exact w750152
  · have w476890 : L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
      rw [← Finset.sum_div, ← mul_div_assoc]
      exact w032394
    refine w546358 S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ w188411 w476890 ?_ ?_
    · show ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast w446369
    · show J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · show d.D y ≤ (w997149 S b J t Q).v818239 z a + L / (Q : ℝ) ^ 60 * L * J
    have : L / (Q : ℝ) ^ 60 * L * J = X / (Q : ℝ) ^ 60 := by rw [w836095]; ring
    rw [this]
    exact w321220

end w439130.E.w816080
