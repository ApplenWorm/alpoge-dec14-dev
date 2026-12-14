import P.M20073
import P.M81101

open scoped NNReal
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466

private theorem w009076 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    0 ≤ w075803.v296260 n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) hκ

private theorem w584702 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    w075803.v296260 n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  rw [w075803.v296260, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

namespace w444176
variable {A : v746865} {d : v622112 A} {n : ℕ} (K : w444176 d n)

private theorem w541863 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0)
    {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.w557612 z a ∧ K.w557612 z a ≤ B * (n * K.level.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.level.w963999
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (w009076 hκ _) (hz α).1, ?_⟩
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hs : 0 ≤ ∑ j, (a (α, j) : ℝ) := Finset.sum_nonneg fun j _ => (a (α, j)).2
  calc w075803.v296260 n K.level.κ (fun j => a (α, j)) * z α
      ≤ (n * K.level.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        mul_le_mul (w584702 hκ _) (hz α).2 (hz α).1 (by positivity)
    _ = B * (n * K.level.κ) * ∑ j, (a (α, j) : ℝ) := by ring

end w444176

namespace w062365
variable {A : v746865} {d : v622112 A} {n : ℕ} {S : w361980 d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem w566949 (h : w062365 S b C J t Q) :
    (w942212 S b J t Q).w059216 := by
  intro σ _ _ Z z a hz hcard hsum
  have hU := h.w322204
  obtain ⟨w747676, -, hlt, w802162, -⟩ := h.w483221
  obtain ⟨-, w002318⟩ := w982958.w611210
  obtain ⟨_, _, _, _, _, _, _, _, _, _, w546358, _⟩ := w982958.w485728
  have w891960 : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hU.w108856
  have w453503 : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hU.w429866
  have w951890 : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hU.w473987
  have w450332 : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hU.w402796 hx hij
  have w471809 : ∀ (x : ℝ) {a i j : ℕ}, j = i + a →
      (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hU.w889977 x e
  have w717004 : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (hU.w360916 hi).trans h.w115822
  have w038255 : 1 ≤ t := (w453503 0).trans (w717004 0 (by norm_num))
  have w217079 : 0 < t := by linarith
  have hJ1 : 1 ≤ J := hU.w388164
  have w281186 : 0 < J := by linarith
  set L : ℝ := (S.lam : ℝ)
  have w262360 : 0 ≤ L := S.lam.2
  set s : ℝ := ∑ x, (a x : ℝ)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have w034466 : s ≤ (Q : ℝ) ^ 28 := hsum
  have w621878 : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := calc
    (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
        mul_le_mul (by exact_mod_cast hcard) hU.w553468 (Nat.cast_nonneg n) (w891960 15).le
    _ = (Q : ℝ) ^ 16 := by ring
    _ ≤ t ^ 7 := (w717004 16 (by norm_num)).trans (le_self_pow₀ w038255 (by norm_num))
  have hst : s ≤ t ^ 3 :=
    w034466.trans ((w717004 28 (by norm_num)).trans (le_self_pow₀ w038255 (by norm_num)))
  obtain ⟨y, w674138, w410011, -, hD, w188411⟩ :=
    w002318 S b C J t Z z 0 a h.num h.w641148 hz (Real.rpow_nonneg w281186.le _) w621878 hst
  have w032394 : 4 * s / t ^ 3 + (1 + s) / t ^ 4 ≤ 1 / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * s / t :=
      div_le_div_of_nonneg_left (by positivity) w217079 (le_self_pow₀ w038255 (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ (1 + s) / t :=
      div_le_div_of_nonneg_left (by positivity) w217079 (le_self_pow₀ w038255 (by norm_num))
    have h3 : (4 * s + (1 + s)) / t ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ w217079 (w891960 60)]
      calc (4 * s + (1 + s)) * (Q : ℝ) ^ 60 ≤ 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 := by
            gcongr; linarith [w453503 28]
        _ = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ (Q : ℝ) ^ 89 := by linarith [w951890 (by norm_num : 88 < 89), w891960 88]
        _ ≤ 1 * t := by rw [one_mul]; exact w717004 89 (by norm_num)
    rw [add_div] at h3
    linarith
  have w446369 : 100 * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : 100 ≤ J ^ (1 / 6 : ℝ) := calc
      (100 : ℝ) ≤ t := by linarith
      _ ≤ t ^ (b + 30) := le_self_pow₀ w038255 (by omega)
      _ ≤ J ^ (1 / 10 : ℝ) := w802162
      _ ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h2 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add w281186]; norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg w281186.le _)
  set K := w942212 S b J t Q
  have w552476 : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.w261875 _ (hz α).1, (h.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := K.w541863 z a w552476
  set X : ℝ := L ^ 2 * J with hX
  have w966046 : 0 ≤ X := by positivity
  have w711106 : K.w557612 z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hU.w273181
    calc K.w557612 z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) w034466 hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by ring
      _ ≤ (Q : ℝ) ^ 29 * X := by nlinarith [w891960 29]
  have w321220 : d.D y ≤ K.w557612 z a + X / (Q : ℝ) ^ 60 := by
    have w977415 : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h.w115822)
    have e1 : 3 / √t * K.w557612 z a ≤ 3 * (X / (Q : ℝ) ^ 71) := calc
      3 / √t * K.w557612 z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (w891960 100) w977415) w711106 hg0
            (by positivity)
      _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
      _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [w471809 X (by norm_num : 100 = 71 + 29)]
    have e2 : X / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left w966046 (w891960 71)
        ((w717004 71 (by norm_num)).trans (le_self_pow₀ w038255 (by norm_num)))
    have w694113 : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 :=
      w450332 w966046 (by norm_num)
    have w033666 : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg w966046 (w891960 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * K.w557612 z a + X / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have w065034 : L ≤ J ^ (1 / 10 : ℝ) :=
      (le_mul_of_one_le_right w262360 (one_le_pow₀ w038255)).trans hlt
    have w268380 : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := calc
      2 * (Q : ℝ) ^ 29 ≤ (Q : ℝ) ^ 30 := by
          linarith [w951890 (by norm_num : 29 < 30), w891960 29]
      _ ≤ t ^ 29 := (w717004 30 (by norm_num)).trans (le_self_pow₀ w038255 (by norm_num))
    have w740289 : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X :=
      (div_le_self w966046 (w453503 60)).trans (le_mul_of_one_le_left w966046 (w453503 29))
    calc d.D y ≤ 2 * (Q : ℝ) ^ 29 * L * L * J := by rw [hX] at w711106 w740289 w321220; nlinarith
      _ ≤ t ^ 29 * L * L * J := by gcongr
      _ = (L * t ^ 29) * L * J := by ring
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J := by gcongr
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add w281186, ← Real.rpow_add_one w281186.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  refine ⟨y, ⟨w410011, hD1⟩, ⟨⟨w674138, w410011.mono ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ w038255 (by omega)).trans w802162)
  · change d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul, ← Real.rpow_two]
    exact hD1.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  · refine w546358 S Z _ y _ _ _ _ _ _ w188411 ?_ ?_ ?_
    · rw [← Finset.sum_div, ← mul_div_assoc]
      calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) :=
            mul_le_mul_of_nonneg_left w032394 w262360
        _ = L / (Q : ℝ) ^ 60 := mul_one_div L _
    · change ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast w446369
    · change J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · change d.D y ≤ K.w557612 z a + L / (Q : ℝ) ^ 60 * L * J
    calc d.D y ≤ K.w557612 z a + X / (Q : ℝ) ^ 60 := w321220
      _ = K.w557612 z a + L / (Q : ℝ) ^ 60 * L * J := by rw [hX]; ring

end w062365

end w403962.w816080
