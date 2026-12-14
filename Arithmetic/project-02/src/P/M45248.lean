import P.M88360

noncomputable section

open PowerSeries Finset

namespace w439130.w705092.w541206.v228379.w778479
open w439130.w705092.w541206.v228379.w971563

variable {R : Type} [CommRing R]

theorem w592441 {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {a b K : ℕ} {t : R} {Y P : PowerSeries R}
    {ι : Type} {L : Finset ι} {c : ι → R} {e f g : ι → ℕ} {r x δ A : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (w522544 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hP0 : constantCoeff P = 0)
    (hP : C t * ((Y ^ b - 1) - P * ∑ j ∈ range a, ((1 + P) ^ j - 1) -
      ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) = P)
    (hY : ∀ W, w556623 ν r W (Y - 1) ≤ x) (ht : ν t ≤ A) (hc : ∀ i ∈ L, ν (c i) ≤ A) (he : ∀ i ∈ L, 1 ≤ e i)
    (hf : ∀ i ∈ L, f i ≤ K) (hg : ∀ i ∈ L, g i ≤ K) (ha : a ≤ K) (hb : b ≤ K) (hL : L.card ≤ K)
    (hineq : A * (K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K)) ≤ δ) :
    ∀ W, w556623 ν r W P ≤ δ := by
  have h2K : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hmono : ∀ n ≤ K, (n : ℝ) * 2 ^ n ≤ K * 2 ^ K := fun n hn =>
    mul_le_mul (by exact_mod_cast hn) (pow_le_pow_right₀ (by norm_num) hn) (by positivity) (by positivity)
  have hpow2 : ∀ {y : ℝ}, 0 ≤ y → y ≤ 1 → ∀ n ≤ K, (1 + y) ^ n ≤ 2 ^ K := fun hy0 hy1 n hn =>
    (pow_le_pow_left₀ (by linarith) (by linarith) n).trans (pow_le_pow_right₀ (by norm_num) hn)
  intro W
  induction W with
  | zero =>
    simp [w556623, hP0]
    exact w522544
  | succ W ih =>
    set T := ∑ j ∈ range a, ((1 + P) ^ j - 1) with w954161
    set S := ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i with w677583
    have hP1 : w556623 ν r W ((1 + P) - 1) ≤ δ := by rwa [add_sub_cancel_left]
    have w404670 : constantCoeff T = 0 := by simp [w954161, hP0]
    have hT : w556623 ν r W T ≤ K * (K * 2 ^ K * δ) := by
      refine (w124119 hr0 W _ _).trans ?_
      have w220495 : ∀ j ∈ range a, w556623 ν r W ((1 + P) ^ j - 1) ≤ K * 2 ^ K * δ := by
        intro j hj
        have w110581 : j ≤ K := (Finset.mem_range.mp hj).le.trans ha
        calc w556623 ν r W ((1 + P) ^ j - 1) ≤ (1 + δ) ^ j - 1 := w612481 hr0 W hP1 j
          _ ≤ j * 2 ^ j * δ := w073088 w522544 hδ1 j
          _ ≤ K * 2 ^ K * δ := mul_le_mul_of_nonneg_right (hmono j w110581) w522544
      refine (Finset.sum_le_sum w220495).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
    have w790002 : w556623 ν r (W + 1) (P * T) ≤ δ * (K * (K * 2 ^ K * δ)) :=
      (w577427 hr0 W hP0 w404670).trans
        (mul_le_mul ih hT (w420225 hr0 W T) w522544)
    have w099323 : w556623 ν r (W + 1) (Y ^ b - 1) ≤ K * 2 ^ K * x :=
      calc w556623 ν r (W + 1) (Y ^ b - 1) ≤ (1 + x) ^ b - 1 := w612481 hr0 (W + 1) (hY _) b
        _ ≤ b * 2 ^ b * x := w073088 hx0 hx1 b
        _ ≤ K * 2 ^ K * x := mul_le_mul_of_nonneg_right (hmono b hb) hx0
    have hS : w556623 ν r (W + 1) S ≤ K * (A * r * 2 ^ K * 2 ^ K) := by
      refine (w124119 hr0 (W + 1) _ _).trans ?_
      have w220495 : ∀ i ∈ L, w556623 ν r (W + 1) (C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) ≤
          A * r * 2 ^ K * 2 ^ K := by
        intro i hi
        rw [show C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i = C (c i) * (X ^ e i * (Y ^ f i * (1 + P) ^ g i)) by ring]
        have w179044 : w556623 ν r W (Y ^ f i) ≤ 2 ^ K :=
          (w947163 hr0 hν W (hY W) (f i)).trans (hpow2 hx0 hx1 _ (hf i hi))
        have w676923 : w556623 ν r W ((1 + P) ^ g i) ≤ 2 ^ K :=
          (w947163 hr0 hν W hP1 (g i)).trans (hpow2 w522544 hδ1 _ (hg i hi))
        have w728137 : w556623 ν r W (Y ^ f i * (1 + P) ^ g i) ≤ 2 ^ K * 2 ^ K :=
          (w600875 hr0 W _ _).trans (mul_le_mul w179044 w676923 (w420225 hr0 W _) (by positivity))
        calc w556623 ν r (W + 1) (C (c i) * (X ^ e i * (Y ^ f i * (1 + P) ^ g i)))
            ≤ ν (c i) * w556623 ν r (W + 1) (X ^ e i * (Y ^ f i * (1 + P) ^ g i)) :=
              w474500 hr0 _ _ _
          _ ≤ A * (r * (2 ^ K * 2 ^ K)) :=
              mul_le_mul (hc i hi) ((w233693 hr0 hr1 W (he i hi) _).trans
                (mul_le_mul_of_nonneg_left w728137 hr0)) (w420225 hr0 _ _) hA
          _ = A * r * 2 ^ K * 2 ^ K := by ring
      refine (Finset.sum_le_sum w220495).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
    have hQ : w556623 ν r (W + 1) ((Y ^ b - 1) - P * T - S) ≤
        K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K) :=
      (w057833 hr0 _ _ _).trans (add_le_add ((w057833 hr0 _ _ _).trans (add_le_add w099323 w790002)) hS)
    rw [← hP]
    calc w556623 ν r (W + 1) (C t * ((Y ^ b - 1) - P * T - S))
        ≤ ν t * w556623 ν r (W + 1) ((Y ^ b - 1) - P * T - S) := w474500 hr0 _ _ _
      _ ≤ A * (K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K)) :=
          mul_le_mul ht hQ (w420225 hr0 _ _) hA
      _ ≤ δ := hineq

end w439130.w705092.w541206.v228379.w778479
