import P.M81678
import P.M66195

noncomputable section
namespace w439130.w660845.w118774
open NumberField Polynomial w845435

variable {K : Type} [Field K] [NumberField K]

theorem w795794 (r : 𝓞 K) : w154556 (C (C r)) = house (r : K) := by
  rw [w030258]
  by_cases h : r = 0
  · subst h
    simp [house]
  · rw [support_C h, Finset.sum_singleton, coeff_C_zero]

theorem w178716 : w154556 (X : (𝓞 K)[X][X]) ≤ 1 := by
  have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
  rw [w154556, support_X, Finset.sum_singleton, coeff_X_one, ← C_1, support_C one_ne_zero, Finset.sum_singleton,
    coeff_C_zero]
  simp [h1]

theorem w145374 : w154556 (C X : (𝓞 K)[X][X]) ≤ 1 := by
  rw [w030258]
  simp [house]

theorem w628417 {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    w154556 (∑ i ∈ s, F i) ≤ ∑ i ∈ s, w154556 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w154556]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (w230402 _ _).trans (by linarith)

theorem w977488 {P : (𝓞 K)[X][X]} {B : ℝ} (hB : 1 ≤ B) (h : w154556 P ≤ B) (n : ℕ) :
    w154556 (P ^ n) ≤ B ^ n :=
  (w351759 P n).trans (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hB h) n)

theorem w982929 (n : ℕ) : house (((n : 𝓞 K) : K)) = n := by
  simpa using house_intCast (K := K) (n : ℤ)

theorem w858546 {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ w097175 ∈ G.support, w097175 0 ≤ δ ∧ w097175 1 ≤ δ := by
    intro w097175 hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun w097175 ↦ (w097175 0, w097175 1)) ?_ ?_
        · intro w097175 hmo
          have := hle w097175 hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem w712293 (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ N κ : ℕ} (hN : 1 ≤ N) (w168020 : N ≤ δ)
    (hG : G₀.totalDegree ≤ N) (hκ : κ ≤ N) {E : ℝ} (w400209 : 1 ≤ E) (hE : ∀ d, house ((G₀.coeff d : 𝓞 K) : K) ≤ E) :
    house (((w487488 G₀ N).eval (κ : 𝓞 K) : 𝓞 K) : K) ≤ 2 * E * ((δ : ℝ) + 1) ^ (δ + 2) ∧
      w154556 (w381272 G₀ N ((w487488 G₀ N).eval (κ : 𝓞 K)) κ) ≤ (2 * E * ((δ : ℝ) + 1) ^ (δ + 2)) ^ (2 * δ + 2) := by
  set D : ℝ := (δ : ℝ) + 1 with w134855
  set a : 𝓞 K := (w487488 G₀ N).eval (κ : 𝓞 K) with ha
  set B : ℝ := 2 * E * D ^ (δ + 2) with hB
  have hδ1 : (1 : ℝ) ≤ δ := by exact_mod_cast hN.trans w168020
  have hD1 : 1 ≤ D := by rw [w134855]; linarith
  have w322788 : (κ : ℝ) ≤ D := by
    rw [w134855]
    have : (κ : ℝ) ≤ δ := by exact_mod_cast hκ.trans w168020
    linarith
  have w321252 : (δ : ℝ) ≤ D := by rw [w134855]; linarith
  have hS : (G₀.support.card : ℝ) ≤ D ^ 2 := by
    rw [w134855]; exact_mod_cast w858546 G₀ (hG.trans w168020)
  have w238492 : ∀ n, 1 ≤ D ^ n := fun n ↦ one_le_pow₀ hD1
  have w193190 : 1 ≤ E * D ^ (δ + 2) := by nlinarith [w238492 (δ + 2)]
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith
  have w347809 : 2 ≤ B := by rw [hB]; nlinarith
  have hB0 : 0 ≤ B := by linarith
  have w634891 : D ≤ B := by
    have h := pow_le_pow_right₀ hD1 (show 1 ≤ δ + 2 by omega)
    rw [pow_one] at h
    rw [hB]; nlinarith
  have haK : ((a : 𝓞 K) : K) = ∑ d ∈ G₀.support,
      (if d 0 + d 1 = N then ((G₀.coeff d : 𝓞 K) : K) * (κ : K) ^ d 0 else 0) := by
    rw [ha, w487488, eval_finset_sum]
    change algebraMap (𝓞 K) K _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [eval_monomial]
  have w820797 : house ((a : 𝓞 K) : K) ≤ E * D ^ (δ + 2) := by
    rw [haK]
    refine (house_sum_le_sum_house _ _).trans ?_
    have w220495 : ∀ d ∈ G₀.support, house (if d 0 + d 1 = N then ((G₀.coeff d : 𝓞 K) : K) * (κ : K) ^ d 0 else 0)
        ≤ E * D ^ δ := fun d hd ↦ by
      have hs := w198534 hG hd
      split_ifs
      · refine (house_mul_le _ _).trans ?_
        refine mul_le_mul (hE d) ((house_pow_le _ _).trans ?_) (house_nonneg _) (by linarith)
        have hk : house (κ : K) = κ := by simpa using w982929 (K := K) κ
        rw [hk]
        calc (κ : ℝ) ^ d 0 ≤ D ^ d 0 := pow_le_pow_left₀ (Nat.cast_nonneg _) w322788 _
          _ ≤ D ^ δ := pow_le_pow_right₀ hD1 (by omega)
      · simp only [house, map_zero, norm_zero]
        positivity
    calc _ ≤ ∑ d ∈ G₀.support, E * D ^ δ := Finset.sum_le_sum w220495
      _ = G₀.support.card * (E * D ^ δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (E * D ^ δ) := mul_le_mul_of_nonneg_right hS (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
      _ = E * D ^ (δ + 2) := by ring
  refine ⟨w820797.trans (by rw [hB]; linarith), ?_⟩
  have hc : ∀ d, w154556 (C (C (G₀.coeff d))) ≤ E := fun d ↦ by rw [w795794]; exact hE d
  have hA : w154556 (C (C a)) ≤ E * D ^ (δ + 2) := by rw [w795794]; exact w820797
  have hκs : w154556 (C (C (κ : 𝓞 K))) ≤ D := by rw [w795794, w982929]; exact w322788
  have w847706 : ∀ r : 𝓞 K, w154556 (C (C r * X)) ≤ w154556 (C (C r)) := fun r ↦ by
    rw [map_mul]
    refine (w477822 _ _).trans ?_
    nlinarith [w145374 (K := K), w179942 (C (C r))]
  have w506820 : w154556 (C (C (κ : 𝓞 K)) * X) ≤ D := by
    refine (w477822 _ _).trans ?_
    nlinarith [w178716 (K := K), w179942 (C (C (κ : 𝓞 K)))]
  have w745081 : w154556 (v957874 a κ) ≤ B := by
    rw [v957874]
    refine (w230402 _ _).trans ?_
    have h1 := (w847706 a).trans hA
    have h2 : D ≤ E * D ^ (δ + 2) := by nlinarith [pow_le_pow_right₀ hD1 (by omega : 1 ≤ δ + 2), pow_one D]
    rw [hB]; linarith
  have hX1 : ∀ n, w154556 ((X : (𝓞 K)[X][X]) ^ n) ≤ 1 := fun n ↦ by
    simpa using w977488 le_rfl w178716 n
  have htail : ∀ p, w154556 (v440542 a κ p) ≤ p * B ^ (p - 1) := fun p ↦ by
    refine (w628417 _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range p, B ^ (p - 1) := Finset.sum_le_sum fun i hi ↦ by
            rw [Finset.mem_range] at hi
            refine (w477822 _ _).trans ?_
            calc _ ≤ B ^ i * B ^ (p - 1 - i) := mul_le_mul (w977488 hB1 w745081 i)
                    (w977488 hB1 (w506820.trans w634891) _) (w179942 _)
                    (by positivity)
              _ = B ^ (p - 1) := by rw [← pow_add]; congr 1; omega
      _ = p * B ^ (p - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have w220495 : ∀ d ∈ G₀.support, w154556 (term G₀ N a κ d) ≤ E * δ * B ^ (2 * δ) := fun d hd ↦ by
    have hs := w198534 hG hd
    unfold term
    split_ifs with h
    · rw [map_mul, map_pow, map_mul, map_pow]
      refine (w477822 _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hX1 _) (w179942 _)).trans ?_
      rw [mul_one]
      refine (w477822 _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (w477822 _ _) (w179942 _)).trans ?_
      have h1 := w977488 hB1 (hA.trans (by rw [hB]; linarith)) (N - 1 - (d 0 + d 1))
      have h2 := w977488 hB1 w745081 (d 0)
      have h4 : 0 ≤ B ^ (2 * δ) := pow_nonneg hB0 _
      calc w154556 (C (C (G₀.coeff d))) * w154556 (C (C a) ^ (N - 1 - (d 0 + d 1))) *
            w154556 (v957874 a κ ^ d 0) ≤ E * B ^ (N - 1 - (d 0 + d 1)) * B ^ d 0 :=
            mul_le_mul (mul_le_mul (hc d) h1 (w179942 _) (by linarith)) h2 (w179942 _)
              (mul_nonneg (by linarith) (pow_nonneg hB0 _))
        _ = E * B ^ (N - 1 - (d 0 + d 1) + d 0) := by rw [pow_add]; ring
        _ ≤ E * B ^ (2 * δ) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by linarith)
        _ = E * 1 * B ^ (2 * δ) := by ring
        _ ≤ E * δ * B ^ (2 * δ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ1 (by linarith)) h4
    · refine (w477822 _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hX1 _) (w179942 _)).trans ?_
      rw [mul_one]
      refine (w477822 _ _).trans ?_
      have w579870 : (d 0 : ℝ) ≤ δ := by exact_mod_cast (show d 0 ≤ δ by omega)
      calc w154556 (C (C (G₀.coeff d) * X)) * w154556 (v440542 a κ (d 0)) ≤ E * (δ * B ^ (2 * δ)) := by
            refine mul_le_mul ((w847706 _).trans (hc d)) ((htail _).trans ?_) (w179942 _) (by linarith)
            exact mul_le_mul w579870 (pow_le_pow_right₀ hB1 (by omega)) (pow_nonneg hB0 _) (by linarith)
        _ = E * δ * B ^ (2 * δ) := by ring
  have hsum : w154556 (∑ d ∈ G₀.support, term G₀ N a κ d) ≤ B ^ (2 * δ + 1) := by
    refine (w628417 _ _).trans ?_
    calc _ ≤ ∑ d ∈ G₀.support, E * δ * B ^ (2 * δ) := Finset.sum_le_sum w220495
      _ = G₀.support.card * (E * δ * B ^ (2 * δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (E * D * B ^ (2 * δ)) := mul_le_mul hS (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left w321252 (by linarith)) (pow_nonneg hB0 _)) (mul_nonneg (mul_nonneg (by linarith)
            (by linarith)) (pow_nonneg hB0 _)) (pow_nonneg (by linarith) _)
      _ = (E * D ^ 3) * B ^ (2 * δ) := by ring
      _ ≤ B * B ^ (2 * δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB0 _)
          have h3 : D ^ 3 ≤ D ^ (δ + 2) := pow_le_pow_right₀ hD1 (by omega)
          have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ E)
          rw [hB]; nlinarith [w193190]
      _ = B ^ (2 * δ + 1) := by ring
  rw [w381272]
  refine (w230402 _ _).trans ?_
  have h1 := hX1 N
  have h2 : 1 ≤ B ^ (2 * δ + 1) := one_le_pow₀ hB1
  calc _ ≤ B ^ (2 * δ + 1) + B ^ (2 * δ + 1) := by linarith
    _ = 2 * B ^ (2 * δ + 1) := by ring
    _ ≤ B * B ^ (2 * δ + 1) := mul_le_mul_of_nonneg_right w347809 (pow_nonneg hB0 _)
    _ = B ^ (2 * δ + 2) := by ring

end w439130.w660845.w118774
