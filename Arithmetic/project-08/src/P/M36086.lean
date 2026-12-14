module

public import Mathlib

@[expose] public section

namespace w387988.w652107

open Real Finset

theorem w560724 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun k : ℤ => r ^ k.natAbs) ((1 - r)⁻¹ + r * (1 - r)⁻¹) := by
  apply HasSum.of_nat_of_neg_add_one
  · simpa using hasSum_geometric_of_lt_one h0 h1
  · have : (fun n : ℕ => r ^ (-((n : ℤ) + 1)).natAbs) = fun n => r * r ^ n := by
      funext n
      rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega]
      ring
    rw [this]
    exact (hasSum_geometric_of_lt_one h0 h1).mul_left r

theorem w001461 {β : ℝ} (hβ : 0 ≤ β) (k : ℤ) :
    rexp (-β * k ^ 2) ≤ rexp (-β) ^ k.natAbs := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have h2 : (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs _).symm
  have h3 : (1 : ℝ) ≤ |(k : ℝ)| ∨ k = 0 := by
    rcases eq_or_ne k 0 with h | h
    · exact Or.inr h
    · left
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs h
      exact_mod_cast this
  have h4 : (k.natAbs : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h4, h2]
  rcases h3 with h | h
  · nlinarith [mul_nonneg (mul_nonneg hβ (sub_nonneg.2 h)) (abs_nonneg (k : ℝ))]
  · subst h; simp

theorem w383631 {b : ℝ} (hb : 0 < b) (Q : ℕ) :
    ∑ k ∈ range Q, rexp (-b * (k : ℝ) ^ 2) ≤ 1 + √(π / b) / 2 := by
  rcases Q with _ | Q
  · simp only [range_zero, sum_empty]; positivity
  rw [sum_range_succ']
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero]
  have hanti : AntitoneOn (fun x : ℝ => rexp (-b * x ^ 2)) (Set.Icc 0 (0 + Q)) := by
    intro u hu v w573381 huv
    apply Real.exp_le_exp.2
    have h0 := hu.1
    have h2 : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ h0 huv 2
    nlinarith
  have hsum := hanti.sum_le_integral
  have hint : ∫ x in (0 : ℝ)..(0 + Q), rexp (-b * x ^ 2) ≤ √(π / b) / 2 := by
    rw [intervalIntegral.integral_of_le (by positivity), ← integral_gaussian_Ioi b]
    apply MeasureTheory.setIntegral_mono_set (integrable_exp_neg_mul_sq hb).integrableOn
    · exact Filter.Eventually.of_forall fun x => (Real.exp_pos _).le
    · exact Set.Ioc_subset_Ioi_self.eventuallyLE
  have : ∑ i ∈ range Q, rexp (-b * ((i + 1 : ℕ) : ℝ) ^ 2) ≤ √(π / b) / 2 := by
    refine le_trans (le_of_eq ?_) (hsum.trans hint)
    refine sum_congr rfl fun i _ => ?_
    simp
  linarith

theorem w948844 {u v : ℤ} {S : ℕ} (hS : 0 < S)
    (w114894 : decide (0 ≤ u) = decide (0 ≤ v)) (hq : u.natAbs / S = v.natAbs / S) :
    |u - v| < S := by
  have ha := Nat.div_add_mod u.natAbs S
  have hb := Nat.div_add_mod v.natAbs S
  have w845128 := Nat.mod_lt u.natAbs hS
  have w841755 := Nat.mod_lt v.natAbs hS
  rw [hq] at ha
  generalize S * (v.natAbs / S) = t at ha hb
  have hsg : (0 ≤ u ↔ 0 ≤ v) := by simpa using w114894
  rw [abs_lt]
  rcases le_or_gt 0 u with hu | hu
  · have w573381 := hsg.1 hu
    have e1 : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg hu
    have e2 : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg w573381
    omega
  · have w573381 : v < 0 := by
      by_contra h
      exact absurd (hsg.2 (not_lt.1 h)) (not_le.2 hu)
    have e1 : (u.natAbs : ℤ) = -u := Int.ofNat_natAbs_of_nonpos hu.le
    have e2 : (v.natAbs : ℤ) = -v := Int.ofNat_natAbs_of_nonpos w573381.le
    omega

theorem w793065 {γ : ℝ} (hγ : 0 ≤ γ) (S : ℕ) (u : ℤ) :
    rexp (-γ * (u : ℝ) ^ 2) ≤ rexp (-γ * (S : ℝ) ^ 2 * ((u.natAbs / S : ℕ) : ℝ) ^ 2) := by
  apply Real.exp_le_exp.2
  have h1 : S * (u.natAbs / S) ≤ u.natAbs := Nat.mul_div_le _ _
  have h2 : ((S : ℝ) * ((u.natAbs / S : ℕ) : ℝ)) ≤ (u.natAbs : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_natAbs, Int.cast_abs] at h2
  have h3 : ((S : ℝ) * ((u.natAbs / S : ℕ) : ℝ)) ^ 2 ≤ (u : ℝ) ^ 2 := by
    rw [← sq_abs (u : ℝ)]
    exact pow_le_pow_left₀ (by positivity) h2 2
  nlinarith

theorem w200241 {ι : Type*} (s : Finset ι) (m m' : ι → ℤ) {S : ℕ}
    (hS : 0 < S) (Q : ℕ) (hQ : ∀ i ∈ s, (m i).natAbs / S < Q ∧ (m' i).natAbs / S < Q)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, |m i - m j| < S → |m' i - m' j| < S → i = j) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    ∑ i ∈ s, rexp (-γ * (m i : ℝ) ^ 2) * rexp (-γ * (m' i : ℝ) ^ 2) ≤
      4 * (∑ k ∈ range Q, rexp (-γ * (S : ℝ) ^ 2 * (k : ℝ) ^ 2)) ^ 2 := by
  classical
  set E : ℕ → ℝ := fun k => rexp (-γ * (S : ℝ) ^ 2 * (k : ℝ) ^ 2)
  set φ : ι → (Bool × Bool) × (ℕ × ℕ) := fun i =>
    ((decide (0 ≤ m i), decide (0 ≤ m' i)), ((m i).natAbs / S, (m' i).natAbs / S))
  set H : (Bool × Bool) × (ℕ × ℕ) → ℝ := fun z => E z.2.1 * E z.2.2
  have hinj : Set.InjOn φ s := by
    intro i hi j hj hij
    simp only [φ, Prod.mk.injEq] at hij
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hij
    exact hsep i hi j hj (w948844 hS h1 h3) (w948844 hS h2 h4)
  calc ∑ i ∈ s, rexp (-γ * (m i : ℝ) ^ 2) * rexp (-γ * (m' i : ℝ) ^ 2)
      ≤ ∑ i ∈ s, H (φ i) := by
        refine sum_le_sum fun i _ => ?_
        exact mul_le_mul (w793065 hγ S _) (w793065 hγ S _) (by positivity)
          (by positivity)
    _ = ∑ z ∈ s.image φ, H z := (sum_image hinj).symm
    _ ≤ ∑ z ∈ (univ : Finset (Bool × Bool)) ×ˢ (range Q ×ˢ range Q), H z := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro z hz
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
          simp only [mem_product, mem_univ, mem_range, true_and]
          exact hQ i hi
        · intro z _ _; positivity
    _ = 4 * (∑ k ∈ range Q, E k) ^ 2 := by
        rw [sum_product]
        simp only [H, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, sum_product,
          ← mul_sum, ← sum_mul, nsmul_eq_mul]
        push_cast
        ring

theorem w453271 (p : ℕ) (hp : 2 ^ 200 ≤ p) :
    16 * (Nat.sqrt (Nat.sqrt p) / 2) ^ 4 ≤ p ∧ p < 256 * (Nat.sqrt (Nat.sqrt p) / 2) ^ 4 ∧
      10 ^ 14 ≤ Nat.sqrt (Nat.sqrt p) / 2 := by
  set t := Nat.sqrt p
  set u := Nat.sqrt t
  set S := u / 2
  have w038255 : t * t ≤ p := Nat.sqrt_le p
  have w342257 : p < (t + 1) * (t + 1) := Nat.lt_succ_sqrt p
  have hu1 : u * u ≤ t := Nat.sqrt_le t
  have hu2 : t < (u + 1) * (u + 1) := Nat.lt_succ_sqrt t
  have w109726 : 2 * S ≤ u := by omega
  have w703482 : u ≤ 2 * S + 1 := by omega
  have hA : 16 * S ^ 4 ≤ p := by
    have h1 : (2 * S) * (2 * S) ≤ t := le_trans (Nat.mul_le_mul w109726 w109726) hu1
    calc 16 * S ^ 4 = ((2 * S) * (2 * S)) * ((2 * S) * (2 * S)) := by ring
      _ ≤ t * t := Nat.mul_le_mul h1 h1
      _ ≤ p := w038255
  have hB : p < (2 * S + 2) ^ 4 := by
    have h1 : t + 1 ≤ (2 * S + 2) * (2 * S + 2) :=
      le_trans hu2 (Nat.mul_le_mul (by omega) (by omega))
    calc p < (t + 1) * (t + 1) := w342257
      _ ≤ ((2 * S + 2) * (2 * S + 2)) * ((2 * S + 2) * (2 * S + 2)) := Nat.mul_le_mul h1 h1
      _ = (2 * S + 2) ^ 4 := by ring
  have w913415 : 10 ^ 14 ≤ S := by
    by_contra h
    replace h := not_le.1 h
    have h1 : (2 * S + 2) ^ 4 ≤ (2 * 10 ^ 14 + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : (2 * 10 ^ 14 + 2) ^ 4 < 2 ^ 200 := by norm_num
    omega
  refine ⟨hA, ?_, w913415⟩
  calc p < (2 * S + 2) ^ 4 := hB
    _ ≤ (4 * S) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 256 * S ^ 4 := by ring

theorem w788938 {p : ℝ} (hp : 1 ≤ p) {y : ℝ} (hy : 1 ≤ y) :
    3 * rexp (-(12 * π * p * y)) ≤ 18 / p ^ 3 * rexp (-(π * y)) := by
  set X := (12 * p - 1) * π * y
  have hX : p ≤ X := by
    have := Real.pi_gt_three
    have h1 : (12 * p - 1) * π ≥ p := by nlinarith
    nlinarith
  have w966046 : 0 ≤ X := by linarith
  have he : X ^ 3 / 6 ≤ rexp X := by
    have := Real.pow_div_factorial_le_exp X w966046 3
    simpa [Nat.factorial] using this
  have hp3 : p ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by linarith) hX 3
  have hsplit : rexp (-(12 * π * p * y)) = rexp (-(π * y)) * (rexp X)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  have hpos : 0 < p ^ 3 := by positivity
  have hinv : (rexp X)⁻¹ ≤ 6 / p ^ 3 := by
    rw [inv_le_comm₀ (Real.exp_pos X) (by positivity), inv_div]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
    nlinarith
  have := Real.exp_pos (-(π * y))
  calc 3 * (rexp (-(π * y)) * (rexp X)⁻¹) ≤ 3 * (rexp (-(π * y)) * (6 / p ^ 3)) := by gcongr
    _ = 18 / p ^ 3 * rexp (-(π * y)) := by ring

theorem w430644 {b : ℝ} (hb : 0 < b) :
    4 * rexp (-b) * (1 + √(π / b) / 2) ^ 2 ≤ 8 * rexp (-b) * (1 + π / (4 * b)) := by
  have hq : (√(π / b)) ^ 2 = π / b := Real.sq_sqrt (by positivity)
  have h : (1 + √(π / b) / 2) ^ 2 ≤ 2 * (1 + π / (4 * b)) := by
    have : π / (4 * b) = (√(π / b)) ^ 2 / 4 := by rw [hq]; field_simp
    rw [this]
    nlinarith [sq_nonneg (1 - √(π / b) / 2)]
  have := Real.exp_pos (-b)
  nlinarith

theorem w731103 {ι : Type*} (s : Finset ι) (m m' : ι → ℤ) {S : ℕ} (hS0 : 0 < S)
    {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : ∀ i ∈ s, (m i).natAbs ≤ N ∧ (m' i).natAbs ≤ N)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, |m i - m j| < S → |m' i - m' j| < S → i = j)
    (w965006 : ∀ i ∈ s, (S : ℝ) ^ 2 ≤ (m i : ℝ) ^ 2 + (m' i : ℝ) ^ 2) :
    ∑ i ∈ s, rexp (-β * (m i : ℝ) ^ 2) * rexp (-β * (m' i : ℝ) ^ 2) ≤
      8 * rexp (-(β * (S : ℝ) ^ 2 / 2)) * (1 + π / (4 * (β * (S : ℝ) ^ 2 / 2))) := by
  set b := β * (S : ℝ) ^ 2 / 2 with w860044
  have hb : 0 < b := by positivity
  set Q := N / S + 1
  have hQ : ∀ i ∈ s, (m i).natAbs / S < Q ∧ (m' i).natAbs / S < Q := fun i hi =>
    ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (hN i hi).1),
      Nat.lt_succ_of_le (Nat.div_le_div_right (hN i hi).2)⟩
  have w725415 := w200241 s m m' hS0 Q hQ hsep (γ := β / 2) (by positivity)
  have w685657 := w383631 hb Q
  have w220495 : ∀ i ∈ s, rexp (-β * (m i : ℝ) ^ 2) * rexp (-β * (m' i : ℝ) ^ 2) ≤
      rexp (-b) * (rexp (-(β / 2) * (m i : ℝ) ^ 2) * rexp (-(β / 2) * (m' i : ℝ) ^ 2)) := by
    intro i hi
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (w965006 i hi) hβ.le
    rw [w860044]
    nlinarith
  have w060101 : ∑ k ∈ range Q, rexp (-(β / 2) * (S : ℝ) ^ 2 * (k : ℝ) ^ 2) =
      ∑ k ∈ range Q, rexp (-b * (k : ℝ) ^ 2) := by
    refine sum_congr rfl fun k _ => ?_
    rw [w860044]
    congr 1
    ring
  have h0 : 0 ≤ ∑ k ∈ range Q, rexp (-b * (k : ℝ) ^ 2) :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  calc ∑ i ∈ s, rexp (-β * (m i : ℝ) ^ 2) * rexp (-β * (m' i : ℝ) ^ 2)
      ≤ ∑ i ∈ s, rexp (-b) *
        (rexp (-(β / 2) * (m i : ℝ) ^ 2) * rexp (-(β / 2) * (m' i : ℝ) ^ 2)) :=
        sum_le_sum w220495
    _ = rexp (-b) * ∑ i ∈ s,
        rexp (-(β / 2) * (m i : ℝ) ^ 2) * rexp (-(β / 2) * (m' i : ℝ) ^ 2) := by
        rw [mul_sum]
    _ ≤ rexp (-b) * (4 * (1 + √(π / b) / 2) ^ 2) := by
        gcongr
        refine w725415.trans ?_
        rw [w060101]
        gcongr
    _ ≤ _ := by have := w430644 hb; linarith

theorem w102247 {U A A' L lam : ℝ} (hL : 0 < L) (w308160 : 0 ≤ lam) (hA : lam ≤ A)
    (hA' : lam ≤ A') (h : U * L ≤ lam) : U ≤ L⁻¹ * √A * √A' := by
  have h1 : √lam ≤ √A := Real.sqrt_le_sqrt hA
  have h2 : √lam ≤ √A' := Real.sqrt_le_sqrt hA'
  have h3 : √lam * √lam = lam := Real.mul_self_sqrt w308160
  have h4 : U ≤ L⁻¹ * lam := by
    rw [inv_mul_eq_div, le_div_iff₀ hL]; exact h
  calc U ≤ L⁻¹ * lam := h4
    _ = L⁻¹ * (√lam * √lam) := by rw [h3]
    _ ≤ L⁻¹ * (√A * √A') := by
        gcongr
    _ = L⁻¹ * √A * √A' := by ring

theorem w773905 {p L y β r S M T J : ℝ} (hp : 10 ^ 6 ≤ p) (hL : 138 ≤ L)
    (hLp : L ≤ p) (hyL : L ^ 20 ≤ y) (hβ : β * (24 * p) = π * y) (hr0 : 0 < r)
    (w394617 : r ^ 2 = β) (hr : r ≤ 1 / 100) (hS0 : 0 < S) (w180503 : p < 256 * S ^ 4)
    (hM : M ≤ 8 * rexp (-(β * S ^ 2 / 2)) * (1 + π / (4 * (β * S ^ 2 / 2))))
    (w404670 : 0 ≤ T) (w337249 : T * p ^ 2 ≤ 1 / 1000) (w513829 : r⁻¹ / 96 ≤ J) :
    (M + 3 * p * T) * L ≤ J / 9 := by
  have w814361 : 0 < β := by rw [← w394617]; positivity
  set b := β * S ^ 2 / 2 with w860044
  have hb : 0 < b := by positivity
  have w495684 : M ≤ 16 / b := by
    have e1 : rexp (-b) * b ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos b)]
      linarith [Real.add_one_le_exp b]
    have e2 : rexp (-b) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have w694113 : 8 * rexp (-b) * (1 + π / (4 * b)) * b = 8 * (rexp (-b) * b) + 2 * π * rexp (-b) := by
      field_simp
      ring
    rw [le_div_iff₀ hb]
    have := Real.pi_le_four
    have := Real.exp_pos (-b)
    nlinarith
  have hy0 : 0 ≤ y := le_trans (by positivity) hyL
  have w236181 : y / 2100 ≤ β * S ^ 4 := by
    have hp0 : 0 < 24 * p := by positivity
    have h1 : y / 2100 * (24 * p) ≤ β * S ^ 4 * (24 * p) := by
      rw [show β * S ^ 4 * (24 * p) = S ^ 4 * (β * (24 * p)) by ring, hβ]
      nlinarith [Real.pi_gt_three, mul_nonneg hy0 (pow_nonneg hS0.le 4)]
    exact le_of_mul_le_mul_right h1 hp0
  have w762681 : (10 : ℝ) ^ 38 ≤ L ^ 18 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 18)
  have hrS : 55296 * L ≤ r * S ^ 2 := by
    by_contra h
    replace h := not_le.1 h
    have h1 : (r * S ^ 2) ^ 2 < (55296 * L) ^ 2 := by
      have : 0 ≤ r * S ^ 2 := by positivity
      nlinarith
    have h2 : (r * S ^ 2) ^ 2 = β * S ^ 4 := by rw [← w394617]; ring
    have h3 : L ^ 20 = L ^ 18 * L ^ 2 := by ring
    nlinarith [sq_nonneg L]
  have w889340 : 100 ≤ r⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hr0]; norm_num; linarith
  have hJ1 : 1 ≤ J := by linarith
  have hML : M * L ≤ J / 18 := by
    have w751357 : b = r ^ 2 * S ^ 2 / 2 := by rw [w860044, w394617]
    have key : 16 * L * (1728 * r) ≤ 1 * b := by
      rw [w751357]; nlinarith [mul_le_mul_of_nonneg_left hrS hr0.le]
    have h1 : 16 * L / b ≤ 1 / (1728 * r) := by
      rw [div_le_div_iff₀ hb (by positivity)]; exact key
    have h2 : 1 / (1728 * r) = r⁻¹ / 1728 := by field_simp
    have w262360 : 0 ≤ L := by linarith
    calc M * L ≤ 16 / b * L := mul_le_mul_of_nonneg_right w495684 w262360
      _ = 16 * L / b := by ring
      _ ≤ J / 18 := by linarith
  have w762939 : 3 * p * T * L ≤ J / 18 := by
    have : 3 * p * T * L ≤ 3 * (T * p ^ 2) := by
      have hp0 : 0 ≤ 3 * p * T := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hLp hp0]
    linarith
  nlinarith

theorem w299460 {p L y β S M T : ℝ} (hp : 10 ^ 6 ≤ p) (w831488 : 1 ≤ L) (hLp : L ≤ p)
    (hβ : β * (24 * p) = π * y) (w814361 : 1 / 10 ^ 4 < β) (hS : 10 ^ 14 ≤ S)
    (w180503 : p < 256 * S ^ 4)
    (hM : M ≤ 8 * rexp (-(β * S ^ 2 / 2)) * (1 + π / (4 * (β * S ^ 2 / 2))))
    (w404670 : 0 ≤ T) (hT : T ≤ 18 / p ^ 3 * rexp (-(π * y))) :
    (M + 3 * p * T) * L ≤ (rexp (-(2209 * β)) / 2) ^ 2 ∧ T ≤ rexp (-(2209 * β)) / 2 := by
  have w869705 : 0 < β := lt_trans (by norm_num) w814361
  have hS2 : (10 : ℝ) ^ 28 ≤ S ^ 2 := by
    calc (10 : ℝ) ^ 28 = ((10 : ℝ) ^ 14) ^ 2 := by norm_num
      _ ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hS 2
  set b := β * S ^ 2 / 2 with w860044
  set X := β * S ^ 2 / 4 with w836095
  have w817308 : b = X + X := by rw [w860044, w836095]; ring
  have hX : 4418 * β ≤ X := by rw [w836095]; nlinarith
  have hb1 : 1 ≤ b := by rw [w860044]; nlinarith
  have w495684 : M ≤ 16 * rexp (-b) := by
    have h1 : π / (4 * b) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.pi_le_four]
    have := Real.exp_pos (-b)
    nlinarith
  have hX1 : S ^ 2 / 40000 ≤ X := by rw [w836095]; nlinarith
  have w510037 : 128 * L ≤ rexp X := by
    have h1 := Real.pow_div_factorial_le_exp X (by positivity) 3
    simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.mul_one] at h1
    have h2 : (S ^ 2 / 40000) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) hX1 3
    have h3 : 128 * L ≤ 32768 * (S ^ 2) ^ 2 := by nlinarith
    have h4 : 32768 * (S ^ 2) ^ 2 ≤ (S ^ 2 / 40000) ^ 3 / 6 := by
      have : 0 ≤ (S ^ 2) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hS2 this]
    norm_num at h1
    linarith
  set E := rexp (-(4418 * β))
  set F := rexp (-(π * y))
  have hFE : F ≤ E := by
    apply Real.exp_le_exp.2
    nlinarith
  have w238992 : (rexp (-(2209 * β)) / 2) ^ 2 = E / 4 := by
    have : rexp (-(2209 * β)) ^ 2 = E := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [div_pow, this]; norm_num
  have w054331 : rexp (-b) ≤ E * (rexp X)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  have w076856 : 0 < E := Real.exp_pos _
  have w898405 : L * (rexp X)⁻¹ ≤ 1 / 128 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos X)]; linarith
  have hML : M * L ≤ E / 8 := by
    have w262360 : 0 ≤ L := by linarith
    calc M * L ≤ 16 * rexp (-b) * L := mul_le_mul_of_nonneg_right w495684 w262360
      _ ≤ 16 * (E * (rexp X)⁻¹) * L := by gcongr
      _ = 16 * E * (L * (rexp X)⁻¹) := by ring
      _ ≤ 16 * E * (1 / 128) := by gcongr
      _ = E / 8 := by ring
  have hp0 : 0 < p := by linarith
  have w337249 : T * p ^ 3 ≤ 18 * F := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hT; exact hT
  have w762939 : 3 * p * T * L ≤ E / 8 := by
    have h1 : 3 * p * T * L ≤ 3 * (T * p ^ 2) := by
      have : 0 ≤ 3 * p * T := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hLp this]
    have h2 : T * p ^ 2 ≤ 18 * F / 10 ^ 6 := by
      rw [le_div_iff₀ (by norm_num)]
      have : 0 ≤ T * p ^ 2 := by positivity
      calc T * p ^ 2 * 10 ^ 6 ≤ T * p ^ 2 * p := mul_le_mul_of_nonneg_left hp this
        _ = T * p ^ 3 := by ring
        _ ≤ 18 * F := w337249
    have := Real.exp_pos (-(π * y))
    linarith
  constructor
  · rw [w238992, show (M + 3 * p * T) * L = M * L + 3 * p * T * L by ring]
    linarith
  · have h1 : T ≤ F / 2 := by
      have h3 : 18 / p ^ 3 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 6) hp 3
        norm_num at h4
        linarith
      calc T ≤ 18 / p ^ 3 * F := hT
        _ ≤ 1 / 2 * F := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = F / 2 := by ring
    have h2 : F ≤ rexp (-(2209 * β)) := by
      apply Real.exp_le_exp.2; nlinarith
    linarith

theorem w831862 {p T F : ℝ} (hp : 10 ^ 6 ≤ p) (w203289 : F ≤ 1) (w404670 : 0 ≤ T)
    (hT : T ≤ 18 / p ^ 3 * F) : T * p ^ 2 ≤ 1 / 1000 ∧ T ≤ 1 / 100 := by
  have hp0 : 0 < p := by linarith
  have h1 : T * p ^ 3 ≤ 18 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hT
    nlinarith
  have h2 : T * p ^ 2 * 10 ^ 6 ≤ 18 := by
    calc T * p ^ 2 * 10 ^ 6 ≤ T * p ^ 2 * p := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = T * p ^ 3 := by ring
      _ ≤ 18 := h1
  have hp2 : 1 ≤ p ^ 2 := by nlinarith
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left hp2 w404670]

end w387988.w652107
