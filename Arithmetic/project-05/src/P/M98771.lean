module
public import P.M96904

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial Filter Topology

private def w841725 (f : ℤ[X]) (k d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * w576438 f (d ^ k) / (d : ℝ) ^ k

private lemma w025777 (f : ℤ[X]) (n : ℕ) : w576438 f n ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

private lemma w198224 (f : ℤ[X]) (n : ℕ) : w387988.w345138.w829017 f n = w576438 f n := rfl

private lemma w909905 (f : ℤ[X]) (k : ℕ) : w841725 f k 0 = 0 := by
  simp [w841725]

private lemma w724885 (f : ℤ[X]) (k : ℕ) : w841725 f k 1 = 1 := by
  simp [w841725, w576438]

private lemma w238358 (hM : w146379) (f : ℤ[X]) (k : ℕ) {m n : ℕ} (h : m.Coprime n) :
    w841725 f k (m * n) = w841725 f k m * w841725 f k n := by
  have hμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
  have hρ : w576438 f ((m * n) ^ k) = w576438 f (m ^ k) * w576438 f (n ^ k) := by
    rw [mul_pow]; exact hM f _ _ (Nat.Coprime.pow k k h)
  rw [w841725, w841725, w841725, hμ, hρ]
  push_cast
  ring

private lemma w616316 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, w841725 f k (p ^ e) = 1 - (w576438 f (p ^ k) : ℝ) / (p : ℝ) ^ k := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, w841725, w576438, ArithmeticFunction.moebius_apply_prime hp]
    ring
  · intro e he
    have w441559 : 2 ≤ e := by simp at he; omega
    have he1 : e ≠ 1 := by omega
    rw [w841725, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp [he1]

private lemma w026645 {f : ℤ[X]} (hf : (f.map (Int.castRingHom ℚ)).Separable) : f ≠ 0 := by
  rintro rfl
  exact Polynomial.not_separable_zero (by simpa using hf)

private lemma w356471 (f : ℤ[X]) {k : ℕ} (hk : k ≠ 0) (hf : f ≠ 0) (h0 : f.natDegree = 0) {d : ℕ}
    (hd : (f.coeff 0).natAbs < d) : w841725 f k d = 0 := by
  have w000881 : ∀ x : ℤ, f.eval x = f.coeff 0 := fun x => by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
    simp
  have hc : f.coeff 0 ≠ 0 := by
    intro hc
    exact hf (by rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero])
  have hρ : w576438 f (d ^ k) = 0 := by
    simp only [w576438, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    rw [w000881, Int.natCast_dvd] at hx
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hx
    have h2 := Nat.le_self_pow hk d
    omega
  simp [w841725, hρ]

private lemma w526545 (hR : w469114) (hO : w061265) {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) (w795580 : 1 ≤ f.natDegree) {k : ℕ} (hk : 2 ≤ k) :
    ∃ K : ℝ, ∀ d : ℕ, ‖w841725 f k d‖ ≤ K * (d : ℝ) ^ ((1 / 2 : ℝ) - 2) := by
  obtain ⟨C, hC⟩ := hR f k hf w795580 (by omega)
  obtain ⟨C', hC'⟩ := hO f.natDegree (1 / 2) (by norm_num)
  have w320015 : 1 ≤ C' := by simpa using hC' 1 le_rfl
  have w975611 : 0 ≤ C' := by linarith
  refine ⟨C * C', fun d => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [w909905, norm_zero]
    positivity
  by_cases hsq : Squarefree d
  · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hρ : (w576438 f (d ^ k)  : ℝ) ≤ C * C' * (d : ℝ) ^ (1 / 2 : ℝ) := by
      calc (w576438 f (d ^ k) :   ℝ) ≤ C * (f.natDegree : ℝ) ^ d.primeFactors.card := by
            exact_mod_cast hC d hsq
        _ ≤ C * (C' * (d : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hC' d hd) (Nat.cast_nonneg _)
        _ = C * C' * (d : ℝ) ^ (1 / 2 : ℝ) := by ring
    have w462571 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hd) hk
    have hsplit : (d : ℝ) ^ ((1 / 2 : ℝ) - 2) = (d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2 := by
      rw [Real.rpow_sub hd', Real.rpow_two]
    rw [hsplit, Real.norm_eq_abs, w841725, abs_div, abs_mul, Nat.abs_cast, abs_pow, Nat.abs_cast]
    calc |(ArithmeticFunction.moebius d : ℝ)| * w576438 f (d ^ k) / (d : ℝ) ^ k
        ≤ 1 * (C * C' * (d : ℝ) ^ (1 / 2 : ℝ)) / (d : ℝ) ^ k := by
          gcongr
      _ ≤ C * C' * ((d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2) := by
          rw [one_mul, mul_div_assoc]
          gcongr
  · have hμ : ArithmeticFunction.moebius d = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    simp only [w841725, hμ, Int.cast_zero, zero_mul, zero_div, norm_zero]
    positivity

private lemma w145477 (hR : w469114) (hO : w061265) {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun d => ‖w841725 f k d‖) := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | w795580
  · refine summable_of_ne_finset_zero (s := Finset.range ((f.coeff 0).natAbs + 1)) fun d hd => ?_
    rw [w356471 f (by omega) (w026645 hf) h0 (by simp at hd; omega), norm_zero]
  · obtain ⟨K, hK⟩ := w526545 hR hO hf w795580 hk
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hK
      ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left K)

private lemma w536951 (f : ℤ[X]) (k z : ℕ) :
    w387988.w345138.w704274 f k z = ∏ p ∈ Nat.primesBelow (z + 1), ∑' e : ℕ, w841725 f k (p ^ e) := by
  unfold w387988.w345138.w704274 Nat.primesBelow
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [w616316 f k (Finset.mem_filter.mp hp).2, w387988.w345138.w269813, w198224]

private lemma w324371 (f : ℤ[X]) (k p : ℕ) :
    0 ≤ w387988.w345138.w269813 f k p ∧ w387988.w345138.w269813 f k p ≤ 1 := by
  rw [w387988.w345138.w269813, w198224]
  have h : (w576438 f (p ^ k) : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast w025777 f (p ^ k)
  constructor
  · rw [sub_nonneg]; exact div_le_one_of_le₀ h (by positivity)
  · have : 0 ≤ (w576438 f (p ^ k) : ℝ) / (p : ℝ) ^ k := by positivity
    linarith

private lemma w720904 (f : ℤ[X]) (k : ℕ) : Antitone (w387988.w345138.w704274 f k) := by
  intro y z hyz
  unfold w387988.w345138.w704274
  have hsub : (Finset.range (y + 1)).filter Nat.Prime ⊆ (Finset.range (z + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega))
  rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun p _ => (w324371 f k p).1)
    (Finset.prod_le_one₀ (fun p _ => (w324371 f k p).1) fun p _ => (w324371 f k p).2)

theorem w432225 (hM : w146379) (hR : w469114) (hO : w061265) : w488559 := by
  intro f hf k hk
  have hfd : w651094 f k = ∑' d : ℕ, w841725 f k d := rfl
  have hlim : Tendsto (w387988.w345138.w704274 f k) atTop (𝓝 (w651094 f k)) := by
    rw [hfd]
    have h := (EulerProduct.eulerProduct (w724885 f k) (fun h => w238358 hM f k h)
      (w145477 hR hO hf hk) (w909905 f k)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, ← w536951] using h
  have hinf := tendsto_atTop_ciInf (w720904 f k)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact Finset.prod_nonneg fun p _ => (w324371 f k p).1⟩
  exact tendsto_nhds_unique hlim hinf

end w439130.w859866
