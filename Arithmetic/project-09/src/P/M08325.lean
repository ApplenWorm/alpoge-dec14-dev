import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194

variable {n : ℕ}

private lemma w584610 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma w014240 (ξ : v506607 n) (j : Fin n) : ‖ξ j‖ ≤ 1 + w142498 ξ := by
  have h : ‖ξ j‖ ^ 2 ≤ w142498 ξ :=
    Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [sq_nonneg (‖ξ j‖ - 1)]

private lemma w644810 (P : MvPolynomial (Fin n) ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ξ : v506607 n, ‖MvPolynomial.eval ξ P‖ ≤ c * (1 + w142498 ξ) ^ P.totalDegree := by
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h1 : 1 ≤ 1 + w142498 ξ := le_add_of_nonneg_right (w584610 ξ)
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ ≤ ∏ i ∈ d.support, (1 + w142498 ξ) ^ d i :=
        by
          gcongr with i
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (w014240 ξ i) _
    _ = (1 + w142498 ξ) ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + w142498 ξ) ^ P.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)

private lemma w363209 (c : ℂ) (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : v506607 n × ℂ) :
    w021680 (c • S) p = c * w021680 S p := by
  have : c • S = Polynomial.C (MvPolynomial.C c) * S := by
    ext1 d
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
  rw [this, w021680, w021680, Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C]

private lemma w779564 {k : ℕ} (c : Fin k → ℂ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ))
    (p : v506607 n × ℂ) : w021680 (∑ i, c i • S i) p = ∑ i, c i * w021680 (S i) p := by
  rw [w021680, Polynomial.eval₂_finsetSum]
  exact Finset.sum_congr rfl fun i _ => w363209 (c i) (S i) p

private lemma w078224 (Z : v748001 n) {N e : ℕ}
    {X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)} (hX : X 0 = Polynomial.C (Z.w739387 ^ e))
    {p : v506607 n × ℂ} (hp : p ∈ Z.w715738) : 1 ≤ w142498 (Z.v455516 X e p) := by
  have h0 : Z.v455516 X e p 0 = 1 := by
    rw [v748001.v455516, hX, w021680, Polynomial.eval₂_C, map_pow]
    exact div_self (pow_ne_zero _ hp.2)
  have := Finset.single_le_sum (f := fun i => ‖Z.v455516 X e p i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ 0)
  simpa [w142498, h0] using this

theorem w994793 : w174680 := by
  intro w346001 w694869 w765761 n N e b Z X w a A hn ha w966046 hw w500811 C
  obtain ⟨a₀, ha₀⟩ := w346001 n Z w hn hw
  obtain ⟨τ, hτ, w000881⟩ := ha₀ C
  obtain ⟨e₀, he₀⟩ := w765761 n Z
  obtain ⟨E, E', hE⟩ := w694869 n N e a₀ Z X w966046
  obtain ⟨c, -, hc⟩ := w644810 (Z.w739387 ^ e₀)
  set D := (Z.w739387 ^ e₀).totalDegree
  refine ⟨τ, hτ, E' + 2 * D, ?_⟩
  filter_upwards [w000881] with m hm
  obtain ⟨k, h, hk, hh, hind⟩ := hm
  set j := ⌈(m : ℝ) * (a + τ)⌉₊
  have key : ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) ℂ), S.natDegree < Z.eqn.natDegree ∧
      (∀ p ∈ Z.w715738, w021680 S p =
        MvPolynomial.eval p.1 Z.w739387 ^ e₀ * (MvPolynomial.eval p.1 Z.w739387 ^ E * h i p)) ∧
      ∃ B : ℝ, ∀ p ∈ Z.w715738, ‖w021680 S p‖ ^ 2 * w142498 (Z.v455516 X e p) ^ (b * m) ≤
        B * (1 + w142498 p.1) ^ (j + (E' + 2 * D)) := by
    intro i
    obtain ⟨w938110, hsq⟩ := hh i
    obtain ⟨B, hB⟩ := hE (h i) (fun p => m * w p + τ * m * Real.log (1 + w142498 p.1)) (b * m) j
      (m * A) w938110 hsq (fun p hp => by
        have hL : 0 ≤ Real.log (1 + w142498 p.1) := Real.log_nonneg (by linarith [w584610 p.1])
        have h1 := mul_le_mul_of_nonneg_left (w500811 p hp) (Nat.cast_nonneg (α := ℝ) m)
        have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil ((m : ℝ) * (a + τ))) hL
        push_cast
        nlinarith [h1, h2])
    have hDE : Z.w149247 fun p => MvPolynomial.eval p.1 Z.w739387 ^ E * h i p := by
      intro U t ht
      exact (((AnalyticOnNhd.eval_mvPolynomial Z.w739387).differentiableOn.mono (subset_univ U)).pow
        E).mul (w938110 U t ht)
    obtain ⟨S, w911580, hS⟩ := he₀ _ hDE ⟨max B 0 + 1, j + E', fun p hp => by
      have hR : 1 ≤ w142498 (Z.v455516 X e p) ^ (b * m) := one_le_pow₀ (w078224 Z w966046 hp)
      have hP : 1 ≤ (1 + w142498 p.1) ^ (j + E') :=
        one_le_pow₀ (le_add_of_nonneg_right (w584610 p.1))
      have w790301 := hB p hp
      set x := ‖MvPolynomial.eval p.1 Z.w739387 ^ E * h i p‖
      have hx : x ^ 2 ≤ max B 0 * (1 + w142498 p.1) ^ (j + E') := by
        calc x ^ 2 ≤ x ^ 2 * w142498 (Z.v455516 X e p) ^ (b * m) := le_mul_of_one_le_right (sq_nonneg _) hR
          _ ≤ B * (1 + w142498 p.1) ^ (j + E') := w790301
          _ ≤ max B 0 * (1 + w142498 p.1) ^ (j + E') :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      nlinarith [sq_nonneg (x - 1)]⟩
    refine ⟨S, w911580, hS, c ^ 2 * max B 0, fun p hp => ?_⟩
    have w790301 := hB p hp
    have hcp := hc p.1
    rw [map_pow] at hcp
    have hR : 0 ≤ w142498 (Z.v455516 X e p) ^ (b * m) := pow_nonneg (w584610 _) _
    have hQ : 0 ≤ (1 + w142498 p.1) := by linarith [w584610 p.1]
    rw [hS p hp, norm_mul, mul_pow, mul_assoc]
    calc ‖MvPolynomial.eval p.1 Z.w739387 ^ e₀‖ ^ 2 *
          (‖MvPolynomial.eval p.1 Z.w739387 ^ E * h i p‖ ^ 2 * w142498 (Z.v455516 X e p) ^ (b * m))
        ≤ (c * (1 + w142498 p.1) ^ D) ^ 2 * (max B 0 * (1 + w142498 p.1) ^ (j + E')) := by
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcp 2)
            (w790301.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (by positivity) (by positivity)
      _ = c ^ 2 * max B 0 * (1 + w142498 p.1) ^ (j + (E' + 2 * D)) := by ring
  choose S w911580 w222962 w310347 using key
  refine ⟨k, S, hk, ?_, fun i => ⟨w911580 i, w310347 i⟩⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have w579418 : ∀ p ∈ Z.w715738, ∑ i, g i * h i p = 0 := by
    intro p hp
    have h0 := congrArg (fun T => w021680 T p) hg
    simp only [w779564] at h0
    have hz : w021680 (0 : Polynomial (MvPolynomial (Fin n) ℂ)) p = 0 := by
      simp [w021680]
    rw [hz] at h0
    have hΔ : MvPolynomial.eval p.1 Z.w739387 ^ e₀ * MvPolynomial.eval p.1 Z.w739387 ^ E ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp.2) (pow_ne_zero _ hp.2)
    have : MvPolynomial.eval p.1 Z.w739387 ^ e₀ * MvPolynomial.eval p.1 Z.w739387 ^ E *
        ∑ i, g i * h i p = 0 := by
      rw [Finset.mul_sum, ← h0]
      exact Finset.sum_congr rfl fun i _ => by rw [w222962 i p hp]; ring
    exact (mul_eq_zero.mp this).resolve_left hΔ
  intro i
  exact congrFun (hind g w579418) i

end w439130.w772194
