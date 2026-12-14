import P.M75211

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module w439130.v896959 w439130.w906888
open scoped nonZeroDivisors

section w262670
variable {F : Type} [Field F] [NumberField F]

private theorem w881864 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem w034405 {x : 𝓞 F} (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ w168457 x := by
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 (by exact_mod_cast hx)
  exact Real.log_le_log hpos ((w881864 w _).trans (le_max_right _ _))

private theorem w967687 {x : 𝓞 F} (hx : x ≠ 0) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, Real.log (w (x : F)) ≤ L) : w168457 x ≤ L := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have hpos : 0 < InfinitePlace.mk φ (x : F) := InfinitePlace.pos_iff.2 hx'
    have h2 := (Real.log_le_iff_le_exp hpos).1 (h (InfinitePlace.mk φ))
    simpa using h2
  unfold w168457
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) (max_le (Real.one_le_exp hL) h1)
    _ = L := Real.log_exp L

private theorem w215157 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  rw [h1]
  push_cast
  rfl

private theorem w964925 {x : 𝓞 F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [w215157, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

end w262670

theorem w547660 (hB : w890842) (hC : w495716) (hL : w226634) : w825341 := by
  classical
  intro F _ _ r hr y hy
  obtain ⟨-, w989617, -, -, -⟩ := hC F
  obtain ⟨w671926, w010422, -, -, w977230⟩ := hL F y y hy hy
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hμ0 : 0 < w640820 F := by linarith
  have hℓ : w422681 F = Real.log 3 + Real.log (w640820 F) := by
    unfold w422681
    rw [Real.log_mul (by norm_num) hμ0.ne']
  have w196687 : 0 ≤ Real.log (w640820 F) := Real.log_nonneg (by linarith)
  have w317100 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have w122429 : 0 ≤ w422681 F := by linarith
  set A := w370835 y with hA
  set g : InfinitePlace F → ℝ := fun w => (Real.log (w (y : F)) - A) / r with hg
  have w840286 : ∀ w, (r : ℝ) * g w = Real.log (w (y : F)) - A := fun w => by
    simp only [hg]
    field_simp
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e : ∀ w : InfinitePlace F,
        (w.mult : ℝ) * g w = ((w.mult : ℝ) * Real.log (w (y : F)) - (w.mult : ℝ) * A) / r := by
      intro w
      simp only [hg]
      ring
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun w _ => e w, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul,
      w964925 hy, w977230, hm, sub_self, zero_div]
  have w728137 : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult = 1 := by
    rw [← Real.exp_zero, ← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.exp_nat_mul]
  obtain ⟨b, hb1, hb⟩ := hB F 1 (fun w => Real.exp (g w)) one_ne_zero (fun w => Real.exp_pos _)
    (by rw [w728137, FractionalIdeal.absNorm_one]; simp)
  obtain ⟨β, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb1
  change ∀ w : InfinitePlace F, w640820 F * Real.exp (g w) ≤ w (β : F) ∧
    w (β : F) ≤ 3 * w640820 F * Real.exp (g w) at hb
  have w579066 : InfinitePlace F := Classical.arbitrary _
  have w869157 : ∀ w : InfinitePlace F, 0 < w (β : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hb w).1
  have hβ' : (β : F) ≠ 0 := fun h => by simpa [h] using w869157 w579066
  have w557776 : ∀ w : InfinitePlace F, Real.log (w640820 F) + g w ≤ Real.log (w (β : F)) ∧
      Real.log (w (β : F)) ≤ w422681 F + g w := by
    intro w
    constructor
    · rw [← Real.log_exp (g w), ← Real.log_mul hμ0.ne' (Real.exp_pos _).ne']
      exact Real.log_le_log (by positivity) (hb w).1
    · rw [← Real.log_exp (g w), w422681, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      exact Real.log_le_log (w869157 w) (hb w).2
  have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (3 * w640820 F) ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton]
    have e : ((|Algebra.norm ℚ (β : F)| : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (β : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm]
    rw [e]
    calc ∏ w : InfinitePlace F, w (β : F) ^ w.mult
        ≤ ∏ w : InfinitePlace F, (3 * w640820 F * Real.exp (g w)) ^ w.mult :=
by
          gcongr with w
          exact (hb w).2
      _ = ∏ w : InfinitePlace F, (3 * w640820 F) ^ w.mult := by
          rw [← mul_one (∏ w : InfinitePlace F, (3 * w640820 F) ^ w.mult), ← w728137,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [mul_pow]
  have hI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact hβ'
  obtain ⟨s, hs1, hs⟩ := hB F _ (fun _ => 3 * w640820 F) hI (fun _ => by positivity) hnorm
  obtain ⟨ζ, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hs1
  have w082500 : ζ • (β : F) = ((ζ * β : 𝓞 F) : F) := by
    rw [Algebra.smul_def]
    push_cast
    rfl
  rw [w082500] at hs
  have hws : ∀ w : InfinitePlace F, 0 < w ((ζ * β : 𝓞 F) : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hs w).1
  have hs0 : ζ * β ≠ 0 := fun h => by simpa [h] using hws w579066
  have w396909 : ζ ≠ 0 := left_ne_zero_of_mul hs0
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast w396909
  have w931515 : ∀ w : InfinitePlace F, Real.log (w ((ζ * β : 𝓞 F) : F)) ≤ 2 * w422681 F := by
    intro w
    have h := Real.log_le_log (hws w) (hs w).2
    rw [Real.log_mul (by positivity) (by positivity)] at h
    have hc : w422681 F = Real.log (3 * w640820 F) := rfl
    linarith
  refine ⟨β, ζ, ζ * β, rfl, hs0, w967687 hs0 (by linarith) w931515, ?_, ?_⟩
  ·
    have w814361 : β ≠ 0 := by exact_mod_cast hβ'
    have w262360 : 0 ≤ w422681 F + (w168457 y - A) / r := add_nonneg w122429 (div_nonneg (by linarith) hr'.le)
    have h := w967687 w814361 w262360 fun w => by
      have h1 : g w ≤ (w168457 y - A) / r := by
        simp only [hg]
        exact div_le_div_of_nonneg_right (by linarith [w034405 hy w]) hr'.le
      linarith [(w557776 w).2]
    have h2 := mul_le_mul_of_nonneg_left h hr'.le
    rw [mul_add, mul_div_cancel₀ _ hr'.ne'] at h2
    linarith
  ·
    have w493138 : y * ζ ^ r ≠ 0 := mul_ne_zero hy (pow_ne_zero _ w396909)
    refine w967687 w493138 (by positivity) fun w => ?_
    have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have w232765 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : Real.log (w ((y * ζ ^ r : 𝓞 F) : F)) = Real.log (w (y : F)) + r * Real.log (w (ζ : F)) := by
      push_cast
      rw [map_mul, map_pow, Real.log_mul hwy.ne' (pow_pos w232765 r).ne', Real.log_pow]
    have e2 : Real.log (w ((ζ * β : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (β : F)) := by
      push_cast
      rw [map_mul, Real.log_mul w232765.ne' (w869157 w).ne']
    have w045549 : Real.log (w (ζ : F)) ≤ 2 * w422681 F - Real.log (w640820 F) - g w := by
      linarith [w931515 w, (w557776 w).1]
    have h3 := mul_le_mul_of_nonneg_left w045549 hr'.le
    rw [mul_sub, mul_sub, w840286 w] at h3
    rw [e1]
    nlinarith [mul_nonneg hr'.le w196687]

end w439130.w906888.w042895.v999155
