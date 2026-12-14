import P.M42504
import P.M51874
import P.M62111
import P.M10020
import P.M24989
import P.M35917
import P.M91635
import P.M82907

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module w439130.w906888
open scoped nonZeroDivisors

namespace w668278

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem w190736 {a b : 𝓞 F} (hb : b ≠ 0) : Ideal.span {a, b} ≠ ⊥ := by
  rw [Ne, Ideal.span_eq_bot]
  push Not
  exact ⟨b, by simp, hb⟩

theorem w308159 {a b : 𝓞 F} (hb : b ≠ 0) :
    (0 : ℝ) < Ideal.absNorm (Ideal.span {a, b}) := by
  have h := w190736 (a := a) hb
  rw [Ne, ← Ideal.absNorm_eq_zero_iff] at h
  exact_mod_cast Nat.pos_of_ne_zero h

theorem w735100 {a b : 𝓞 F} (hb : b ≠ 0) :
    (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.2 (w190736 hb)

theorem w612621 (a b : 𝓞 F) :
    ((FractionalIdeal.absNorm ((Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) : ℚ) : ℝ) =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  rfl

theorem w188148 (hP : w439130.w000119.w730886) {a b : 𝓞 F} (hb : b ≠ 0) :
    ∏ w : InfinitePlace F, Real.exp (w351061.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  have key := hP F a b hb
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      (w351061.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) =
      -Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    linarith
  calc ∏ w : InfinitePlace F, Real.exp (w351061.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult
      = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) *
          (w351061.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
        Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
    _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) *
          (w351061.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
              (Real.exp_sum _ _).symm
    _ = _ := by rw [hsum, Real.exp_neg, Real.exp_log (w308159 hb)]

theorem w673492 {a b : 𝓞 F} (hb : b ≠ 0) {u : F}
    (hu : u ∈ (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
    (∃ a₁ : 𝓞 F, (a₁ : F) = u * a) ∧ ∃ b₁ : 𝓞 F, (b₁ : F) = u * b := by
  rw [FractionalIdeal.mem_inv_iff (w735100 hb)] at hu
  have ha := hu (a : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, Ideal.subset_span (by simp), rfl⟩)
  have hb' := hu (b : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, Ideal.subset_span (by simp), rfl⟩)
  obtain ⟨a₁, ha₁⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  obtain ⟨b₁, hb₁⟩ := (FractionalIdeal.mem_one_iff _).1 hb'
  exact ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩

end w668278

open w668278 in
theorem w940410 (hB : w890842) (hP : w439130.w000119.w730886) (hC : w495716) :
    w668278 := by
  intro F _ _ a b hb
  have hμ : 0 < w640820 F := by linarith [(hC F).2.1]
  have hM : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 (by exact_mod_cast hb))
  obtain ⟨u, hu, hw⟩ := hB F _ (fun w =>
      Real.exp (w351061.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))))
    (inv_ne_zero (w735100 hb)) (fun w => Real.exp_pos _)
    (by rw [w612621, w188148 hP hb])
  obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := w673492 hb hu
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos hμ (Real.exp_pos _)))
  have w605153 : b₁ ≠ 0 := by
    intro h0
    have : (b₁ : F) = 0 := by rw [h0]; rfl
    rw [hb₁] at this
    exact mul_ne_zero hu0 (by exact_mod_cast hb) this
  have hmax : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (b₁ : F)) =
      w u * max (w (a : F)) (w (b : F)) := by
    intro w
    rw [ha₁, hb₁, map_mul, map_mul, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have w269974 : ∀ w : InfinitePlace F, Real.exp
      (w351061.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) *
      max (w (a : F)) (w (b : F)) = Real.exp (w351061.ht ((a : F) / b)) := by
    intro w
    rw [Real.exp_sub, Real.exp_log (hM w), div_mul_cancel₀ _ (hM w).ne']
  have hbounds : ∀ w : InfinitePlace F,
      w640820 F * Real.exp (w351061.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * w640820 F * Real.exp (w351061.ht ((a : F) / b)) := by
    intro w
    rw [hmax w, ← w269974 w, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hM w).le,
        mul_le_mul_of_nonneg_right (hw w).2 (hM w).le⟩
  have w157548 : (a₁ : F) / b₁ = (a : F) / b := by
    rw [ha₁, hb₁, mul_div_mul_left _ _ hu0]
  refine ⟨a₁, b₁, w605153, ?_, hbounds, ?_⟩
  · exact_mod_cast (show (a₁ : F) * b = b₁ * a by rw [ha₁, hb₁]; ring)
  · have key := hP F a₁ b₁ w605153
    rw [w157548] at key
    have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        w422681 F + w351061.ht ((a : F) / b) := by
      intro w
      have hpos : 0 < w640820 F * Real.exp (w351061.ht ((a : F) / b)) :=
          mul_pos hμ (Real.exp_pos _)
      calc Real.log (max (w (a₁ : F)) (w (b₁ : F)))
          ≤ Real.log (3 * w640820 F * Real.exp (w351061.ht ((a : F) / b))) :=
            Real.log_le_log (lt_of_lt_of_le hpos (hbounds w).1) (hbounds w).2
        _ = w422681 F + w351061.ht ((a : F) / b) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, w422681]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        finrank ℚ F * (w422681 F + w351061.ht ((a : F) / b)) := by
      rw [← hm, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (Nat.cast_nonneg _)
    nlinarith

end w439130.w906888.w042895.v999155

end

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
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) =
        Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [w215157, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

end w262670

theorem w547660 (hB : w890842) (hC : w495716) (hL : w226634) :
    w825341 := by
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
    rw [Finset.sum_congr rfl fun w _ => e w, ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.sum_mul,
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
    have e1 : Real.log (w ((y * ζ ^ r : 𝓞 F) : F)) =
        Real.log (w (y : F)) + r * Real.log (w (ζ : F)) := by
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

end

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module w439130.v896959 w439130.w906888

private lemma w546980 {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have w423175 : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have w807921 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

private lemma w668972 {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have w463900 : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤
      ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (w546980 (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have w911673 : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

theorem w645464 (hC : w495716) (hL : w226634) : w564528 := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH w638113 R
  obtain ⟨hD, hμ, w726492, hΛ, w549564⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ w422681 F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have w262360 : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have w257914 : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have w243070 : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤
      w717789 F * (2 + Real.log ((q : ℝ) + 1)) := by
    have w110546 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have w495113 : 1 + Real.log (finrank ℚ F) ≤ w717789 F := by
      unfold w717789
      linarith
    exact (w549564 q).trans (mul_le_mul_of_nonneg_right w495113 (by linarith))
  have hE := w668972 hr hH hΛ w726492 w243070
  have ho : w202772 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + w717789 F) := rfl
  rw [← ho] at hE
  have w824471 : 0 ≤ (q : ℝ) * w422681 F := mul_nonneg hq hℓ
  have w570431 : 0 ≤ (r : ℝ) * w422681 F := mul_nonneg (by linarith) hℓ
  have w551351 : 0 ≤ (r : ℝ) ^ 4 * w422681 F := mul_nonneg (by positivity) hℓ
  have w017274 : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq w262360
  have w116903 : 0 ≤ w202772 q r F H := by linarith
  have w767044 : 0 ≤ h := w116903.trans w638113
  have w348626 : 0 ≤ (q : ℝ) * h := mul_nonneg hq w767044
  have w884245 : 0 ≤ (q : ℝ) * w202772 q r F H := mul_nonneg hq w116903
  have w515419 : 0 ≤ (K : ℝ) * h := mul_nonneg hK w767044
  have w138854 : 0 ≤ (K : ℝ) * w202772 q r F H := mul_nonneg hK w116903
  obtain ⟨w671926, w797287, -⟩ := hL F (w784471 j G z) (w784471 j G z) R.w582849 R.w582849
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, w911673, w376869, w004267, hu⟩ := R.sizes
  have hφ := R.w898368
  have w795875 : w168457 (z (.inl 2)) ≤ r * w168457 (z (.inl 2)) :=
    le_mul_of_one_le_left (w779849 _) (by linarith)
  have w820797 : w168457 (z (.inl 0)) ≤ h + w202772 q r F H := by linarith
  have w930635 : (K : ℝ) * w168457 (z (.inl 0)) ≤ K * (h + w202772 q r F H) :=
      mul_le_mul_of_nonneg_left w820797 hK
  have w828628 : h - w202772 q r F H ≤ w370835 (z (.inl 0)) := by linarith
  have w379275 : (K : ℝ) * (h - w202772 q r F H) ≤ K * w370835 (z (.inl 0)) :=
      mul_le_mul_of_nonneg_left w828628 hK
  have w672275 : (r : ℝ) * w168457 s₀ ≤ r * (2 * w422681 F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have w277002 : w168457 (z (.inl 0)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w747348 : w168457 (z (.inl 1)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w583709 : w168457 (z (.inl 2)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w462446 : w168457 (z (.inl 3)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w331617 : w168457 (z (.inl 7)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w810668 : w168457 (z (.inl 4)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w623347 : w168457 (z (.inl 5)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w355749 : w168457 (z (.inl 6)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w709898 : w168457 (z (.inl 8)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w069654 : w168457 (z (.inl 9)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith,
      fun i => by linarith [R.coeff i]⟩,
    ⟨w671926, by linarith⟩, ⟨w820797, by linarith, w828628⟩, ⟨by linarith, by linarith⟩, by
      linarith [R.w464261], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [w277002, w747348, w583709, w462446, w810668, w623347, w355749, w331617, w709898, w069654]
  · linarith [hu i]

end w439130.w906888.w042895.v999155

end

noncomputable section
namespace w439130.w906888.w042895.v999155
open w439130.w906888

theorem w170381 (w550553 : w890842) (hSR : w407550) : w072961 :=
  w728226 (w307716 w570291)
    (w302858 w570291 w091134
      (w505802 (w940410 w550553 (w439130.w000119.w659480 w439130.F.w558565) w570291)
          w570291
        w439130.w000119.w214889 w439130.w000119.w687051 w439130.w000119.w762472
        w439130.w000119.w235436 w439130.w000119.w868170
            w439130.w000119.w497479
        (w439130.w000119.w255661 w439130.w000119.w687051))
      (w547660 w550553 w570291 w091134)
          (w856145 w550553 w439130.F.w533247 w570291 w091134)
      (w038023 hSR w570291) (w799687 w550553 hSR w570291))
    (w645464 w570291 w091134)

end w439130.w906888.w042895.v999155

end
