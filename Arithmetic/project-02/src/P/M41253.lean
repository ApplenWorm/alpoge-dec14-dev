import P.M21367
import P.M29761
import P.M91635

open scoped BigOperators
noncomputable section
namespace w439130.Flat.One
open NumberField v896959 w439130.w906888 Module IsDedekindDomain
open w439130.Flat.v033979.w043450 (w009076 w219087 v755959 w578894 w928721 w041146
  w881864 w008319 w489629)

namespace w043450
variable {F : Type} [Field F] [NumberField F]

def w733333 (o : Fin 3 → ℕ) : Fin 3 :=
  if o 1 ≤ o 0 then (if o 2 ≤ o 0 then 0 else 2) else (if o 2 ≤ o 1 then 1 else 2)

def w772104 (V : Fin 3 → ℝ) : Fin 3 :=
  if V 0 ≤ V 1 then (if V 0 ≤ V 2 then 0 else 2) else (if V 1 ≤ V 2 then 1 else 2)

theorem w600169 (o : Fin 3 → ℕ) : o (w733333 o) = max (o 0) (max (o 1) (o 2)) := by
  unfold w733333
  split_ifs <;> omega

theorem w039570 {R : Type} [CommRing R] (a b : R) : v532100 0 a b = b := by simp [v532100, v485831]

theorem w860946 {R : Type} [CommRing R] (a b : R) : v532100 1 a b = b - a := by simp [v532100, v485831]

theorem w848412 {R : Type} [CommRing R] (a b : R) : v532100 2 a b = b + a := by simp [v532100, v485831]

theorem v232594 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v121985 v (x * y) = v121985 v x + v121985 v y := by
  unfold v121985
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  rw [Ideal.span_singleton_mul_span_singleton]
  exact FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top)
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy)

theorem v713297 : ((2 : 𝓞 F) : F) = 2 := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat]

theorem w557508 (w : InfinitePlace F) : w (2 : F) = 2 := by
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

theorem w404319 {P A B θ : ℝ} (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (h1 : P ≤ 2 * Real.exp θ)
    (h2 : P * P ≤ 8 * (A * B)) : 3 * Real.log P ≤ Real.log A + Real.log B + θ + 4 := by
  have e1 : Real.log (2 * Real.exp θ) = Real.log 2 + θ := by
    rw [Real.log_mul two_ne_zero (Real.exp_pos θ).ne', Real.log_exp]
  have e2 : Real.log (8 * (A * B)) = 3 * Real.log 2 + (Real.log A + Real.log B) := by
    rw [Real.log_mul (by norm_num) (mul_pos hA hB).ne', Real.log_mul hA.ne' hB.ne',
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have w694113 : Real.log (P * P) = 2 * Real.log P := by rw [Real.log_mul hP.ne' hP.ne']; ring
  have l1 := Real.log_le_log hP h1
  have w079641 := Real.log_le_log (mul_pos hP hP) h2
  have h := Real.log_two_lt_d9
  rw [e1] at l1
  rw [e2, w694113] at w079641
  linarith

theorem v032406 {P A B : ℝ} (hP : 0 ≤ P) (hA : P ≤ 3 * A) (hB : P ≤ 2 * B) : P * P ≤ 8 * (A * B) := by
  have w671926 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have h := mul_le_mul hA hB hP (by linarith)
  have e : 3 * A * (2 * B) = 6 * (A * B) := by ring
  nlinarith [mul_nonneg w671926 hB0]

theorem w030674 (V : Fin 3 → ℝ) (θ : ℝ) (hV : ∀ i, 0 < V i) (h0 : 2 * V 0 ≤ V 1 + V 2)
    (h1 : V 1 ≤ 2 * V 0 + V 2) (h2 : V 2 ≤ 2 * V 0 + V 1) (hθ : ∀ i, V i ≤ Real.exp θ) :
    3 * Real.log (max (V 1) (2 * V 0)) ≤
      Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (w772104 V))) + 4 ∧
    Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (w772104 V))) ≤ 3 * θ := by
  have hl : ∀ i, Real.log (V i) ≤ θ := fun i => (Real.log_le_iff_le_exp (hV i)).2 (hθ i)
  have hP : 0 < max (V 1) (2 * V 0) := lt_max_of_lt_left (hV 1)
  have e0 := hθ 0
  have e1 := hθ 1
  have hE := Real.exp_pos θ
  have hPe : max (V 1) (2 * V 0) ≤ 2 * Real.exp θ := max_le (by linarith) (by linarith)
  have w702372 := hl 0
  have l1 := hl 1
  have w079641 := hl 2
  have p0 := hV 0
  have p1 := hV 1
  have p2 := hV 2
  unfold w772104
  split_ifs with c1 c2 w915672 <;> (try push_neg at *) <;>
    first
    | (have k := w404319 hP p2 p1 hPe (v032406 hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := w404319 hP p0 p1 hPe (v032406 hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := w404319 hP p2 p0 hPe (v032406 hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)

end w043450

open w043450 in
theorem w594067 : w043450 := by
  classical
  intro F _ _ x Δ θ a b hB
  obtain ⟨hx2, hl⟩ := hB.eq
  have hb : b ≠ 0 := by simpa [w039570] using hl 0
  have hp : b - a ≠ 0 := by simpa [w860946] using hl 1
  have hc : b + a ≠ 0 := by simpa [w848412] using hl 2
  have h2 : (2 : 𝓞 F) ≠ 0 := two_ne_zero
  have hq : (2 * b : 𝓞 F) ≠ 0 := mul_ne_zero h2 hb
  have w674725 : ((2 * b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hq
  have hx : x = ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
    rw [eq_div_iff w674725, ← hx2]
    push_cast [v713297]
    ring
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have hz : 2 * b * (b - a) * (b + a) ≠ 0 := mul_ne_zero (mul_ne_zero hq hp) hc
  have hI : Ideal.span {2 * b * (b - a) * (b + a)} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨T, w510844⟩ : ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ v, v ∈ T ↔ 2 * b * (b - a) * (b + a) ∈ v.asIdeal :=
    ⟨(Ideal.finite_factors hI).toFinset, fun v => by
      rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
  have w565965 : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∈ v.asIdeal → v ∈ T := fun v h =>
    (w510844 v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h)))
  have w286408 : ∀ v : HeightOneSpectrum (𝓞 F), 2 * b ∈ v.asIdeal → v ∈ T := fun v h =>
    (w510844 v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have w561750 : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ T := fun v h =>
    w286408 v (Ideal.mul_mem_left _ _ h)
  have w542216 : ∀ v : HeightOneSpectrum (𝓞 F), b - a ∈ v.asIdeal → v ∈ T := fun v h =>
    (w510844 v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have w350039 : ∀ v : HeightOneSpectrum (𝓞 F), b + a ∈ v.asIdeal → v ∈ T := fun v h =>
    (w510844 v).2 (Ideal.mul_mem_left _ _ h)
  have w682469 : ∀ z : 𝓞 F, z ≠ 0 → (∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ T) →
      ∑ v ∈ T, (v121985 v z : ℝ) * v296260 v = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) :=
    fun z hz w650175 => (w928721 hz T w650175).trans (w041146 hz)
  have w993075 := w682469 b hb w561750
  have w363431 := w682469 (b - a) hp w542216
  have w161500 := w682469 (b + a) hc w350039
  have w859537 : ∑ v ∈ T, (v121985 v (2 : 𝓞 F) : ℝ) * v296260 v = d * Real.log 2 := by
    rw [w682469 2 h2 w565965, ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [v713297, w557508]
  have hwq : ∀ w : InfinitePlace F, w ((2 * b : 𝓞 F) : F) = 2 * w ((b : 𝓞 F) : F) := fun w => by
    rw [show ((2 * b : 𝓞 F) : F) = 2 * ((b : 𝓞 F) : F) by push_cast [v713297]; ring, map_mul, w557508]
  have hpos : ∀ (w : InfinitePlace F) (z : 𝓞 F), z ≠ 0 → 0 < w (z : F) := fun w z hz =>
    w.pos_iff.mpr (by exact_mod_cast hz)
  have HH : d * w351061.ht (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) +
      Real.log (Ideal.absNorm (Ideal.span {b - a, 2 * b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F))) := by
    have w368621 := w439130.F.w558565 F (b - a) (2 * b) hq
    unfold w439130.F.w370835 at w368621
    rw [w041146 hq] at w368621
    rw [w368621, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : max 1 (w (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F))) =
        max (w ((b - a : 𝓞 F) : F)) (w ((2 * b : 𝓞 F) : F)) / w ((2 * b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpos w _ hq).le, div_self (hpos w _ hq).ne', max_comm]
    rw [← mul_add, e, Real.log_div (lt_max_of_lt_right (hpos w _ hq)).ne' (hpos w _ hq).ne', hwq]
    ring
  have w477261 : Ideal.span {b - a, 2 * b} ≠ ⊥ := by
    intro h
    have hm : 2 * b ∈ Ideal.span {b - a, 2 * b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hq hm
  have w904492 := w578894 w477261 T
    (fun v w573381 => w286408 v ((Ideal.dvd_iff_le.mp w573381) (Ideal.subset_span (by simp))))
  have w098827 : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {b - a, 2 * b}) = min (v121985 v (b - a)) (v121985 v (2 * b)) := by
    intro v
    have h1 : Ideal.span {b - a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h3 : Ideal.span {2 * b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h3]
    rfl
  simp only [w098827] at w904492
  have hvx : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = v.intValuation (b - a) / v.intValuation (2 * b) ∧
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) =
        v.intValuation (b + a) / v.intValuation (2 * b) := by
    intro v
    have e : ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1 = ((-(b + a) : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
      rw [div_sub_one w674725]
      congr 1
      push_cast [v713297]
      ring
    rw [e, map_div₀, map_div₀]
    refine ⟨?_, ?_⟩ <;>
      simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
  have w690640 : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ T := by
    intro v w573381
    by_contra w674706
    have h := mt (w510844 v).2 w674706
    have h3 : b + a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h1 : b - a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h0 : 2 * b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h0 h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    rw [e1, e2, h0, h1, h3, div_one] at w573381
    simp at w573381
  have hunit : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = 1 →
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) = 1 →
      v121985 v (b - a) = v121985 v (2 * b) ∧ v121985 v (b + a) = v121985 v (2 * b) := by
    intro v h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    have hqv : v.intValuation (2 * b) ≠ 0 := v.intValuation_ne_zero _ hq
    rw [e1, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hp,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h1
    rw [e2, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hc,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h3
    unfold v121985
    omega
  have w472461 : ∀ v : HeightOneSpectrum (𝓞 F),
      v121985 v (v532100 (w733333 fun i => v121985 v (v532100 i a b)) a b) = max (v121985 v b) (max (v121985 v (b - a)) (v121985 v (b + a))) ∧
      v121985 v (2 * b) = v121985 v 2 + v121985 v b ∧
      min (v121985 v (b - a)) (v121985 v (b + a)) ≤ v121985 v (2 * b) ∧
      min (v121985 v (2 * b)) (v121985 v (b - a)) ≤ v121985 v (b + a) ∧
      min (v121985 v (2 * b)) (v121985 v (b + a)) ≤ v121985 v (b - a) := by
    intro v
    refine ⟨?_, v232594 v h2 hb, ?_, ?_, ?_⟩
    · have h := w600169 (fun i => v121985 v (v532100 i a b))
      simp only [w039570, w860946, w848412] at h
      exact h
    · have h := w219087 v hp hc (by rw [show b - a + (b + a) = 2 * b by ring]; exact hq)
      rwa [show b - a + (b + a) = 2 * b by ring] at h
    · have h := w219087 v hq (neg_ne_zero.mpr hp) (by rw [show 2 * b + -(b - a) = b + a by ring]; exact hc)
      rwa [v755959, show 2 * b + -(b - a) = b + a by ring] at h
    · have h := w219087 v hq (neg_ne_zero.mpr hc) (by rw [show 2 * b + -(b + a) = b - a by ring]; exact hp)
      rwa [v755959, show 2 * b + -(b + a) = b - a by ring] at h
  set S := T.filter (fun v => v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
    v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) with w677583
  refine ⟨S, fun v => w733333 fun i => v121985 v (v532100 i a b),
    fun w => w772104 fun i => w ((v532100 i a b : 𝓞 F) : F), ?_⟩
  dsimp only
  have hprime : ∀ v ∈ T,
      (v121985 v b : ℝ) * v296260 v + (v121985 v (b - a) : ℝ) * v296260 v + (v121985 v (b + a) : ℝ) * v296260 v ≤
        (if v ∈ S then (v121985 v (v532100 (w733333 fun i => v121985 v (v532100 i a b)) a b) : ℝ) * v296260 v else 0) +
        3 * (((min (v121985 v (b - a)) (v121985 v (2 * b)) : ℕ) : ℝ) * v296260 v) + (v121985 v (2 : 𝓞 F) : ℝ) * v296260 v ∧
      (if v ∈ S then (v121985 v (v532100 (w733333 fun i => v121985 v (v532100 i a b)) a b) : ℝ) * v296260 v else 0) ≤
        (v121985 v b : ℝ) * v296260 v + (v121985 v (b - a) : ℝ) * v296260 v + (v121985 v (b + a) : ℝ) * v296260 v := by
    intro v w573381
    obtain ⟨hM, hu, u1, w780697, w991243⟩ := w472461 v
    have hm := w009076 v
    by_cases w651042 : v ∈ S
    · rw [if_pos w651042]
      have n1 : v121985 v b + v121985 v (b - a) + v121985 v (b + a) ≤
          v121985 v (v532100 (w733333 fun i => v121985 v (v532100 i a b)) a b) +
            3 * min (v121985 v (b - a)) (v121985 v (2 * b)) + v121985 v (2 : 𝓞 F) := by
        rw [hM]; omega
      have w570428 : v121985 v (v532100 (w733333 fun i => v121985 v (v532100 i a b)) a b) ≤
          v121985 v b + v121985 v (b - a) + v121985 v (b + a) := by
        rw [hM]; omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      have r2 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 w570428) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1 r2
      constructor <;> linarith
    · rw [if_neg w651042]
      rw [w677583, Finset.mem_filter, not_and, not_or, not_not, not_not] at w651042
      obtain ⟨e1, e2⟩ := w651042 w573381
      obtain ⟨f1, f2⟩ := hunit v e1 e2
      have n1 : v121985 v b + v121985 v (b - a) + v121985 v (b + a) ≤
          3 * min (v121985 v (b - a)) (v121985 v (2 * b)) + v121985 v (2 : 𝓞 F) := by
        omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1
      have w087246 : (0 : ℝ) ≤ (v121985 v b : ℝ) * v296260 v := mul_nonneg (Nat.cast_nonneg _) hm
      have w105579 : (0 : ℝ) ≤ (v121985 v (b - a) : ℝ) * v296260 v := mul_nonneg (Nat.cast_nonneg _) hm
      have w358612 : (0 : ℝ) ≤ (v121985 v (b + a) : ℝ) * v296260 v := mul_nonneg (Nat.cast_nonneg _) hm
      constructor <;> linarith
  have w956764 : ∑ v ∈ T, (if v ∈ S then (v121985 v (v532100 (w733333 fun i => v121985 v (v532100 i a b)) a b) : ℝ) * v296260 v
      else 0) = ∑ v ∈ S, (v121985 v (v532100 (w733333 fun i => v121985 v (v532100 i a b)) a b) : ℝ) * v296260 v := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp (w677583 ▸ h)).1, h⟩⟩
  have K1 := Finset.sum_le_sum fun v w573381 => (hprime v w573381).1
  have K2 := Finset.sum_le_sum fun v w573381 => (hprime v w573381).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at K1 K2
  rw [w956764] at K1 K2
  have w225198 : ∀ w : InfinitePlace F,
      3 * ((w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F)))) ≤
        (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((v532100 (w772104 fun i => w ((v532100 i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) +
        4 * (w.mult : ℝ) ∧
      (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((v532100 (w772104 fun i => w ((v532100 i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) ≤
        3 * θ * (w.mult : ℝ) := by
    intro w
    have t0 : w ((2 * b : 𝓞 F) : F) ≤ w ((b - a : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((2 * b : 𝓞 F) : F) = ((b - a : 𝓞 F) : F) + ((b + a : 𝓞 F) : F) by push_cast [v713297]; ring]
      exact w008319 w _ _
    have t1 : w ((b - a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((b - a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b + a : 𝓞 F) : F) by push_cast [v713297]; ring]
      exact w489629 w _ _
    have t2 : w ((b + a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b - a : 𝓞 F) : F) := by
      rw [show ((b + a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b - a : 𝓞 F) : F) by push_cast [v713297]; ring]
      exact w489629 w _ _
    rw [hwq] at t0 t1 t2
    have hV : ∀ i, 0 < (fun i => w ((v532100 i a b : 𝓞 F) : F)) i := fun i => hpos w _ (hl i)
    have hθ : ∀ i, (fun i => w ((v532100 i a b : 𝓞 F) : F)) i ≤ Real.exp θ := fun i =>
      ((w881864 w _).trans (le_max_right 1 _)).trans
        ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).1 (hB.le.2 i))
    have s0 : 2 * (fun i => w ((v532100 i a b : 𝓞 F) : F)) 0 ≤
        (fun i => w ((v532100 i a b : 𝓞 F) : F)) 1 + (fun i => w ((v532100 i a b : 𝓞 F) : F)) 2 := by
      simp only [w039570, w860946, w848412]; exact t0
    have s1 : (fun i => w ((v532100 i a b : 𝓞 F) : F)) 1 ≤
        2 * (fun i => w ((v532100 i a b : 𝓞 F) : F)) 0 + (fun i => w ((v532100 i a b : 𝓞 F) : F)) 2 := by
      simp only [w039570, w860946, w848412]; exact t1
    have s2 : (fun i => w ((v532100 i a b : 𝓞 F) : F)) 2 ≤
        2 * (fun i => w ((v532100 i a b : 𝓞 F) : F)) 0 + (fun i => w ((v532100 i a b : 𝓞 F) : F)) 1 := by
      simp only [w039570, w860946, w848412]; exact t2
    obtain ⟨w456038, w475049⟩ := w030674 (fun i => w ((v532100 i a b : 𝓞 F) : F)) θ hV s0 s1 s2 hθ
    simp only [w039570, w860946, w848412] at w456038 w475049
    have m1 := mul_le_mul_of_nonneg_left w456038 (hmn w)
    have w066881 := mul_le_mul_of_nonneg_left w475049 (hmn w)
    constructor <;> linarith
  have L1 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (w225198 w).1
  have L2 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (w225198 w).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at L1 L2
  rw [hsum] at L1 L2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Real.log_two_lt_d9
    have w372449 : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
    have h' : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left (by linarith) w372449.le
    linarith
  · linarith
  · have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}.Finite :=
      T.finite_toSet.subset fun v w573381 => w690640 v w573381
    have w239852 : d * w351061.w647290 (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      have w579870 : d ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
      unfold w351061.w647290
      rw [← hd, mul_comm, div_mul_cancel₀ _ w579870]
      rfl
    rw [w239852, finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v w573381 => ?_) (fun v _ _ => w009076 v)
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp (w677583 ▸ w573381)).2
  · have hΔ : Δ ≠ 0 := hB.mem.2.2.1
    have w104376 : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨U, memU⟩ : ∃ U : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, v ∈ U ↔ Δ ∈ v.asIdeal :=
      ⟨(Ideal.finite_factors w104376).toFinset, fun v => by
        rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
    calc ∑ v ∈ S, (v121985 v Δ : ℝ) * v296260 v ≤ ∑ v ∈ S ∪ U, (v121985 v Δ : ℝ) * v296260 v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (w009076 v))
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (Δ : F)) :=
          (w928721 hΔ _ (fun v h => Finset.mem_union_right _ ((memU v).2 h))).trans (w041146 hΔ)
      _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * w168457 Δ :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (hpos w Δ hΔ) ((w881864 w _).trans (le_max_right 1 _))) (hmn w)
      _ = d * w168457 Δ := by rw [← Finset.sum_mul, hsum]

end w439130.Flat.One
