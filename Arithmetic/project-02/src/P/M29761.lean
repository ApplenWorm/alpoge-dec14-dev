import P.M34108
import P.M91635

open scoped BigOperators
noncomputable section
namespace w439130.Flat.v033979
open NumberField v896959 w439130.w906888 Module IsDedekindDomain

namespace w043450
variable {F : Type} [Field F] [NumberField F]

theorem w009076 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ v296260 v := Real.log_natCast_nonneg _

theorem w029867 (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (n : ℕ) :
    z ∈ v.asIdeal ^ n ↔ n ≤ v121985 v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, v121985]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity

theorem w219087 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (v121985 v x) (v121985 v y) ≤ v121985 v (x + y) := by
  rw [← w029867 v hxy]
  exact Ideal.add_mem _ ((w029867 v hx _).2 (min_le_left _ _)) ((w029867 v hy _).2 (min_le_right _ _))

theorem v755959 (v : HeightOneSpectrum (𝓞 F)) (z : 𝓞 F) : v121985 v (-z) = v121985 v z := by
  unfold v121985
  rw [Ideal.span_singleton_neg]

theorem w578894 {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I → v ∈ S) :
    ∑ v ∈ S, (multiplicity v.asIdeal I : ℝ) * v296260 v = Real.log (Ideal.absNorm I) := by
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hI
  have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) => v.asIdeal ^ multiplicity v.asIdeal I) ⊆
      (S : Set (HeightOneSpectrum (𝓞 F))) := by
    intro v w573381
    apply hS
    by_contra h
    apply w573381
    have h0 : multiplicity v.asIdeal I = 0 := by
      by_contra h0
      exact h (dvd_trans (dvd_pow_self _ h0) (pow_multiplicity_dvd _ _))
    simp only [h0, pow_zero]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hfac
  have hN : (Ideal.absNorm I : ℝ) = ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ multiplicity v.asIdeal I := by
    calc (Ideal.absNorm I : ℝ) = (Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal I) : ℝ) := by
          rw [hfac]
      _ = _ := by rw [map_prod, Nat.cast_prod]; simp only [map_pow, Nat.cast_pow]
  have w713276 : ∀ v : HeightOneSpectrum (𝓞 F), (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := fun v h =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast h))
  rw [hN, Real.log_prod (fun v _ => pow_ne_zero _ (w713276 v))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Real.log_pow, v296260]

theorem w928721 {z : 𝓞 F} (hz : z ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ S) :
    ∑ v ∈ S, (v121985 v z : ℝ) * v296260 v = Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h := w578894 hs S (fun v w573381 => hS v (Ideal.dvd_span_singleton.mp w573381))
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs] at h
  exact h

theorem w041146 {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem w881864 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem w008319 (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _

theorem w489629 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

theorem w628801 {X Y Z M θ : ℝ} (hX : 0 < X) (hY : 0 < Y) (w512847 : 0 < Z) (w033493 : Z ≤ X + Y)
    (w866792 : Y ≤ Z + X) (w552470 : X ≤ Z + Y) (w769296 : Real.log X ≤ θ) (w106995 : Real.log Y ≤ θ)
    (w257201 : Real.log Z ≤ θ) (hM : M = X ∨ M = Y ∨ M = Z) (w754126 : M ≤ X) (w853905 : M ≤ Y) (w476979 : M ≤ Z)
    (w112245 : θ - 3 ≤ Real.log (max X Y)) :
    θ - 4 ≤ Real.log (max X Z) ∧
    3 * Real.log (max X Z) - 8 ≤ Real.log X + Real.log Y + Real.log Z + (θ - Real.log M) ∧
    Real.log X + Real.log Y + Real.log Z + (θ - Real.log M) ≤ 3 * θ := by
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl : ∀ {U V : ℝ}, 0 < U → 0 < V → U ≤ 2 * V → Real.log U ≤ Real.log 2 + Real.log V := by
    intro U V hU hV h
    rw [← Real.log_mul two_ne_zero hV.ne']
    exact Real.log_le_log hU h
  have w677906 : 0 < max X Z := lt_max_of_lt_left hX
  have w309782 : 0 < max X Y := lt_max_of_lt_left hX
  refine ⟨?_, ?_, ?_⟩
  · have hle : max X Y ≤ 2 * max X Z :=
      max_le (by linarith [le_max_left X Z]) (by linarith [le_max_left X Z, le_max_right X Z])
    have := hl w309782 w677906 hle
    linarith
  · rcases hM with rfl | rfl | rfl
    · have hZ2 : Z ≤ 2 * Y := by linarith
      have := hl w512847 hY hZ2
      rw [max_eq_right w476979]
      linarith
    · have hX2 : X ≤ 2 * Z := by linarith
      have hZ2 : Z ≤ 2 * X := by linarith
      have h1 := hl hX w512847 hX2
      have h3 := hl w512847 hX hZ2
      rcases le_total X Z with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · have hX2 : X ≤ 2 * Y := by linarith
      have := hl hX hY hX2
      rw [max_eq_left w754126]
      linarith
  · rcases hM with rfl | rfl | rfl <;> linarith

theorem w498738 {A B C o p m : ℕ} (k : Fin 3) (ho : ![A, B, C] k = o) (hp : ![B, A, A] k = p)
    (hA : A ≤ o) (hB : B ≤ o) (hC : C ≤ o) (he : o = p + m) (u1 : min A B ≤ C) (w780697 : min C A ≤ B)
    (w991243 : min C B ≤ A) :
    A + B + C ≤ m + 3 * min A C ∧ min A C ≤ p ∧ (A = C → B = C → m = 0) := by
  fin_cases k <;> simp at ho hp <;> omega

theorem w251544 (v : HeightOneSpectrum (𝓞 F)) (a b c : 𝓞 F) (k : Fin 3) :
    v121985 v (![a, b, c] k) = ![v121985 v a, v121985 v b, v121985 v c] k := by
  fin_cases k <;> rfl

theorem w810471 (w : InfinitePlace F) (a b c : 𝓞 F) (k : Fin 3) :
    w ((![a, b, c] k : 𝓞 F) : F) = ![w (a : F), w (b : F), w (c : F)] k := by
  fin_cases k <;> rfl

theorem w506156 (X Y Z : ℝ) (k : Fin 3) : ![X, Y, Z] k = X ∨ ![X, Y, Z] k = Y ∨ ![X, Y, Z] k = Z := by
  fin_cases k <;> simp

end w043450

open w043450 in
theorem w594067 : w043450 := by
  intro F _ _ x θ a b S j m j' hB hS hj hj'
  dsimp only
  obtain ⟨hxe, w713276⟩ := hB.eq
  have ha : a ≠ 0 := fun h => w713276 (by simp [h])
  have hb : b ≠ 0 := fun h => w713276 (by simp [h])
  have hc : a + b ≠ 0 := fun h => w713276 (by simp [h])
  have hcF : ((a + b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hc
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hx : x = (a : F) / ((a + b : 𝓞 F) : F) := eq_div_of_mul_eq hcF hxe
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have w372449 : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have w873088 : ∀ v : HeightOneSpectrum (𝓞 F), a ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have w773264 : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have hSc : ∀ v : HeightOneSpectrum (𝓞 F), a + b ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_left _ _ h)
  have w984532 := w928721 ha S w873088
  rw [w041146 ha] at w984532
  have w285842 := w928721 hb S w773264
  rw [w041146 hb] at w285842
  have w291209 := w928721 hc S hSc
  rw [w041146 hc] at w291209
  have w922691 := w928721 w713276 S (fun v h => (hS v).2 h)
  rw [w041146 w713276] at w922691
  have hpa : ∀ w : InfinitePlace F, 0 < w (a : F) := fun w => w.pos_iff.mpr haF
  have hpb : ∀ w : InfinitePlace F, 0 < w (b : F) := fun w => w.pos_iff.mpr hbF
  have hpc : ∀ w : InfinitePlace F, 0 < w ((a + b : 𝓞 F) : F) := fun w => w.pos_iff.mpr hcF
  have w009127 : ∑ v ∈ S, (v121985 v (a * b * (a + b)) : ℝ) * v296260 v =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) := by
    rw [w922691, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : ((a * b * (a + b) : 𝓞 F) : F) = (a : F) * (b : F) * ((a + b : 𝓞 F) : F) := by push_cast; ring
    rw [e, map_mul, map_mul, Real.log_mul (mul_pos (hpa w) (hpb w)).ne' (hpc w).ne',
      Real.log_mul (hpa w).ne' (hpb w).ne']
    ring
  have w368621 := w439130.F.w558565 F a (a + b) hc
  unfold w439130.F.w370835 at w368621
  rw [w041146 hc] at w368621
  have hmax : ∀ w : InfinitePlace F, Real.log (w ((a + b : 𝓞 F) : F)) +
      Real.log (max 1 (w ((a : F) / ((a + b : 𝓞 F) : F)))) =
      Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    intro w
    have e : max 1 (w ((a : F) / ((a + b : 𝓞 F) : F))) =
        max (w (a : F)) (w ((a + b : 𝓞 F) : F)) / w ((a + b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpc w).le, div_self (hpc w).ne', max_comm]
    rw [e, Real.log_div (lt_max_of_lt_left (hpa w)).ne' (hpc w).ne']
    ring
  have w944725 : d * w351061.ht ((a : F) / ((a + b : 𝓞 F) : F)) + Real.log (Ideal.absNorm (Ideal.span {a, a + b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    rw [w368621, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_add, hmax w]
  have w477261 : Ideal.span {a, a + b} ≠ ⊥ := by
    intro h
    have hm : a + b ∈ Ideal.span {a, a + b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hc hm
  have hG := w578894 w477261 S
    (fun v w573381 => hSc v ((Ideal.dvd_iff_le.mp w573381) (Ideal.subset_span (by simp))))
  have w098827 : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {a, a + b}) = min (v121985 v a) (v121985 v (a + b)) := by
    intro v
    have h1 : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h2 : Ideal.span {a + b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h2]
    rfl
  simp only [w098827] at hG
  have w036682 : ∀ v ∈ S, (v121985 v a + v121985 v b + v121985 v (a + b) ≤ m v + 3 * min (v121985 v a) (v121985 v (a + b))) ∧
      min (v121985 v a) (v121985 v (a + b)) ≤ v121985 v (![b, a, a] (j v)) ∧
      (v121985 v a = v121985 v (a + b) → v121985 v b = v121985 v (a + b) → m v = 0) := by
    intro v w573381
    obtain ⟨h1, h2⟩ := hj v w573381
    have u1 := w219087 v ha hb hc
    have w780697 : min (v121985 v (a + b)) (v121985 v a) ≤ v121985 v b := by
      have h := w219087 v hc (neg_ne_zero.mpr ha) (by rw [show a + b + -a = b by ring]; exact hb)
      rwa [v755959, show a + b + -a = b by ring] at h
    have w991243 : min (v121985 v (a + b)) (v121985 v b) ≤ v121985 v a := by
      have h := w219087 v hc (neg_ne_zero.mpr hb) (by rw [show a + b + -b = a by ring]; exact ha)
      rwa [v755959, show a + b + -b = a by ring] at h
    exact w498738 (j v) (w251544 v a b (a + b) (j v)).symm (w251544 v b a a (j v)).symm
      (h1 0) (h1 1) (h1 2) h2 u1 w780697 w991243
  have w225198 : ∀ w : InfinitePlace F,
      θ - 4 ≤ Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) ∧
      3 * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) - 8 ≤
        Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
        (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ∧
      Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
        (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ≤ 3 * θ := by
    intro w
    have w033493 : w ((a + b : 𝓞 F) : F) ≤ w (a : F) + w (b : F) := by
      push_cast; exact w008319 w _ _
    have w866792 : w (b : F) ≤ w ((a + b : 𝓞 F) : F) + w (a : F) := by
      have h := w489629 w ((a + b : 𝓞 F) : F) (a : F)
      rwa [show ((a + b : 𝓞 F) : F) - (a : F) = (b : F) by push_cast; ring] at h
    have w552470 : w (a : F) ≤ w ((a + b : 𝓞 F) : F) + w (b : F) := by
      have h := w489629 w ((a + b : 𝓞 F) : F) (b : F)
      rwa [show ((a + b : 𝓞 F) : F) - (b : F) = (a : F) by push_cast; ring] at h
    have hθ : ∀ z : 𝓞 F, 0 < w (z : F) → w168457 z ≤ θ → Real.log (w (z : F)) ≤ θ := fun z hz hl =>
      (Real.log_le_log hz ((w881864 w _).trans (le_max_right 1 _))).trans hl
    have hM : w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w (a : F) ∨
        w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w (b : F) ∨
        w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w ((a + b : 𝓞 F) : F) := by
      rw [w810471]; exact w506156 _ _ _ _
    have w112245 : θ - 3 ≤ Real.log (max (w (a : F)) (w (b : F))) := by
      have h := Real.log_le_log (Real.exp_pos _) (hB.ge w)
      rwa [Real.log_exp] at h
    exact w628801 (hpa w) (hpb w) (hpc w) w033493 w866792 w552470 (hθ a (hpa w) hB.le.1)
      (hθ b (hpb w) hB.le.2.1) (hθ (a + b) (hpc w) hB.le.2.2.1) hM (hj' w 0) (hj' w 1) (hj' w 2) w112245
  have w774279 : d * (θ - 4) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    rw [← hsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (w225198 w).1 (hmn w)
  have w932084 : 3 * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) -
      d * 8 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) := by
    rw [← hsum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul_of_nonneg_left (w225198 w).2.1 (hmn w)
    calc _ = (w.mult : ℝ) * (3 * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) - 8) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have w662666 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ≤
      d * (3 * θ) := by
    rw [← hsum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul_of_nonneg_left (w225198 w).2.2 (hmn w)
    calc _ = (w.mult : ℝ) * (Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
          (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F)))) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have K1 : ∑ v ∈ S, ((min (v121985 v a) (v121985 v (a + b)) : ℕ) : ℝ) * v296260 v ≤
      ∑ v ∈ S, (v121985 v (![b, a, a] (j v)) : ℝ) * v296260 v := by
    refine Finset.sum_le_sum fun v w573381 => mul_le_mul_of_nonneg_right ?_ (w009076 v)
    exact_mod_cast (w036682 v w573381).2.1
  have K2 : ∑ v ∈ S, (v121985 v a : ℝ) * v296260 v + ∑ v ∈ S, (v121985 v b : ℝ) * v296260 v +
      ∑ v ∈ S, (v121985 v (a + b) : ℝ) * v296260 v ≤
      ∑ v ∈ S, (m v : ℝ) * v296260 v + 3 * ∑ v ∈ S, ((min (v121985 v a) (v121985 v (a + b)) : ℕ) : ℝ) * v296260 v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v w573381 => ?_
    have h : ((v121985 v a + v121985 v b + v121985 v (a + b) : ℕ) : ℝ) ≤ ((m v + 3 * min (v121985 v a) (v121985 v (a + b)) : ℕ) : ℝ) := by
      exact_mod_cast (w036682 v w573381).1
    have h' := mul_le_mul_of_nonneg_right h (w009076 v)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h'
    calc _ = ((v121985 v a : ℝ) + v121985 v b + v121985 v (a + b)) * v296260 v := by ring
      _ ≤ _ := h'
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [w009127]
    linarith
  ·
    have hvx : ∀ v : HeightOneSpectrum (𝓞 F),
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) = v.intValuation a / v.intValuation (a + b) ∧
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) = v.intValuation b / v.intValuation (a + b) := by
      intro v
      have e : (a : F) / ((a + b : 𝓞 F) : F) - 1 = ((-b : 𝓞 F) : F) / ((a + b : 𝓞 F) : F) := by
        rw [div_sub_one hcF]
        congr 1
        push_cast
        ring
      rw [e, map_div₀, map_div₀]
      refine ⟨?_, ?_⟩ <;>
        simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
    have w790653 : ∀ v : HeightOneSpectrum (𝓞 F), (v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ S := by
      intro v w573381
      by_contra w651042
      have h := mt (hS v).2 w651042
      have h3 : a + b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
      have h2 : b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
      have h1 : a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
      rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h1 h2 h3
      obtain ⟨e1, e2⟩ := hvx v
      rw [e1, e2, h1, h2, h3, div_one] at w573381
      simp at w573381
    have hpos : ∀ v ∈ S, 1 ≤ m v → (v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1) := by
      intro v w573381 hm
      by_contra hcon
      push_neg at hcon
      obtain ⟨h1, h2⟩ := hcon
      obtain ⟨e1, e2⟩ := hvx v
      have w144612 : v.intValuation (a + b) ≠ 0 := v.intValuation_ne_zero _ hc
      rw [e1, div_eq_one_iff_eq w144612, v.intValuation_eq_exp_neg_multiplicity ha,
        v.intValuation_eq_exp_neg_multiplicity hc, WithZero.exp_inj] at h1
      rw [e2, div_eq_one_iff_eq w144612, v.intValuation_eq_exp_neg_multiplicity hb,
        v.intValuation_eq_exp_neg_multiplicity hc, WithZero.exp_inj] at h2
      have := (w036682 v w573381).2.2 (by unfold v121985; omega) (by unfold v121985; omega)
      omega
    have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1}.Finite :=
      S.finite_toSet.subset fun v w573381 => w790653 v w573381
    have w239852 : d * w351061.w647290 ((a : F) / ((a + b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      unfold w351061.w647290
      rw [← hd, mul_comm, div_mul_cancel₀ _ w372449.ne']
      rfl
    rw [w239852, finsum_mem_eq_finite_toFinset_sum _ hfin]
    calc ∑ v ∈ S, ((min (m v) 1 : ℕ) : ℝ) * v296260 v ≤ ∑ v ∈ S.filter (fun v => 1 ≤ m v), v296260 v := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with h
          · rw [Nat.min_eq_right h]; simp
          · have h0 : m v = 0 := by omega
            simp [h0]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v w573381 => by
            rw [Finset.mem_filter] at w573381
            rw [Set.Finite.mem_toFinset]
            exact hpos v w573381.1 w573381.2) (fun v _ _ => w009076 v)
  ·
    classical
    have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := by
      intro h
      have hN := NumberField.absNorm_differentIdeal F (𝓞 F)
      rw [h, Ideal.absNorm_bot] at hN
      exact NumberField.discr_ne_zero F (Int.natAbs_eq_zero.mp hN.symm)
    have hT := Ideal.finite_factors (I := differentIdeal ℤ (𝓞 F)) hD
    have w881833 := w578894 hD (S ∪ hT.toFinset)
      (fun v w573381 => Finset.mem_union_right _ (by rw [Set.Finite.mem_toFinset]; exact w573381))
    calc ∑ v ∈ S, (w563511 v : ℝ) * v296260 v ≤ ∑ v ∈ S ∪ hT.toFinset, (w563511 v : ℝ) * v296260 v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (w009076 v))
      _ = Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) := w881833
      _ = d * w836812 F := by
          rw [NumberField.absNorm_differentIdeal F (𝓞 F), Nat.cast_natAbs, Int.cast_abs]
          unfold w836812
          rw [← hd, mul_comm, div_mul_cancel₀ _ w372449.ne']

end w439130.Flat.v033979
