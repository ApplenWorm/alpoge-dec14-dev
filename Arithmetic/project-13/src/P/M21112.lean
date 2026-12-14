import P.M35784

noncomputable section
namespace w439130.w906888.w487073
open NumberField Module w439130.w906888
open w351061 (ht)
open w439130.v896959 (w168457)
open scoped nonZeroDivisors

namespace w828646

variable {F : Type} [Field F] [NumberField F]

theorem w987430 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ v : InfinitePlace F, v (x : F) ≤ B) :
    w168457 x ≤ Real.log B := by
  unfold w168457
  refine Real.log_le_log (by positivity) (max_le hB ?_)
  rw [house, pi_norm_le_iff_of_nonneg (by linarith)]
  intro φ
  rw [canonicalEmbedding.apply_at]
  simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)

theorem w038942 (w : FinitePlace F) (t : 𝓞 F) : w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

def w749443 {φ : Type} (x : φ → F) : Option φ → F := fun i => i.elim 1 x

theorem w374898 {φ : Type} [Fintype φ] (x : φ → F) :
    ∃ (n : ℕ) (y : Option φ → 𝓞 F), n ≠ 0 ∧ ∀ i, (y i : F) = n * w749443 x i := by
  classical
  choose m hm _ hmi using fun f => exists_nat_le_mulHeight₁ (x f)
  have w083233 : ∀ k : ℕ, IsIntegral ℤ (k : F) := fun k => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := F) (x := (k : ℤ)))
  have hint : ∀ i, IsIntegral ℤ (((∏ f, m f : ℕ) : F) * w749443 x i) := by
    intro i
    rcases i with _ | f
    · simpa [w749443] using w083233 (∏ f, m f)
    · have hsplit : ((∏ f, m f : ℕ) : F) * w749443 x (some f) =
          ((∏ g ∈ Finset.univ.erase f, m g : ℕ) : F) * (m f * x f) := by
        rw [← Finset.mul_prod_erase Finset.univ m (Finset.mem_univ f)]
        simp only [w749443, Option.elim, Nat.cast_mul]
        ring
      rw [hsplit]
      exact (w083233 _).mul (hmi f)
  exact ⟨∏ f, m f, fun i => ⟨_, hint i⟩,
    Finset.prod_ne_zero_iff.mpr fun f _ => hm f, fun i => rfl⟩

theorem w544899 {φ : Type} [Fintype φ] (x : φ → F) :
    Height.mulHeight (w749443 x) ≤ ∏ f, Height.mulHeight₁ (x f) := by
  classical
  have hx : ∀ f, (![x f, 1] : Fin 2 → F) ≠ 0 := fun f h => by simpa using congrFun h 1
  rw [Finset.prod_congr rfl fun f _ => Height.mulHeight₁_eq_mulHeight (x f),
      ← Height.mulHeight_fun_prod_eq hx]
  let w996693 : Option φ → φ → Fin 2 := fun i => i.elim (fun _ => 1) fun f g => if g = f then 0 else 1
  have : w749443 x = (fun I : φ → Fin 2 => ∏ a, (![x a, 1] : Fin 2 → F) (I a)) ∘ w996693 := by
    funext i
    rcases i with _ | f
    · simp [w749443, w996693]
    · simp only [w749443, Option.elim, Function.comp, w996693]
      rw [Finset.prod_eq_single f (fun g _ hg => by simp [hg]) (by simp)]
      simp
  rw [this]
  exact Height.mulHeight_comp_le _ _

theorem w529139 {φ : Type} [Fintype φ] (x : φ → F) : ∃ K : FractionalIdeal (𝓞 F)⁰ F,
    K ≠ 0 ∧ 1 ∈ K ∧
    (∀ f, x f ∈ K) ∧ (∀ k ∈ K, ∃ a : Option φ → 𝓞 F, k = a none + ∑ f, (a (some f) : F) * x f) ∧
    1 ≤ ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) ∧
    ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) * ∏ v : InfinitePlace F,
        (⨆ i, v (w749443 x i)) ^ v.mult =
      Height.mulHeight (w749443 x) := by
  classical
  obtain ⟨n, y, hn, hy⟩ := w374898 x
  have w484146 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have w865456 : (fun i => (y i : F)) ≠ 0 :=
      fun h => w484146 (by simpa [hy, w749443] using congrFun h none)
  have hy_ne : y ≠ 0 := fun h => w865456 (by funext i; simp [h])
  set S := Ideal.span (Set.range y) with w677583
  have hy0 : y none = (n : 𝓞 F) := RingOfIntegers.ext (by rw [hy]; simp [w749443])
  have hnS : (n : 𝓞 F) ∈ S := hy0 ▸ Ideal.subset_span ⟨none, rfl⟩
  have hS : S ≠ ⊥ := fun h => w484146 (by
    have h0 : (n : 𝓞 F) = 0 := by simpa [h] using hnS
    simpa using congrArg (fun t : 𝓞 F => (t : F)) h0)
  set K : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton _ ((n : F)⁻¹) *
      (S : FractionalIdeal (𝓞 F)⁰ F)
    with w423438
  have hmem : ∀ k, k ∈ K ↔ ∃ t ∈ S, k = (n : F)⁻¹ * algebraMap (𝓞 F) F t := by
    intro k
    rw [w423438, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨t, ht, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy'
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr ⟨t, ht, rfl⟩, rfl⟩
  have w871604 : 0 < Ideal.absNorm S := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have w886785 : Ideal.absNorm S ≤ n ^ finrank ℚ F := by
    rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    refine Nat.le_of_dvd ?_ (Ideal.absNorm_dvd_absNorm_of_le
        (Ideal.span_le.mpr (by simpa using hnS)))
    rw [Ideal.absNorm_span_natCast]
    positivity
  have hK : FractionalIdeal.absNorm K = ((n : ℚ)⁻¹) ^ finrank ℚ F * Ideal.absNorm S := by
    have h1 : ((n : F)⁻¹) = algebraMap ℚ F ((n : ℚ)⁻¹) := by simp
    rw [w423438, map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 F),
        FractionalIdeal.coeIdeal_absNorm, h1,
      Algebra.norm_algebraMap, abs_of_nonneg (by positivity)]
  have w334808 : ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) =
      (n : ℝ) ^ finrank ℚ F / Ideal.absNorm S := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [map_inv₀, hK]
    push_cast
    rw [mul_inv, inv_pow, inv_inv, div_eq_mul_inv]
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w423438]
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero w484146))
      (FractionalIdeal.coeIdeal_ne_zero.mpr hS)
  · exact (hmem 1).mpr ⟨_, hnS, by simp [w484146]⟩
  · intro f
    refine (hmem _).mpr ⟨y (some f), Ideal.subset_span ⟨some f, rfl⟩, ?_⟩
    rw [← RingOfIntegers.coe_eq_algebraMap, hy]
    simp [w749443, w484146]
  · intro k hk
    obtain ⟨t, ht, rfl⟩ := (hmem k).mp hk
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
    refine ⟨c, ?_⟩
    rw [map_sum]
    simp only [map_mul]
    simp only [← RingOfIntegers.coe_eq_algebraMap, hy, Fintype.sum_option, w749443, Option.elim]
    field_simp
    rw [mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  · rw [w334808, le_div_iff₀ (by exact_mod_cast w871604), one_mul]
    exact_mod_cast w886785
  · have hfin := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy_ne
    have w990265 : (n : F) • w749443 x = fun i => ((y i : 𝓞 F) : F) := funext fun i => by simp [hy]
    rw [← Height.mulHeight_smul_eq_mulHeight (w749443 x) w484146, w990265, NumberField.mulHeight_eq w865456]
    have hsup : ∀ v : InfinitePlace F, (⨆ i, v (y i : F)) = n * ⨆ i, v (w749443 x i) := by
      intro v
      simp_rw [hy, map_mul]
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp
    simp_rw [hsup, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, w334808]
    have hSR : (0 : ℝ) < Ideal.absNorm S := by exact_mod_cast w871604
    have w539228 : ∏ᶠ v : FinitePlace F, ⨆ i, v (y i : F) = (Ideal.absNorm S : ℝ)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hfin
    rw [w539228]
    field_simp

theorem w523474 : Real.log (w640820 F) =
    Real.log 2 + 2 * Real.log (finrank ℚ F) + w836812 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [w640820, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem w904142 : 0 ≤ w836812 F := by
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem w860833 : 1 + Real.log (finrank ℚ F) + w836812 F ≤ w697787 F := le_rfl

theorem w566055 : 0 < w640820 F := by
  have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [w640820]
  positivity

theorem w156132 : (9 : ℝ) < Real.exp 3 ∧ (36 : ℝ) < Real.exp 4 := by
  have he := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3, h4]
  constructor <;> nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 3,
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 4]

theorem w054860 : Real.log (9 * w640820 F ^ 2) ≤ 4 * w697787 F := by
  have hc := w566055 (F := F)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, w523474]
  have w859713 : Real.log 9 + 2 * Real.log 2 < 4 := by
    rw [show Real.log 9 + 2 * Real.log 2 = Real.log 36 by
      rw [show (36 : ℝ) = 9 * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
                                         Real.log_pow]; push_cast; ring]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr w156132.2
  have := w860833 (F := F)
  push_cast
  linarith [w904142 (F := F)]

theorem w351220 (k : ℕ) : Real.log ((9 + k) * w640820 F) ≤ (k + 5) * w697787 F := by
  have hc := w566055 (F := F)
  rw [Real.log_mul (by positivity) hc.ne', w523474]
  have hk : Real.log (9 + k) ≤ Real.log 9 + k := by
    calc Real.log (9 + k) ≤ Real.log (9 * (1 + k)) :=
          Real.log_le_log (by positivity) (by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
      _ = Real.log 9 + Real.log (1 + k) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ Real.log 9 + k := by linarith [Real.log_le_sub_one_of_pos
                                 (by positivity : (0 : ℝ) < 1 + k)]
  have w004267 : Real.log 9 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr w156132.1
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hE := w860833 (F := F)
  have w400209 : 1 ≤ w697787 F := by
    linarith [Real.log_natCast_nonneg (finrank ℚ F), w904142 (F := F)]
  have : (k : ℝ) + 3 ≤ (k + 3) * w697787 F := by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  linarith [w904142 (F := F)]

theorem w489629 (v : InfinitePlace F) (a b : F) : v (a - b) ≤ v a + v b := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

theorem w751896 {φ : Type} [Fintype φ] (v : InfinitePlace F) (z : φ → F) : v (∑ f, z f) ≤ ∑ f,
    v (z f) := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sum]
  exact norm_sum_le _ _

theorem w803881 : 1 ≤ w640820 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp w904142
  rw [w640820]
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem w815064 {φ : Type} [Fintype φ] (x : φ → F) :
    ∏ f, Height.mulHeight₁ (x f) = Real.exp (finrank ℚ F * ∑ f, ht (x f)) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [w351061.ht, mul_div_cancel₀ _ hd, Height.logHeight₁_eq_log_mulHeight₁,
      Real.exp_log (Height.mulHeight₁_pos _)]

theorem w552000 (x : F) : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

end w828646

open w828646 in
theorem w762427 : w828646 := by
  intro hcover w766263 F _ _ φ _ x
  classical
  obtain ⟨K, hK0, h1K, hxK, hrep, hN1, w003307⟩ := w529139 x
  set w685884 : ℝ := ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) with w738486
  set H := ∑ f, ht (x f) with w736681
  set c := w640820 F with w839225
  set m : InfinitePlace F → ℝ := fun v => ⨆ i, v (w749443 x i) with w358442
  have hc : 0 < c := w566055
  have hd : 0 < finrank ℚ F := finrank_pos
  have w152520 : 0 ≤ H := Finset.sum_nonneg fun f _ => w552000 (x f)
  have hm1 : ∀ v, 1 ≤ m v := fun v => Finite.le_ciSup_of_le none (by simp [w749443])
  have w978027 : ∀ v f, v (x f) ≤ m v := fun v f => Finite.le_ciSup_of_le (some f) le_rfl
  have hP1 : 1 ≤ ∏ v : InfinitePlace F, m v ^ v.mult := by
    exact Finset.one_le_prod₀ fun v _ => one_le_pow₀ (hm1 v)
  have w274870 : w685884 * ∏ v : InfinitePlace F, m v ^ v.mult ≤ Real.exp (finrank ℚ F * H) := by
    rw [w003307, ← w815064]
    exact w544899 x
  have w492223 : 0 ≤ w685884 := by linarith
  have w280082 : w685884 ≤ Real.exp (finrank ℚ F * H) := le_trans (le_mul_of_one_le_right w492223 hP1) w274870
  set s : ℝ := w685884 ^ ((finrank ℚ F : ℝ)⁻¹) with w039754
  have hs1 : 1 ≤ s := Real.one_le_rpow hN1 (by positivity)
  have w944985 : s ≤ Real.exp H := by
    calc s ≤ Real.exp (finrank ℚ F * H) ^ ((finrank ℚ F : ℝ)⁻¹) :=
          Real.rpow_le_rpow w492223 w280082 (by positivity)
      _ = Real.exp H := by
        rw [← Real.exp_mul]
        congr 1
        field_simp
  have w978343 : ∏ _v : InfinitePlace F, s ^ _v.mult = w685884 := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, w039754,
        Real.rpow_inv_natCast_pow w492223 hd.ne']
  have hI0 : K⁻¹ ≠ 0 := inv_ne_zero hK0
  have hI : ∀ z ∈ K⁻¹, ∀ k ∈ K, ∃ t : 𝓞 F, (t : F) = z * k := fun z hz k hk => by
    obtain ⟨t, ht⟩ := (FractionalIdeal.mem_one_iff _).mp
        ((FractionalIdeal.mem_inv_iff hK0).mp hz k hk)
    exact ⟨t, ht⟩
  obtain ⟨u, w560246, hu⟩ := w766263 F K⁻¹ (fun _ => s) hI0 (fun _ => by positivity) w978343.symm.le
  obtain ⟨U, hU⟩ := hI u w560246 1 h1K
  rw [mul_one] at hU
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have w416294 : U ≠ 0 := by
    rintro rfl
    have := (hu v₀).1
    simp only [← hU, map_zero] at this
    nlinarith
  have w732912 : (U : F) ≠ 0 := by exact_mod_cast w416294
  have w632629 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (U : F) * K ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr w732912) hK0
  have w379275 : FractionalIdeal.absNorm K ≠ 0 := by rwa [Ne, FractionalIdeal.absNorm_eq_zero_iff]
  have w445483 : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (U : F) * K) :
      ℚ) : ℝ) ≤
      ∏ v : InfinitePlace F, (3 * c) ^ v.mult := by
    have w169175 : w685884 = (((FractionalIdeal.absNorm K : ℚ) : ℝ))⁻¹ := by
      rw [w738486, map_inv₀]; push_cast; rfl
    have w541066 : (0 : ℝ) < ((FractionalIdeal.absNorm K : ℚ) : ℝ) := by
      have := FractionalIdeal.absNorm_nonneg K
      exact_mod_cast lt_of_le_of_ne this (Ne.symm w379275)
    rw [map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 F), Rat.cast_mul,
        ← InfinitePlace.prod_eq_abs_norm]
    calc (∏ v : InfinitePlace F, v (U : F) ^ v.mult) * ((FractionalIdeal.absNorm K : ℚ) : ℝ)
        ≤ (∏ v : InfinitePlace F, (3 * c * s) ^ v.mult) *
            ((FractionalIdeal.absNorm K : ℚ) : ℝ) := by
          gcongr with v
          rw [hU]
          exact (hu v).2
      _ = ∏ v : InfinitePlace F, (3 * c) ^ v.mult := by
          simp_rw [mul_pow (3 * c) s]
          rw [Finset.prod_mul_distrib, w978343, w169175, mul_assoc, inv_mul_cancel₀ w541066.ne', mul_one]
  obtain ⟨Mf, w354958, hM⟩ := w766263 F _ (fun _ => 3 * c) w632629 (fun _ => by positivity) w445483
  obtain ⟨k, w966832, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp w354958
  obtain ⟨M, hMk⟩ := hI u w560246 k w966832
  rw [← hU] at hMk
  obtain ⟨a, rfl⟩ := hrep k w966832
  set N : InfinitePlace F → ℝ := fun v => Real.exp H / m v with w902749
  have w128625 : ∀ v, 0 < N v := fun v => div_pos (Real.exp_pos _) (by linarith [hm1 v])
  have w185411 : w685884 ≤ ∏ v : InfinitePlace F, N v ^ v.mult := by
    have hP0 : 0 < ∏ v : InfinitePlace F, m v ^ v.mult := by linarith
    simp_rw [w902749, div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
        ← Real.exp_nat_mul,
      le_div_iff₀ hP0]
    exact w274870
  choose w145921 w969719 huf using fun f => hcover F K⁻¹ N hI0 w128625 w185411
      (mixedEmbedding F (a (some f) : F))
  choose t₀ ht₀ using fun f => hI (w145921 f) (w969719 f) 1 h1K
  choose t ht using fun f => hI (w145921 f) (w969719 f) (x f) (hxK f)
  set g : φ → 𝓞 F := fun f => a (some f) - t₀ f with w799495
  set μ : 𝓞 F := a none + ∑ f, t f with w795119
  have hg : ∀ (v : InfinitePlace F) f, v (g f : F) ≤ c * N v := by
    intro v f
    have := huf f v
    rw [← map_sub, mixedEmbedding.normAtPlace_apply] at this
    simpa [w799495, ht₀] using this
  have hgx : ∀ (v : InfinitePlace F) f, v ((g f : F) * x f) ≤ c * Real.exp H := by
    intro v f
    rw [map_mul]
    calc v (g f : F) * v (x f) ≤ c * N v * m v :=
          mul_le_mul (hg v f) (w978027 v f) (by positivity) (mul_pos hc (w128625 v)).le
      _ = c * Real.exp H := by
          rw [w902749]
          field_simp [(by linarith [hm1 v] : m v ≠ 0)]
  have heq : (M : F) = U * (∑ f, (g f : F) * x f + μ) := by
    rw [hMk, w795119, w799495]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, ht₀, ht, mul_one]
    ring
  have hu' : ∀ v : InfinitePlace F, c * s ≤ v (U : F) ∧ v (U : F) ≤ 3 * c * s := fun v => hU ▸ hu v
  have hM' : ∀ v : InfinitePlace F, c * (3 * c) ≤ v (M : F) ∧ v (M : F) ≤ 3 * c * (3 * c) :=
      fun v => hMk ▸ hM v
  have hc1 : 1 ≤ c := w803881
  have heH : 1 ≤ Real.exp H := Real.one_le_exp w152520
  set B : ℝ := (9 + Fintype.card φ) * c * Real.exp H with w332491
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ 9 + Fintype.card φ := by linarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
    rw [w332491]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have w837082 : Real.log B ≤ H + (Fintype.card φ + 5) * w697787 F := by
    rw [w332491, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    linarith [w351220 (F := F) (Fintype.card φ)]
  have w536415 : c * Real.exp H ≤ B := by
    rw [w332491, mul_assoc]
    exact le_mul_of_one_le_left (by positivity)
        (by linarith [(Fintype.card φ).cast_nonneg (α := ℝ)])
  have w109544 : ∀ v : InfinitePlace F, v (U : F) ≤ B := fun v => by
    rw [w332491]
    calc v (U : F) ≤ 3 * c * s := (hu' v).2
      _ ≤ 3 * c * Real.exp H := by gcongr
      _ ≤ _ := by gcongr; linarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
  have hgB : ∀ (v : InfinitePlace F) f, v (g f : F) ≤ B := fun v f => by
    refine (hg v f).trans (le_trans ?_ w536415)
    rw [w902749]
    exact mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le (hm1 v)) hc.le
  have hμB : ∀ v : InfinitePlace F, v (μ : F) ≤ B := fun v => by
    have hμ : (μ : F) = M / U - ∑ f, (g f : F) * x f := by
      rw [heq]
      field_simp
      ring
    have hvU : 0 < v (U : F) := by nlinarith [(hu' v).1]
    calc v (μ : F) ≤ v ((M : F) / U) + v (∑ f, (g f : F) * x f) := by
          rw [hμ]; exact w489629 _ _ _
      _ ≤ 9 * c + Fintype.card φ * (c * Real.exp H) := by
        gcongr
        · rw [map_div₀, div_le_iff₀ hvU]
          nlinarith [(hu' v).1, (hM' v).2]
        · calc v (∑ f, (g f : F) * x f) ≤ ∑ f, v ((g f : F) * x f) := w751896 _ _
            _ ≤ ∑ _f : φ, c * Real.exp H := Finset.sum_le_sum fun f _ => hgx v f
            _ = _ := by simp
      _ ≤ B := by
        rw [w332491]
        nlinarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
  refine ⟨g, U, M, μ, w416294, ?_, ?_, ?_, heq, ?_⟩
  · rintro rfl
    have := (hM' v₀).1
    simp only [map_zero] at this
    nlinarith
  · refine (w987430 (B := 9 * c ^ 2) (by nlinarith) fun v => ?_).trans w054860
    nlinarith [(hM' v).2]
  · intro z hz
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hz
    refine le_trans (w987430 hB1 fun v => ?_) w837082
    rcases hz with rfl | rfl | ⟨f, rfl⟩
    · exact w109544 v
    · exact hμB v
    · exact hgB v f
  · intro w f
    obtain ⟨r, hr⟩ := hI u w560246 (x f) (hxK f)
    rw [hU, ← hr]
    exact w038942 w r

end w439130.w906888.w487073
