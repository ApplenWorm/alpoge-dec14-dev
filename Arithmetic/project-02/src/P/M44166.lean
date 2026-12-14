import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Data.Int.Star
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import P.M19748

section

open Module NumberField IntermediateField
open scoped WithZero
noncomputable section
namespace w403962.w738372

abbrev w481216 := AlgebraicClosure ℚ

end w403962.w738372

end

end

namespace w403962.w738372

open Height NumberField AdmissibleAbsValues

section
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] {ι κ : Type} [Fintype ι]
  [Fintype κ]

omit [Fintype ι] in
theorem w327137 (x : ι → K) :
    ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult = ∏ φ : K →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← InfinitePlace.card_filter_mk_eq, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun φ hφ => ?_
  rw [← (Finset.mem_filter.mp hφ).2]
  rfl

theorem w482351 [Algebra K M] (g : (K →+* ℂ) → ℝ) :
    ∏ φ : M →+* ℂ, g (φ.comp (algebraMap K M)) = (∏ ψ : K →+* ℂ, g ψ) ^ Module.finrank K M := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ fun φ : M →+* ℂ => φ.comp (algebraMap K M),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl fun φ hφ => congrArg g (Finset.mem_filter.mp hφ).2, Finset.prod_const]
  congr 1
  let _ : Algebra K ℂ := ψ.toAlgebra
  rw [← AlgHom.card K M ℂ, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  simp only [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun φ => { φ.1 with commutes' := fun r => DFunLike.congr_fun φ.2 r }
      invFun := fun φ => ⟨φ.toRingHom, RingHom.ext φ.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem w349150 {x : ι → 𝓞 K} (hx : x ≠ 0) :
    mulHeight (fun i => (x i : K)) * (Ideal.span (Set.range x)).absNorm =
      ∏ φ : K →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  have hx' : (fun i => (x i : K)) ≠ 0 := fun h => hx (funext fun i => by
    simpa using congrFun h i)
  rw [NumberField.mulHeight_eq hx', w327137, mul_assoc,
    mul_comm _ (_ : ℝ),
    mul_comm (finprod _), absNorm_mul_finprod_finitePlace_eq_one hx, one_mul]

theorem w836172 [Algebra K M] (z : ι → K) :
    mulHeight (fun i => algebraMap K M (z i)) = mulHeight z ^ Module.finrank K M := by
  rcases eq_or_ne z 0 with rfl | hz
  · simpa using mulHeight_zero
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) z
  choose x hx' using hb
  have w277002 : ((b : 𝓞 K) : K) ≠ 0 := by simpa using nonZeroDivisors.coe_ne_zero b
  have ex : (fun i => (x i : K)) = ((b : 𝓞 K) : K) • z := funext fun i => hx' i
  have hx : x ≠ 0 := fun h => smul_ne_zero w277002 hz (by rw [← ex, h]; rfl)
  let y : ι → 𝓞 M := fun i => algebraMap (𝓞 K) (𝓞 M) (x i)
  have hy : y ≠ 0 := fun h => hx (funext fun i => FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M)
    ((congrFun h i).trans (map_zero _).symm))
  have w445233 : (fun i => (y i : M)) = algebraMap K M (b : 𝓞 K) • fun i => algebraMap K M (z i) :=
    funext fun i => (congrArg (algebraMap K M) (congrFun ex i)).trans (map_mul _ _ _)
  have h1 := w349150 hx
  have h2 := w349150 hy
  have e : Ideal.span (Set.range y) = (Ideal.span (Set.range x)).map (algebraMap (𝓞 K) (𝓞 M)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [e, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 M) M, w445233,
    mulHeight_smul_eq_mulHeight _ (by simpa using w277002)] at h2
  rw [ex, mulHeight_smul_eq_mulHeight _ w277002] at h1
  have h3 := w482351 (M := M) fun ψ : K →+* ℂ => ⨆ i, ‖ψ (x i)‖
  have n0 : ((Ideal.span (Set.range x)).absNorm : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    exact fun h => hx (funext fun i => h _ ⟨i, rfl⟩)
  refine mul_right_cancel₀ (pow_ne_zero (Module.finrank K M) n0) ?_
  rw [← mul_pow, h1, ← h3, ← Nat.cast_pow, h2]
  rfl

theorem w569378 (f : K →+* M) (z : ι → K) :
    logHeight (fun i => f (z i)) / Module.finrank ℚ M =
    logHeight z / Module.finrank ℚ K := by
  let _ : Algebra K M := f.toAlgebra
  have h1 : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have h2 : (Module.finrank ℚ M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [div_eq_div_iff h2 h1, ← Module.finrank_mul_finrank ℚ K M, logHeight_eq_log_mulHeight,
    logHeight_eq_log_mulHeight, show (fun i => f (z i)) = fun i => algebraMap K M (z i) from rfl,
    w836172, Real.log_pow]
  push_cast
  ring

theorem w635684 (f : K →+* M) (z : K) :
    logHeight₁ (f z) / Module.finrank ℚ M = logHeight₁ z / Module.finrank ℚ K := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← w569378 f]
  congr 2
  funext i
  fin_cases i <;> simp

theorem w727864 {K ι : Type*} [Field K] [Height.AdmissibleAbsValues K]
    [Finite ι] {x : ι → K}
    (hx : x ≠ 0) : (fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine (Set.finite_iUnion fun j : {j // x j ≠ 0} =>
    Height.AdmissibleAbsValues.hasFiniteMulSupport j.2).subset fun v w573381 => by_contra fun c => w573381 ?_
  have e (j) (h : x j ≠ 0) : v.val (x j) = 1 :=
    by_contra fun n => c (Set.mem_iUnion.2 ⟨⟨j, h⟩, n⟩)
  have : Nonempty ι := ⟨i⟩
  refine le_antisymm (ciSup_le fun j => ?_) (Finite.le_ciSup_of_le i (e i hi).ge)
  by_cases h : x j = 0
  · simp [h]
  · exact (e j h).le

theorem w519088 {x : ι → K} {y : κ → K} (hy : y ≠ 0) {N : ℝ} (hN : 1 ≤ N)
    (h₁ : ∀ (v : AbsoluteValue K ℝ) i, v (x i) ≤ N * ⨆ j, v (y j))
    (h₂ : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∀ i, v (x i) ≤ ⨆ j, v (y j)) :
    logHeight x ≤ Module.finrank ℚ K * Real.log N + logHeight y := by
  have w314287 : 0 < N := zero_lt_one.trans_le hN
  rcases eq_or_ne x 0 with rfl | hx
  · rw [logHeight_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN)) (logHeight_nonneg _)
  have : Nonempty ι := (Function.ne_iff.1 hx).nonempty
  rw [← Real.log_pow, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_mul (by positivity) (mulHeight_ne_zero _), ← totalWeight_eq_finrank]
  refine Real.log_le_log (mulHeight_pos _) ?_
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hy, ← mul_assoc]
  refine mul_le_mul ?_ (finprod_le_finprod₀ (w727864 ‹_›)
    (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (w727864 ‹_›)
    fun v => ciSup_le (h₂ _ (isNonarchimedean _ v.2)))
    (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (mul_nonneg (by positivity)
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _))
  rw [← Multiset.prod_replicate, totalWeight, ← Multiset.map_const', ← Multiset.prod_map_mul]
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
    fun v _ => ciSup_le (h₁ v)

end

end w403962.w738372

section

namespace w403962.w738372

open Height NumberField

variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]

theorem w106544 {z : K} (hz : IsIntegral ℤ z) {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ φ : K →+* ℂ, ‖φ z‖ ≤ C) : mulHeight₁ z ≤ C ^ Module.finrank ℚ K := by
  rw [NumberField.mulHeight₁_eq]
  have h1 : ∏ᶠ v : FinitePlace K, max (v z) 1 = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun v => max_eq_right ?_
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal (⟨z, hz⟩ : 𝓞 K)
  rw [h1, mul_one, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun v _ => by positivity) fun v _ => ?_
  refine pow_le_pow_left₀ (by positivity) (max_le ?_ hC) _
  rw [← InfinitePlace.norm_embedding_eq]
  exact h _

theorem w900934 {z : K} {d : ℕ} (hd : d ≠ 0) {C : ℝ} (hC : 1 ≤ C) (w385885 : (d : ℝ) ≤ C)
    (hz : IsIntegral ℤ (d * z)) (h : ∀ φ : K →+* ℂ, ‖φ z‖ ≤ C) :
    mulHeight₁ z ≤ C ^ (3 * Module.finrank ℚ K) := by
  have h1 : mulHeight₁ (d : K) ≤ C ^ Module.finrank ℚ K :=
    w106544 (isIntegral_natCast d) hC fun φ => by simpa using w385885
  have h2 : mulHeight₁ (d * z : K) ≤ (C * C) ^ Module.finrank ℚ K :=
    w106544 hz (one_le_mul_of_one_le_of_one_le hC hC) fun φ => by
      rw [map_mul, norm_mul]
      exact mul_le_mul (by simpa using w385885) (h φ) (norm_nonneg _) (by linarith)
  have hd' : (d : K) ≠ 0 := by exact_mod_cast hd
  calc mulHeight₁ z = mulHeight₁ ((d : K)⁻¹ * (d * z)) := by rw [inv_mul_cancel_left₀ hd']
    _ ≤ mulHeight₁ (d : K)⁻¹ * mulHeight₁ (d * z : K) := mulHeight₁_mul_le _ _
    _ ≤ C ^ Module.finrank ℚ K * (C * C) ^ Module.finrank ℚ K := by
        rw [mulHeight₁_inv]
        exact mul_le_mul h1 h2 (mulHeight₁_nonneg _) (by positivity)
    _ = _ := by rw [← mul_pow, pow_mul]; congr 1; ring

end w403962.w738372

namespace w403962.w738372

open Height NumberField Polynomial Module
open scoped IntermediateField

variable {K : Type} [Field K] [NumberField K] {n B : ℕ}

theorem w430253 {a : K} (ha : IsIntegral ℤ a) (hn : finrank ℚ K ≤ n) :
    (minpoly ℤ a).natDegree ≤ n := by
  have := minpoly.natDegree_le (A := ℚ) a
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, (minpoly.monic ha).natDegree_map] at this
  exact this.trans hn

theorem w013662 {a : K} (ha : IsIntegral ℤ a) (hn : finrank ℚ K ≤ n) (hB : 1 ≤ B)
    (h : ∀ φ : K →+* ℂ, ‖φ a‖ ≤ B) (i : ℕ) : ((minpoly ℤ a).coeff i).natAbs ≤ (B * 2) ^ n := by
  have h1 := Embeddings.coeff_bdd_of_norm_le h i
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, coeff_map, eq_intCast,
    Int.norm_cast_rat, Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
    max_eq_left (by exact_mod_cast hB)] at h1
  have h2 : ((minpoly ℤ a).coeff i).natAbs ≤
      B ^ finrank ℚ K * (finrank ℚ K).choose (finrank ℚ K / 2) := by exact_mod_cast h1
  rw [mul_pow]
  exact h2.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hB hn)
    ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hn)))

theorem w230622 {g : ℤ[X]} (h0 : g ≠ 0) (h : ∀ i, (g.coeff i).natAbs ≤ n) {z : ℂ}
    (hz : aeval z g = 0) : ‖z‖ ≤ (n + 1 : ℕ) := by
  have h1 : g.map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 h0
  have h2 : (g.map (algebraMap ℤ ℂ)).IsRoot z := by rwa [IsRoot.def, eval_map_algebraMap]
  have h3 := h2.norm_lt_cauchyBound h1
  have h4 : cauchyBound (g.map (algebraMap ℤ ℂ)) ≤ n + 1 := by
    rw [cauchyBound]
    gcongr
    refine (div_le_self zero_le ?_).trans (Finset.sup_le fun i _ => ?_)
    · rw [leadingCoeff_map_of_injective (algebraMap ℤ ℂ).injective_int, ← NNReal.coe_le_coe]
      have := Int.one_le_abs (leadingCoeff_ne_zero.2 h0)
      simp only [eq_intCast, NNReal.coe_one, coe_nnnorm, Complex.norm_intCast]
      exact_mod_cast this
    · rw [← NNReal.coe_le_coe]
      simp only [coeff_map, eq_intCast, coe_nnnorm, Complex.norm_intCast, NNReal.coe_natCast]
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast h i
  exact_mod_cast (h3.le.trans h4)

omit [NumberField K] in
theorem w717577 {g : ℤ[X]} (h0 : g ≠ 0) (h : ∀ i,
    (g.coeff i).natAbs ≤ n) {z : K}
    (hz : aeval z g = 0) : ∃ d : ℕ, d ≠ 0 ∧ d ≤ n ∧ IsIntegral ℤ (d * z) ∧
      ∀ φ : K →+* ℂ, ‖φ z‖ ≤ (n + 1 : ℕ) := by
  refine ⟨g.leadingCoeff.natAbs, Int.natAbs_ne_zero.2 (leadingCoeff_ne_zero.2 h0), h _, ?_,
    fun φ => w230622 h0 h ?_⟩
  · have h1 := isIntegral_leadingCoeff_smul g z hz
    rw [zsmul_eq_mul] at h1
    rw [← Int.cast_natCast]
    rcases Int.natAbs_eq g.leadingCoeff with h2 | h2
    · rwa [← h2]
    · rw [h2] at h1
      simpa using h1.neg
  · have := aeval_algHom_apply φ.toIntAlgHom z g
    simpa [hz] using this

theorem w262495 {a : K} (ha : IsIntegral ℤ a) (hg : ℚ⟮a⟯ = ⊤)
    (hn : finrank ℚ K ≤ n) (hB : 1 ≤ B)
    (h : ∀ φ : K →+* ℂ, ‖φ a‖ ≤ B) :
    (discr K).natAbs ≤ (((n + 1) * ((B * 2) ^ n * (n + 1) * B ^ n)) ^ n) ^ n := by
  let x : 𝓞 K := ⟨a, ha⟩
  have h1 := aeval_derivative_mem_differentIdeal ℤ ℚ K x (by
    change Algebra.adjoin ℚ {a} = ⊤
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic a), hg]
    rfl)
  have h2 : minpoly ℤ x = minpoly ℤ a := (minpoly.algebraMap_eq RingOfIntegers.coe_injective x).symm
  rw [h2] at h1
  set y := aeval x (derivative (minpoly ℤ a)) with hy
  have h3 : (y : K) = aeval a (derivative (minpoly ℤ a)) :=
    (aeval_algebraMap_apply K x _).symm
  have h4 : (y : K) ≠ 0 := by
    have := (Algebra.IsSeparable.isSeparable ℚ a).aeval_derivative_ne_zero (minpoly.aeval ℚ a)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, derivative_map,
      aeval_map_algebraMap, ← h3] at this
  set C := (n + 1) * ((B * 2) ^ n * (n + 1) * B ^ n) with hC
  have w821773 : 1 ≤ C := Nat.pos_of_ne_zero (by positivity)
  have h5 : ∀ φ : K →+* ℂ, ‖φ y‖ ≤ C := fun φ => by
    rw [h3, aeval_eq_sum_range' (n := n + 1)
      (Nat.lt_succ_of_le ((natDegree_derivative_le _).trans
        ((Nat.sub_le _ _).trans (w430253 ha hn)))), map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (((B * 2) ^ n * (n + 1) * B ^ n : ℕ) : ℝ) fun i hi => ?_).trans (by simp [hC]))
    have hi : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    have w911673 : ((|(minpoly ℤ a).coeff (i + 1)| : ℤ) : ℝ) ≤ ((B * 2) ^ n : ℕ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast w013662 ha hn hB h (i + 1)
    rw [coeff_derivative, zsmul_eq_mul, map_mul, map_intCast, map_pow, norm_mul, norm_pow,
      Complex.norm_intCast, Int.cast_mul, abs_mul, ← Int.cast_abs, Nat.cast_mul, Nat.cast_mul]
    refine mul_le_mul (mul_le_mul w911673 ?_ (abs_nonneg _) (by positivity)) ?_ (by positivity)
      (by positivity)
    · rw [abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_le_succ hi
    · rw [Nat.cast_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (h φ) _).trans
        (pow_le_pow_right₀ (by exact_mod_cast hB) hi)
  have w911673 := w106544 y.isIntegral_coe (by exact_mod_cast w821773) h5
  obtain ⟨d, hd, hle, hint⟩ := exists_nat_le_mulHeight₁ (y : K)⁻¹
  rw [mulHeight₁_inv] at hle
  have h7 : d ≤ C ^ n := by
    have : d ≤ C ^ finrank ℚ K := by exact_mod_cast hle.trans w911673
    exact this.trans (Nat.pow_le_pow_right w821773 hn)
  have w376869 : (d : 𝓞 K) = y * ⟨_, hint⟩ := by
    apply RingOfIntegers.ext
    change ((d : 𝓞 K) : K) = y * (d * (y : K)⁻¹)
    rw [show ((d : 𝓞 K) : K) = d from map_natCast (algebraMap (𝓞 K) K) d]
    field_simp
  have w004267 := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).2 (w376869 ▸ Ideal.mul_mem_right _ _ h1 :
      (d : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K)))
  rw [absNorm_differentIdeal K, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at w004267
  exact (Nat.le_of_dvd (by positivity) w004267).trans ((Nat.pow_le_pow_left h7 _).trans
    (Nat.pow_le_pow_right (by positivity) hn))

open MeasureTheory mixedEmbedding InfinitePlace NNReal ENNReal in
theorem w016181 {N : ℕ} (hn : finrank ℚ K ≤ n)
    (hN : (discr K).natAbs ≤ N) :
    ∃ a : K, IsIntegral ℤ a ∧ ℚ⟮a⟯ = ⊤ ∧ ∀ φ : K →+* ℂ, ‖φ a‖ ≤ (N * 2 ^ n + 2 : ℕ) := by
  let b : ℝ≥0 := (N * 2 ^ n + 1 : ℕ)
  have h0 : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hb : minkowskiBound K 1 < b := by
    have h1 : ((N : ℝ≥0) * 2 ^ n) < b := by simp [b]
    refine lt_of_le_of_lt ?_ (coe_lt_coe.mpr h1)
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one,
      ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis,
      coe_mul, ENNReal.coe_pow, coe_ofNat, ← one_mul ((N : ℝ≥0) : ℝ≥0∞)]
    gcongr
    · exact pow_le_one₀ (by positivity) (by simp)
    · rw [NNReal.sqrt_le_iff_le_sq, ← NNReal.coe_le_coe, coe_nnnorm, Int.norm_eq_abs,
        ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have : (discr K).natAbs ≤ N ^ 2 := by nlinarith
      exact_mod_cast this
    · exact one_le_two
  have hb1 : (b : ℝ) + 1 = (N * 2 ^ n + 2 : ℕ) := by simp [b]; ring
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  rcases isReal_or_isComplex w with hw | hw
  · obtain ⟨a, h1, h2⟩ := exists_primitive_element_lt_of_isReal K hw (B := b) (hb.trans_le (by
      exact le_mul_of_one_le_left zero_le (mod_cast one_le_convexBodyLTFactor K)))
    refine ⟨a, a.isIntegral_coe, h1, (le_iff_le _ _).1 fun w => (h2 w).le.trans ?_⟩
    rw [← hb1, NNReal.coe_max]
    exact max_le (by linarith) (by simp)
  · obtain ⟨a, h1, h2⟩ := exists_primitive_element_lt_of_isComplex K hw (B := b) (hb.trans_le (by
      exact le_mul_of_one_le_left zero_le (mod_cast one_le_convexBodyLT'Factor K)))
    refine ⟨a, a.isIntegral_coe, h1, (le_iff_le _ _).1 fun w => (h2 w).le.trans ?_⟩
    rw [← hb1]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [b.2]⟩

end w403962.w738372

end
