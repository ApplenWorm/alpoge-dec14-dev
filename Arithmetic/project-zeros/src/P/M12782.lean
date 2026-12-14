module
public import Mathlib

@[expose] public section

open NumberField

namespace w883580.Field

variable (L : Type*) [Field L] [NumberField L]

open NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory in
theorem w895513 :
    ∃ c : ℝ, 0 < c ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∃ α ∈ 𝔞, α ≠ 0 ∧
      ∀ w : InfinitePlace L,
        w (α : L) < c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  classical
  have hd : 0 < Module.finrank ℚ L := Module.finrank_pos
  set V : ENNReal := volume (ZSpan.fundamentalDomain (latticeBasis L)) *
    2 ^ Module.finrank ℝ (mixedSpace L) with w794312
  have hV : V ≠ ⊤ := (ENNReal.mul_lt_top (ZSpan.fundamentalDomain_isBounded _).measure_lt_top
    (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)).ne
  set lam : ℝ := V.toReal + 1 with w605702
  have w740422 : 0 < lam := by positivity
  refine ⟨lam ^ ((1 : ℝ) / Module.finrank ℚ L), by positivity, fun 𝔞 w197232 => ?_⟩
  have hN : 0 < (Ideal.absNorm 𝔞 : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using w197232)
  let J : nonZeroDivisors (Ideal (𝓞 L)) := ⟨𝔞, mem_nonZeroDivisors_of_ne_zero w197232⟩
  let t : NNReal := ⟨(lam * Ideal.absNorm 𝔞) ^ ((1 : ℝ) / Module.finrank ℚ L), by positivity⟩
  have ht : (t : ℝ) = lam ^ ((1 : ℝ) / Module.finrank ℚ L) *
      (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) :=
    Real.mul_rpow w740422.le hN.le
  have htd : (t : ℝ) ^ Module.finrank ℚ L = lam * Ideal.absNorm 𝔞 := by
    change ((lam * Ideal.absNorm 𝔞) ^ ((1 : ℝ) / Module.finrank ℚ L)) ^ Module.finrank ℚ L = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
      inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  obtain ⟨_, ⟨α, hα, rfl⟩, w713276, hlt⟩ :=
    exists_ne_zero_mem_ideal_lt L (FractionalIdeal.mk0 L J) (f := fun _ => t) (by
      rw [convexBodyLT_volume, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
        FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, mul_assoc, ← w794312,
        Finset.prod_pow_eq_pow_sum, sum_mult_eq]
      rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.coe_mul,
        ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by
          rw [NNReal.coe_mul, NNReal.coe_pow, htd]
          exact mul_pos (by exact_mod_cast (convexBodyLTFactor_ne_zero L).bot_lt) (by positivity))]
      have h1 : (1 : ℝ) ≤ convexBodyLTFactor L := by exact_mod_cast one_le_convexBodyLTFactor L
      have w513829 : ((Ideal.absNorm (J : Ideal (𝓞 L)) : ℚ) : ℝ) = Ideal.absNorm 𝔞 := by
        simp [J]
      rw [w513829, NNReal.coe_mul, NNReal.coe_pow, htd, w605702]
      have hV0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
      have h2 : (V.toReal + 1) * Ideal.absNorm 𝔞 ≤
          convexBodyLTFactor L * ((V.toReal + 1) * Ideal.absNorm 𝔞) :=
        le_mul_of_one_le_left (by positivity) h1
      nlinarith)
  refine ⟨α, hα, fun h => w713276 (by simp [h]), fun w => ?_⟩
  rw [← ht]
  exact hlt w

theorem w661543 (𝔟 : Ideal (𝓞 L)) (w028456 : 𝔟 ≠ ⊥) :
    ∃ b : Fin (Module.finrank ℚ L) → 𝓞 L, (∀ i, b i ∈ 𝔟) ∧
      Submodule.span ℤ (Set.range b) = 𝔟.restrictScalars ℤ := by
  let b₀ := Module.finBasisOfFinrankEq ℤ (𝓞 L) (RingOfIntegers.rank L)
  let B := Ideal.selfBasis b₀ 𝔟 w028456
  refine ⟨fun i => (B i : 𝓞 L), fun i => (B i).2, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (B i).2
  · intro x hx
    change ((⟨x, hx⟩ : 𝔟) : 𝓞 L) ∈ _
    rw [← B.sum_repr ⟨x, hx⟩, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Submodule.coe_smul_of_tower]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem w130568 (n : ℕ) :
    ∃ K : ℝ, ∀ 𝔟 : Ideal (𝓞 L), 𝔟 ≠ ⊥ → Ideal.absNorm 𝔟 ≤ n →
      ∃ b : Fin (Module.finrank ℚ L) → 𝓞 L, (∀ i, b i ∈ 𝔟) ∧
        Submodule.span ℤ (Set.range b) = 𝔟.restrictScalars ℤ ∧ ∀ i, house (b i : L) ≤ K := by
  have key : ∀ 𝔟 : Ideal (𝓞 L), ∃ K : ℝ, 𝔟 ≠ ⊥ →
      ∃ b : Fin (Module.finrank ℚ L) → 𝓞 L, (∀ i, b i ∈ 𝔟) ∧
        Submodule.span ℤ (Set.range b) = 𝔟.restrictScalars ℤ ∧ ∀ i, house (b i : L) ≤ K := by
    intro 𝔟
    by_cases w028456 : 𝔟 = ⊥
    · exact ⟨0, fun h => (h w028456).elim⟩
    obtain ⟨b, hb, w477261⟩ := w661543 L 𝔟 w028456
    exact ⟨∑ i, house (b i : L), fun _ => ⟨b, hb, w477261, fun i =>
      Finset.single_le_sum (f := fun i => house (b i : L)) (fun j _ => house_nonneg _)
        (Finset.mem_univ i)⟩⟩
  choose w871030 hKf using key
  obtain ⟨K, hK⟩ := ((Ideal.finite_setOfPred_absNorm_le n).image w871030).bddAbove
  refine ⟨K, fun 𝔟 w028456 hn => ?_⟩
  obtain ⟨b, hb, w477261, hh⟩ := hKf 𝔟 w028456
  exact ⟨b, hb, w477261, fun i => (hh i).trans (hK ⟨𝔟, hn, rfl⟩)⟩

theorem w836500 {α : 𝓞 L} {r : ℝ}
    (hα : ∀ w : InfinitePlace L, w (α : L) ≤ r) {𝔞 𝔠 : Ideal (𝓞 L)}
    (h : Ideal.span {α} = 𝔞 * 𝔠) :
    (Ideal.absNorm 𝔞 : ℝ) * Ideal.absNorm 𝔠 ≤ r ^ Module.finrank ℚ L := by
  have h1 : (Ideal.absNorm 𝔞 : ℝ) * Ideal.absNorm 𝔠 =
      ∏ w : InfinitePlace L, w (α : L) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Nat.cast_mul, ← map_mul, ← h,
      Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
    simp [Nat.cast_natAbs]
  rw [h1, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _)
    (fun w _ => pow_le_pow_left₀ (apply_nonneg w _) (hα w) _)

theorem w935794 (y : 𝓞 L) (i : Module.Free.ChooseBasisIndex ℤ (𝓞 L)) :
    |((RingOfIntegers.basis L).repr y i : ℝ)| ≤
      ‖LinearMap.toContinuousLinearMap ((canonicalEmbedding.latticeBasis L).coord i)‖ *
        house (y : L) := by
  have h := (LinearMap.toContinuousLinearMap
    ((canonicalEmbedding.latticeBasis L).coord i)).le_opNorm (canonicalEmbedding L (y : L))
  rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    canonicalEmbedding.integralBasis_repr_apply, integralBasis_repr_apply] at h
  simpa [house] using h

theorem w073495 :
    ∃ C : ℝ, 0 < C ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ →
      ∃ b : Fin (Module.finrank ℚ L) → 𝓞 L, (∀ i, b i ∈ 𝔞) ∧
        Submodule.span ℤ (Set.range b) = 𝔞.restrictScalars ℤ ∧
        ∀ i, house (b i : L) ≤ C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  obtain ⟨c, hc, w159613⟩ := w895513 L
  have hd : 0 < Module.finrank ℚ L := Module.finrank_pos
  obtain ⟨K, hK⟩ :=
    w130568 L (⌈c ^ Module.finrank ℚ L⌉₊ ^ Module.finrank ℚ L)
  refine ⟨c * max K 1, by positivity, fun 𝔞 w197232 => ?_⟩
  have hN : 0 < (Ideal.absNorm 𝔞 : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using w197232)
  set r := c * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrd : r ^ Module.finrank ℚ L = c ^ Module.finrank ℚ L * Ideal.absNorm 𝔞 := by
    rw [hr, mul_pow, ← Real.rpow_natCast ((Ideal.absNorm 𝔞 : ℝ) ^ _), ← Real.rpow_mul hN.le,
      one_div, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  obtain ⟨α, w201800, hα0, w374401⟩ := w159613 𝔞 w197232
  have w787006 : house (α : L) ≤ r := by
    rw [house, canonicalEmbedding.norm_le_iff]
    exact fun φ => (w374401 (InfinitePlace.mk φ)).le
  obtain ⟨𝔠, w014629⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem 𝔞).mpr w201800)
  have hnorm := w836500 L (fun w => (w374401 w).le) w014629
  rw [hrd] at hnorm
  set k := Ideal.absNorm 𝔠 with hk
  have w356229 : (k : ℝ) ≤ c ^ Module.finrank ℚ L := by
    rw [mul_comm (c ^ _)] at hnorm
    exact le_of_mul_le_mul_left hnorm hN
  have w999132 : k ≤ ⌈c ^ Module.finrank ℚ L⌉₊ := by exact_mod_cast w356229.trans (Nat.le_ceil _)
  have w692062 : 𝔠 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at w014629
    exact hα0 w014629
  have w895601 : k ≠ 0 := by rwa [hk, Ne, Ideal.absNorm_eq_zero_iff]
  have w532320 : (k : 𝓞 L) ≠ 0 := by exact_mod_cast w895601
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr w895601
  have w344537 : (k : 𝓞 L) ∈ 𝔠 := Ideal.absNorm_mem 𝔠
  have hka : ∀ x ∈ 𝔞, ∃ y, α * y = k * x := by
    intro x hx
    have : x * k ∈ Ideal.span {α} := w014629 ▸ Ideal.mul_mem_mul hx w344537
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp this
    exact ⟨y, by rw [mul_comm α, hy, mul_comm]⟩
  let 𝔟 : Ideal (𝓞 L) :=
    Submodule.comap (LinearMap.mulLeft (𝓞 L) α) (Ideal.span {(k : 𝓞 L)} * 𝔞)
  have w773207 : ∀ y, y ∈ 𝔟 ↔ ∃ z ∈ 𝔞, (k : 𝓞 L) * z = α * y := fun y => by
    simp only [𝔟, Submodule.mem_comap, LinearMap.mulLeft_apply, Ideal.mem_span_singleton_mul]
  have w943747 : (k : 𝓞 L) ∈ 𝔟 := (w773207 _).mpr ⟨α, w201800, mul_comm _ _⟩
  have w417548 : 𝔟 ≠ ⊥ := fun h => w532320 (by rw [h] at w943747; exact (Submodule.mem_bot _).mp w943747)
  have w133350 : Ideal.absNorm 𝔟 ≤ ⌈c ^ Module.finrank ℚ L⌉₊ ^ Module.finrank ℚ L := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem 𝔟).mpr w943747)
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)) k,
      Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact (Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero w895601) _) h1).trans
      (Nat.pow_le_pow_left w999132 _)
  obtain ⟨b, w393865, w847326, w514821⟩ := hK 𝔟 w417548 w133350
  have hab : ∀ i, ∃ a ∈ 𝔞, (k : 𝓞 L) * a = α * b i := fun i => (w773207 _).mp (w393865 i)
  choose a w238189 hak using hab
  refine ⟨a, w238189, le_antisymm ?_ ?_, fun i => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact w238189 i
  · intro x hx
    obtain ⟨y, hy⟩ := hka x hx
    have w576707 : y ∈ Submodule.span ℤ (Set.range b) := by
      rw [w847326]
      exact (w773207 y).mpr ⟨x, hx, hy.symm⟩
    obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp w576707
    have hx' : (k : 𝓞 L) * x = (k : 𝓞 L) * ∑ i, m i • a i := by
      rw [← hy, ← hm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, mul_smul_comm, hak]
    rw [mul_left_cancel₀ w532320 hx']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have h1 := congrArg (fun z : 𝓞 L => (z : L)) (hak i)
    push_cast at h1
    calc house (a i : L) ≤ k * house (a i : L) := le_mul_of_one_le_left (house_nonneg _) w578897
      _ = house ((α : L) * b i) := by rw [← house_nat_mul, h1]
      _ ≤ house (α : L) * house (b i : L) := house_mul_le _ _
      _ ≤ r * max K 1 := mul_le_mul w787006 ((w514821 i).trans (le_max_left _ _)) (house_nonneg _) hr0
      _ = c * max K 1 * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
        rw [hr]; ring

theorem w654130 :
    ∃ C : ℝ, 0 < C ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L,
      ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
        house (y : L) ≤ C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  obtain ⟨C, hC, h1⟩ := w073495 L
  refine ⟨Module.finrank ℚ L * C, mul_pos (by exact_mod_cast Module.finrank_pos) hC,
    fun 𝔞 w197232 x => ?_⟩
  obtain ⟨b, w050932, w477261, w514821⟩ := h1 𝔞 w197232
  have w128625 : 0 < Ideal.absNorm 𝔞 := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have w374197 : (Ideal.absNorm 𝔞 : 𝓞 L) * x ∈ Submodule.span ℤ (Set.range b) := by
    rw [w477261]
    exact 𝔞.mul_mem_right x (Ideal.absNorm_mem 𝔞)
  obtain ⟨m, hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp w374197
  refine ⟨x - ∑ i, (m i / (Ideal.absNorm 𝔞 : ℤ)) • b i, ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact Submodule.sum_mem _ fun i _ => zsmul_mem (w050932 i) _
  set y := x - ∑ i, (m i / (Ideal.absNorm 𝔞 : ℤ)) • b i with hy
  have key : (Ideal.absNorm 𝔞 : L) * (y : L) =
      ∑ i, ((m i % (Ideal.absNorm 𝔞 : ℤ) : ℤ) : L) * (b i : L) := by
    have h : (Ideal.absNorm 𝔞 : 𝓞 L) * y =
        ∑ i, ((m i % (Ideal.absNorm 𝔞 : ℤ) : ℤ) : 𝓞 L) * b i := by
      rw [hy, mul_sub, ← hm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [zsmul_eq_mul, Int.emod_def]
      push_cast
      ring
    have h' := congrArg (fun z : 𝓞 L => (z : L)) h
    push_cast at h'
    exact h'
  have hsum : house ((Ideal.absNorm 𝔞 : L) * (y : L)) ≤ ∑ _i : Fin (Module.finrank ℚ L),
      (Ideal.absNorm 𝔞 : ℝ) * (C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) := by
    rw [key]
    refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast]
    have h0 : 0 ≤ m i % (Ideal.absNorm 𝔞 : ℤ) := Int.emod_nonneg _ (by exact_mod_cast w128625.ne')
    have hlt : m i % (Ideal.absNorm 𝔞 : ℤ) < Ideal.absNorm 𝔞 :=
      Int.emod_lt_of_pos _ (by exact_mod_cast w128625)
    have habs : ((|m i % (Ideal.absNorm 𝔞 : ℤ)| : ℤ) : ℝ) ≤ Ideal.absNorm 𝔞 := by
      rw [abs_of_nonneg h0]
      exact_mod_cast hlt.le
    exact mul_le_mul habs (w514821 i) (house_nonneg _) (Nat.cast_nonneg _)
  rw [house_nat_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN' : (0 : ℝ) < Ideal.absNorm 𝔞 := by exact_mod_cast w128625
  refine le_of_mul_le_mul_left (hsum.trans_eq ?_) hN'
  ring

theorem w212793 {κ : Type*} [Fintype κ] (ω : Module.Basis κ ℤ (𝓞 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ 𝔞 : Ideal (𝓞 L), 𝔞 ≠ ⊥ → ∀ x : 𝓞 L,
      ∃ y : 𝓞 L, x - y ∈ 𝔞 ∧
        ∀ j, (|ω.repr y j| : ℝ) ≤ C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by
  classical
  obtain ⟨C, hC, h2⟩ := w654130 L
  set E : ℝ := ∑ j, ∑ i, ‖LinearMap.toContinuousLinearMap
    ((canonicalEmbedding.latticeBasis L).coord i)‖ *
      |(ω.repr (RingOfIntegers.basis L i) j : ℝ)| with hE
  have w076856 : 0 ≤ E := by positivity
  refine ⟨(E + 1) * C, by positivity, fun 𝔞 w197232 x => ?_⟩
  obtain ⟨y, hxy, hy⟩ := h2 𝔞 w197232 x
  refine ⟨y, hxy, fun j => ?_⟩
  have hrep : ω.repr y j =
      ∑ i, (RingOfIntegers.basis L).repr y i * ω.repr (RingOfIntegers.basis L i) j := by
    conv_lhs => rw [← (RingOfIntegers.basis L).sum_repr y]
    simp only [map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  have w534835 : (ω.repr y j : ℝ) =
      ∑ i, ((RingOfIntegers.basis L).repr y i : ℝ) * (ω.repr (RingOfIntegers.basis L i) j : ℝ) := by
    exact_mod_cast hrep
  have hj : ∑ i, ‖LinearMap.toContinuousLinearMap
      ((canonicalEmbedding.latticeBasis L).coord i)‖ *
        |(ω.repr (RingOfIntegers.basis L i) j : ℝ)| ≤ E :=
    Finset.single_le_sum (f := fun j => ∑ i, ‖LinearMap.toContinuousLinearMap
      ((canonicalEmbedding.latticeBasis L).coord i)‖ *
        |(ω.repr (RingOfIntegers.basis L i) j : ℝ)|)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  calc |(ω.repr y j : ℝ)|
      ≤ ∑ i, |((RingOfIntegers.basis L).repr y i : ℝ)| *
          |(ω.repr (RingOfIntegers.basis L i) j : ℝ)| := by
        rw [w534835]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
    _ ≤ ∑ i, (‖LinearMap.toContinuousLinearMap
          ((canonicalEmbedding.latticeBasis L).coord i)‖ * house (y : L)) *
            |(ω.repr (RingOfIntegers.basis L i) j : ℝ)| :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (w935794 L y i) (abs_nonneg _)
    _ = (∑ i, ‖LinearMap.toContinuousLinearMap
          ((canonicalEmbedding.latticeBasis L).coord i)‖ *
            |(ω.repr (RingOfIntegers.basis L i) j : ℝ)|) * house (y : L) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (E + 1) * (C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) :=
        mul_le_mul (by linarith) hy (house_nonneg _) (by positivity)
    _ = (E + 1) * C * (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) := by ring

end w883580.Field
