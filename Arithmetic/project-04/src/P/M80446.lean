import P.M49435
import P.M80201
import P.M37175
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open NumberField Height Module E291425 ENNReal
noncomputable section

structure v896959 where
  F : IntermediateField ℚ w687479
  fin : FiniteDimensional ℚ F
instance (K : v896959) : NumberField K.F := { to_finiteDimensional := K.fin }
def v896959.gen {ι : Type} [Fintype ι] (x : ι → w687479) : v896959 := ⟨IntermediateField.adjoin ℚ (Set.range x),
  IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral⟩
theorem v896959.w551681 {ι : Type} [Fintype ι] (x : ι → w687479) (i : ι) : x i ∈ (v896959.gen x).F :=
  IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
def v896959.v479243 (K K' : v896959) : v896959 := ⟨K.F ⊔ K'.F, by have := K.fin; have := K'.fin; infer_instance⟩

def v818239 {ι : Type} [Fintype ι] (x : ι → w687479) : ℝ :=
  logHeight (fun i => (⟨x i, v896959.w551681 x i⟩ : (v896959.gen x).F)) / finrank ℚ (v896959.gen x).F

section
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
theorem w155307 {α K : Type*} [Field K] [NumberField K] (a : α → K) :
    ∏ w : InfinitePlace K, (⨆ i, w (a i)) ^ w.mult = ∏ φ : K →+* ℂ, ⨆ i, ‖φ (a i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => ⨆ i, ‖φ (a i)‖)]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (K →+* ℂ)),
      ⨆ i, ‖φ (a i)‖ = ⨆ i, w (a i) := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rfl
  rw [Finset.prod_congr rfl h, Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem w802859 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (f : (K →+* ℂ) → ℝ) :
    ∏ ψ : L →+* ℂ, f (ψ.comp (algebraMap K L)) = (∏ φ : K →+* ℂ, f φ) ^ finrank K L := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun ψ : L →+* ℂ => ψ.comp (algebraMap K L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [Finset.prod_congr rfl (fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2]), Finset.prod_const]
  congr 1
  let _ : Algebra K ℂ := φ.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ψ => { ψ.1 with commutes' := fun r => DFunLike.congr_fun ψ.2 r }
      invFun := fun g => ⟨g.toRingHom, g.comp_algebraMap⟩
      left_inv := fun ψ => rfl
      right_inv := fun g => rfl }

theorem w832070 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (a : ι → K) :
    mulHeight (fun i => algebraMap K L (a i)) = mulHeight a ^ finrank K L := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp [mulHeight_zero]
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) a
  choose b hb using hc
  have hc0 : ((c : 𝓞 K) : K) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero c.2
  set d : K := ((c : 𝓞 K) : K)
  have w791419 : (fun i => ((b i : 𝓞 K) : K)) = d • a := by
    funext i
    simpa [Algebra.smul_def] using hb i
  have hbL : (fun i => algebraMap K L (b i)) =
      algebraMap K L d • fun i => algebraMap K L (a i) := by
    funext i
    have hi := congr_fun w791419 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi, map_mul]
  have hK0 : (fun i => ((b i : 𝓞 K) : K)) ≠ 0 := by
    rw [w791419]
    exact smul_ne_zero hc0 ha
  have w055743 : b ≠ 0 := fun h => hK0 (by simp [h]; rfl)
  let b' : ι → 𝓞 L := fun i => algebraMap (𝓞 K) (𝓞 L) (b i)
  have w262360 : (fun i => ((b' i : 𝓞 L) : L)) ≠ 0 := by
    intro h
    refine hK0 (funext fun i => (algebraMap K L).injective ?_)
    have hi : ((b' i : 𝓞 L) : L) = 0 := congr_fun h i
    rw [Pi.zero_apply, map_zero]
    exact hi
  have w878976 : b' ≠ 0 := fun h => w262360 (by simp [h]; rfl)
  have w477261 : Ideal.span (Set.range b') =
      (Ideal.span (Set.range b)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have eK := absNorm_mul_finprod_finitePlace_eq_one w055743
  have eL := absNorm_mul_finprod_finitePlace_eq_one w878976
  rw [w477261, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at eL
  rw [← mulHeight_smul_eq_mulHeight a hc0, ← w791419,
    ← mulHeight_smul_eq_mulHeight _ ((map_ne_zero (algebraMap K L)).mpr hc0), ← hbL]
  change mulHeight (fun i => ((b' i : 𝓞 L) : L)) = _
  rw [NumberField.mulHeight_eq w262360, NumberField.mulHeight_eq hK0,
    eq_inv_of_mul_eq_one_right eK, eq_inv_of_mul_eq_one_right eL,
    w155307, w155307]
  have w075085 := w802859 (L := L) (fun φ : K →+* ℂ => ⨆ i, ‖φ (b i)‖)
  change ∏ ψ : L →+* ℂ, ⨆ i, ‖ψ (algebraMap K L (b i))‖ = _ at w075085
  change (∏ ψ : L →+* ℂ, ⨆ i, ‖ψ (algebraMap K L (b i))‖) * _ = _
  rw [w075085]
  push_cast
  rw [mul_pow, inv_pow]

theorem w625857 {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (a : ι → K) :
    logHeight (fun i => algebraMap K L (a i)) = finrank K L * logHeight a := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, w832070,
    Real.log_pow]

theorem w466653 (K : v896959) (x : ι → K.F) :
    v818239 (fun i => (x i : w687479)) = logHeight x / finrank ℚ K.F := by
  set K₀ := v896959.gen (fun i => (x i : w687479))
  have hle : K₀.F ≤ K.F :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact (x i).2)
  let _ : Algebra K₀.F K.F := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ℚ K₀.F K.F := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hx : (fun i => algebraMap K₀.F K.F ⟨x i, v896959.w551681 _ i⟩) = x :=
    funext fun i => Subtype.ext rfl
  have h1 := w625857 (K := K₀.F) (L := K.F)
    (fun i => (⟨x i, v896959.w551681 _ i⟩ : K₀.F))
  rw [hx] at h1
  have hpos : (0 : ℝ) < finrank K₀.F K.F := Nat.cast_pos.mpr Module.finrank_pos
  have w842435 : (0 : ℝ) < finrank ℚ K₀.F := Nat.cast_pos.mpr Module.finrank_pos
  have : Module.Free K₀.F K.F := Module.Free.of_divisionRing _ _
  change logHeight (fun i => (⟨x i, v896959.w551681 _ i⟩ : K₀.F)) / (finrank ℚ K₀.F : ℝ) = _
  rw [h1, ← Module.finrank_mul_finrank ℚ K₀.F K.F]
  push_cast
  field_simp
theorem w663510 (x : ι → w687479) : 0 ≤ v818239 x :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
theorem w148100 (x : ι → w687479) {c : w687479} (hc : c ≠ 0) : v818239 (c • x) = v818239 x := by
  let y : Option ι → w687479 := fun o => o.elim c x
  let K := v896959.gen y
  let x' : ι → K.F := fun i => ⟨x i, v896959.w551681 y (some i)⟩
  let c' : K.F := ⟨c, v896959.w551681 y none⟩
  have hc' : c' ≠ 0 := fun h => hc (congrArg Subtype.val h)
  have h1 := w466653 K (c' • x')
  have h2 := w466653 K x'
  rw [Height.logHeight_smul_eq_logHeight x' hc'] at h1
  exact h1.trans h2.symm
theorem w956927 (x : ι → w687479) (n : ℕ) : v818239 (fun i => x i ^ n) = n * v818239 x := by
  let y : ι → (v896959.gen x).F := fun i => ⟨x i, v896959.w551681 x i⟩
  have h := w466653 (v896959.gen x) (y ^ n)
  simp only [Pi.pow_apply, IntermediateField.coe_pow, logHeight_pow] at h
  rw [h, mul_div_assoc]
  rfl
theorem w980487 (c : w687479) : v818239 (fun _ : ι => c) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [v818239, logHeight_eq_zero_of_subsingleton, zero_div]
  · set y : (v896959.gen fun _ : ι => c).F := ⟨c, v896959.w551681 _ i₀⟩
    have hy : (fun i => (⟨c, v896959.w551681 (fun _ : ι => c) i⟩ : (v896959.gen fun _ : ι => c).F)) = y • 1 :=
      funext fun i => Subtype.ext (by simp [y])
    rw [v818239, hy]
    rcases eq_or_ne y 0 with hc | hc
    · rw [hc, zero_smul, logHeight_zero, zero_div]
    · rw [logHeight_smul_eq_logHeight _ hc, logHeight_one, zero_div]
theorem w839882 {x : ι → w687479} {y : ι' → w687479} (hx : x ≠ 0) (hy : y ≠ 0) :
    v818239 (fun p : ι × ι' => x p.1 * y p.2) = v818239 x + v818239 y := by
  set K : v896959 := (v896959.gen x).v479243 (v896959.gen y)
  have w382937 : ∀ i, x i ∈ K.F := fun i => (le_sup_left : (v896959.gen x).F ≤ _) (v896959.w551681 x i)
  have my : ∀ j, y j ∈ K.F := fun j => (le_sup_right : (v896959.gen y).F ≤ _) (v896959.w551681 y j)
  set x' : ι → K.F := fun i => ⟨x i, w382937 i⟩
  set y' : ι' → K.F := fun j => ⟨y j, my j⟩
  have hx' : x' ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, fun h => hi (congrArg Subtype.val h)⟩
  have hy' : y' ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨j, fun h => hj (congrArg Subtype.val h)⟩
  have e1 : v818239 x = logHeight x' / finrank ℚ K.F := w466653 K x'
  have e2 : v818239 y = logHeight y' / finrank ℚ K.F := w466653 K y'
  have w694113 : v818239 (fun p : ι × ι' => x p.1 * y p.2) =
      logHeight (fun p : ι × ι' => x' p.1 * y' p.2) / finrank ℚ K.F :=
    w466653 K (fun p : ι × ι' => x' p.1 * y' p.2)
  rw [e1, e2, w694113, logHeight_fun_mul_eq hx' hy', add_div]
end

def v286093 : Type := {O : ValuationSubring w687479 // O ≠ ⊤}
abbrev v286093.v (O : v286093) := O.1.valuation
def v286093.v157470 (O : v286093) : ℕ := sInf {n : ℕ | 0 < n ∧ O.v (n : w687479) < 1}
theorem w702978 (O : ValuationSubring w687479) {x : w687479}
    (hx : IsIntegral ℤ x) : O.valuation x ≤ 1 := by
  have h : IsIntegral O x := hx.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact O.valuation_le_one y

theorem w501316 (K : v896959) (O : v286093) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F),
      ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : w687479) < 1 := by
  have hle (a : 𝓞 K.F) : O.v ((a : K.F) : w687479) ≤ 1 :=
    w702978 O.1
      ((a.isIntegral_coe).map (IsScalarTower.toAlgHom ℤ K.F w687479))
  let φ : 𝓞 K.F →+* O.1 :=
    ((algebraMap K.F w687479).comp (algebraMap (𝓞 K.F) K.F)).codRestrict O.1.toSubring
      fun a => (O.1.valuation_le_one_iff _).mp (hle a)
  let P : Ideal (𝓞 K.F) := (IsLocalRing.maximalIdeal O.1).comap φ
  have hP (a : 𝓞 K.F) : a ∈ P ↔ O.v ((a : K.F) : w687479) < 1 := O.1.valuation_lt_one_iff (φ a)
  obtain ⟨x, hx⟩ : ∃ x : w687479, x ∉ O.1 := by
    by_contra! h
    exact O.2 (top_unique fun x _ => h x)
  obtain ⟨n, w143865, hn⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ w687479).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  have hlt : O.v (n : w687479) < 1 := by
    have h1 := w702978 O.1 hn
    have h2 : 1 < O.v x := by
      rw [← not_le, O.1.valuation_le_one_iff]; exact hx
    rw [zsmul_eq_mul, map_mul] at h1
    by_contra! h3
    exact absurd (h1.trans_lt' (h2.trans_le (le_mul_of_one_le_left' h3))) (lt_irrefl _)
  refine ⟨⟨P, Ideal.comap_isPrime φ _, fun h => ?_⟩, hP⟩
  have : (n : 𝓞 K.F) ∈ P := (hP _).mpr (by simpa using hlt)
  rw [h, Ideal.mem_bot] at this
  exact w143865 (by exact_mod_cast this)

theorem w724659 (K : v896959) (O : v286093) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F))
    (w573381 : ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : w687479) < 1) (x y : K.F) :
    O.v (x : w687479) ≤ O.v (y : w687479) ↔ v.valuation K.F x ≤ v.valuation K.F y := by
  let w := O.1.valuation.comap (algebraMap K.F w687479)
  have hw (z : K.F) : w z = O.v (z : w687479) := rfl
  have hle (a : 𝓞 K.F) : w (algebraMap (𝓞 K.F) K.F a) ≤ 1 :=
    w702978 O.1
      ((a.isIntegral_coe).map (IsScalarTower.toAlgHom ℤ K.F w687479))
  have hsub : (v.valuation K.F).valuationSubring ≤ w.valuationSubring := by
    intro z hz
    obtain ⟨n, ⟨d, hd⟩, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := K.F) z hz
    have w110546 : w (algebraMap (𝓞 K.F) K.F d) = 1 :=
      le_antisymm (hle d) (not_lt.mp fun h => hd ((w573381 d).mpr h))
    have h := congrArg w hnd
    rw [map_mul, w110546, mul_one] at h
    show w z ≤ 1
    rw [h]
    exact hle n
  have htop : w.valuationSubring ≠ ⊤ := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro h
    refine (w.valuationSubring_eq_top_iff.mp h) ⟨⟨algebraMap (𝓞 K.F) K.F a, ?_, ((w573381 a).mp ha).ne⟩⟩
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K.F) K.F)).mpr ha0
  have : Ring.KrullDimLE 1 (v.valuation K.F).valuationSubring :=
    inferInstanceAs (Ring.KrullDimLE 1 (v.valuation K.F).integer)
  have heq := ValuationSubring.eq_of_le_of_ne_top _ hsub htop
  exact (((v.valuation K.F).isEquiv_iff_valuationSubring w).mpr heq x y).symm

theorem w595943 (K : v896959) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)) (x y : K.F) :
    FinitePlace.mk v x ≤ FinitePlace.mk v y ↔ v.valuation K.F x ≤ v.valuation K.F y := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def, HeightOneSpectrum.adicAbv_def,
    NNReal.coe_le_coe, (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le]

theorem w580406 (K : v896959) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.F)) :
    ∃ O : v286093, ∀ a : 𝓞 K.F, a ∈ v.asIdeal ↔ O.v ((a : K.F) : w687479) < 1 := by
  let f : (v.valuation K.F).integer →+* w687479 :=
    (algebraMap K.F w687479).comp (v.valuation K.F).integer.subtype
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have key (a : 𝓞 K.F) : a ∈ v.asIdeal ↔ B.valuation ((a : K.F) : w687479) < 1 := by
    have ha : v.valuation K.F (algebraMap (𝓞 K.F) K.F a) ≤ 1 := v.valuation_le_one a
    let b : (v.valuation K.F).integer := ⟨_, ha⟩
    rw [← v.valuation_lt_one_iff_mem (K := K.F) a]
    have h1 : v.valuation K.F (algebraMap (𝓞 K.F) K.F a) < 1 ↔ ¬ IsUnit b := by
      rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one, lt_iff_le_and_ne]
      exact and_iff_right ha
    have h2 : B.valuation ((a : K.F) : w687479) < 1 ↔ ¬ IsUnit (f.codRestrict B.toSubring hB b) := by
      change B.valuation ((f.codRestrict B.toSubring hB b : B) : w687479) < 1 ↔ _
      rw [← B.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [h1, h2, isUnit_map_iff]
  refine ⟨⟨B, fun h => ?_⟩, key⟩
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine (B.eq_top_iff.mp h) ⟨⟨((a : K.F) : w687479), ?_, ((key a).mp ha).ne⟩⟩
  rw [Valuation.ne_zero_iff]
  exact_mod_cast ha0

theorem w242266 (K : v896959) : ∃ ρ : v286093 → FinitePlace K.F, Function.Surjective ρ ∧
    ∀ O (x y : K.F), ρ O x ≤ ρ O y ↔ O.v x ≤ O.v y := by
  choose v w573381 using w501316 K
  refine ⟨fun O => FinitePlace.mk (v O), fun w => ?_, fun O x y => ?_⟩
  · obtain ⟨O, hO⟩ := w580406 K (FinitePlace.maximalIdeal w)
    refine ⟨O, (congrArg FinitePlace.mk ?_).trans (FinitePlace.mk_maximalIdeal w)⟩
    exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a => (w573381 O a).trans (hO a).symm)
  · exact (w595943 K (v O) x y).trans (w724659 K O (v O) (w573381 O) x y).symm
def v896959.v163401 (K : v896959) : v286093 → FinitePlace K.F := (w242266 K).choose
theorem v896959.w599171 (K : v896959) : Function.Surjective K.v163401 := (w242266 K).choose_spec.1
theorem v896959.w188865 (K : v896959) (O : v286093) (x y : K.F) : K.v163401 O x ≤ K.v163401 O y ↔ O.v x ≤ O.v y := (w242266 K).choose_spec.2 O x y
theorem v896959.w177071 (K : v896959) (O : v286093) (n : ℕ) :
    K.v163401 O (n : K.F) < 1 ↔ O.v (n : w687479) < 1 := by
  have h := K.w188865 O 1 (n : K.F)
  rw [map_one] at h
  have hc : (((n : K.F) : w687479)) = (n : w687479) := by simp
  have h1 : (((1 : K.F) : w687479)) = 1 := by simp
  rw [hc, h1, map_one] at h
  rw [← not_le, ← not_le, h]

theorem v896959.w231831 (K : v896959) (O : v286093) : w150149 (K.v163401 O) = O.v157470 := by
  unfold w150149 v286093.v157470
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, v896959.w177071]
theorem v286093.w755558 (O : v286093) : ∃ n : ℕ, 0 < n ∧ O.v (n : w687479) < 1 := by
  by_contra h
  push Not at h
  apply O.2
  rw [eq_top_iff]
  intro x _
  have w573381 : ∀ n : ℕ, 0 < n → O.v (n : w687479) = 1 := fun n hn =>
    le_antisymm ((O.1.valuation_le_one_iff _).2 (natCast_mem O.1 n)) (h n hn)
  have hx : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ w687479).2 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨m, hm, hint⟩ := hx.exists_integral_multiple
  have hO : IsIntegral O.1 (m • x) := hint.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hO
  have w978027 : O.v (m • x) ≤ 1 := by
    rw [← hy]
    exact O.1.valuation_le_one y
  have hvm : O.v (m : w687479) = 1 := by
    rcases Int.natAbs_eq m with h' | h'
    · rw [h', Int.cast_natCast]
      exact w573381 _ (Int.natAbs_pos.2 hm)
    · rw [h', Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
      exact w573381 _ (Int.natAbs_pos.2 hm)
  rw [zsmul_eq_mul, map_mul, hvm, one_mul] at w978027
  exact (O.1.valuation_le_one_iff x).1 w978027

theorem v286093.w893713 (O : v286093) : O.v157470.Prime ∧ ∀ n : ℕ, O.v (n : w687479) < 1 ↔ O.v157470 ∣ n := by
  have hle : ∀ n : ℕ, O.v (n : w687479) ≤ 1 := fun n =>
    (O.1.valuation_le_one_iff _).2 (natCast_mem O.1 n)
  have hmem : O.v157470 ∈ {n : ℕ | 0 < n ∧ O.v (n : w687479) < 1} :=
    Nat.sInf_mem (v286093.w755558 O)
  have hdvd : ∀ n : ℕ, O.v (n : w687479) < 1 ↔ O.v157470 ∣ n := by
    intro n
    constructor
    · intro hn
      rw [Nat.dvd_iff_mod_eq_zero]
      by_contra h0
      have hlt : n % O.v157470 < O.v157470 := Nat.mod_lt _ hmem.1
      have w573381 : O.v ((n % O.v157470 : ℕ) : w687479) < 1 := by
        have hsub : ((n % O.v157470 : ℕ) : w687479) = n - O.v157470 * (n / O.v157470 : ℕ) := by
          rw [eq_sub_iff_add_eq]
          exact_mod_cast Nat.mod_add_div n O.v157470
        rw [hsub]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hn ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hmem.2
      exact (not_le.2 hlt) (Nat.sInf_le ⟨Nat.pos_of_ne_zero h0, w573381⟩)
    · rintro ⟨k, rfl⟩
      rw [Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle k)) hmem.2
  refine ⟨Nat.prime_iff.2 ⟨hmem.1.ne', ?_, ?_⟩, hdvd⟩
  · rw [Nat.isUnit_iff]
    intro h1
    have h2 := hmem.2
    rw [h1, Nat.cast_one, map_one] at h2
    exact lt_irrefl _ h2
  · intro a b hab
    rw [← hdvd, Nat.cast_mul, map_mul] at hab
    rw [← hdvd, ← hdvd]
    by_contra hc
    push Not at hc
    rw [le_antisymm (hle a) hc.1, le_antisymm (hle b) hc.2, one_mul] at hab
    exact lt_irrefl _ hab
instance : Nonempty v286093 := by
  let K : v896959 := v896959.gen fun _ : Unit => (0 : w687479)
  obtain ⟨ρ, hρ, -⟩ := w242266 K
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K.F)
  obtain ⟨O, -⟩ := hρ (FinitePlace.mk ⟨M, hM.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField _)⟩)
  exact ⟨O⟩
theorem w876982 (c : w687479) : ∃ N : ℕ, 0 < N ∧ ∀ O : ValuationSubring w687479, (N : w687479) * c ∈ O := by
  have hc : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ w687479).mpr (Algebra.IsAlgebraic.isAlgebraic c)
  obtain ⟨y, hy, hint⟩ := hc.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, fun O => ?_⟩
  have habs : IsIntegral ℤ (|y| • c) := by
    rcases abs_choice y with h | h <;> rw [h]
    · exact hint
    · simpa [neg_smul] using hint.neg
  have hN : IsIntegral ℤ ((y.natAbs : w687479) * c) := by
    rwa [zsmul_eq_mul, ← Int.natCast_natAbs, Int.cast_natCast] at habs
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hN.tower_top (A := O))
  rw [← hx]
  exact x.2

def v896959.wt (K : v896959) (W : Finset (FinitePlace K.F)) : ℝ := (∑ w ∈ W, v663616 w) / finrank ℚ K.F
def v046139 (T : Set v286093) : ℝ≥0∞ :=
  ⨅ (K : v896959) (W : Finset (FinitePlace K.F)) (_ : ∀ O ∈ T, K.v163401 O ∈ W), ENNReal.ofReal (K.wt W)
theorem v896959.w178910 {F : Type} [Field F] [NumberField F] {w₁ w₂ : FinitePlace F}
    (h : ∀ x y : F, w₁ x ≤ w₁ y ↔ w₂ x ≤ w₂ y) : w₁ = w₂ := by
  have hlt : ∀ x : F, w₁ x < 1 ↔ w₂ x < 1 := fun x => by
    have := h 1 x
    rw [map_one, map_one] at this
    rw [← not_le, ← not_le, this]
  have hmem : ∀ (w : FinitePlace F) (r : 𝓞 F), r ∈ w.maximalIdeal.asIdeal ↔ w (algebraMap (𝓞 F) F r) < 1 :=
    fun w r => by
      rw [← FinitePlace.norm_lt_one_iff_mem (K := F) w.maximalIdeal r, FinitePlace.norm_embedding_eq]
  rw [← FinitePlace.maximalIdeal_inj]
  ext r
  rw [hmem, hmem, hlt]

theorem v896959.w942854 {K K' : v896959} (h : K.F ≤ K'.F) (W : Finset (FinitePlace K.F)) :
    ∃ W' : Finset (FinitePlace K'.F), (∀ O, K'.v163401 O ∈ W' ↔ K.v163401 O ∈ W) ∧ K'.wt W' = K.wt W := by
  classical
  let _ : Algebra K.F K'.F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hcoe : ∀ x : K.F, ((algebraMap K.F K'.F x : K'.F) : w687479) = x := fun _ => rfl
  obtain ⟨ρ, m, hm, hs⟩ := w587540 (F := K.F) (F' := K'.F)
  choose s hs1 w344415 using hs
  have hρ : ∀ O : v286093, ρ (K'.v163401 O) = K.v163401 O := fun O => by
    apply v896959.w178910
    intro x y
    rw [v896959.w188865, ← hcoe x, ← hcoe y, ← v896959.w188865, (hm _).2, (hm _).2]
    exact (pow_le_pow_iff_left₀ (apply_nonneg (ρ (K'.v163401 O)) x) (apply_nonneg (ρ (K'.v163401 O)) y)
      (hm _).1.ne').symm
  have w815067 : ∀ w', v663616 w' = m w' * v663616 (ρ w') := fun w' => by
    have hn : ∀ n : ℕ, w' (n : K'.F) = ρ w' (n : K.F) ^ m w' := fun n => by
      rw [← map_natCast (algebraMap K.F K'.F) n, (hm w').2]
    have hch : w150149 w' = w150149 (ρ w') := by
      unfold w150149
      congr 1
      exact Set.ext fun n => and_congr_right fun _ => by
        rw [hn, pow_lt_one_iff_of_nonneg (apply_nonneg _ _) (hm w').1.ne']
    unfold v663616
    rw [hch, hn, Real.log_pow]
    ring
  refine ⟨W.biUnion s, fun O => ?_, ?_⟩
  · simp only [Finset.mem_biUnion, hs1]
    rw [hρ]
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hw => ⟨_, hw, rfl⟩⟩
  · have hdisj : (W : Set (FinitePlace K.F)).PairwiseDisjoint s := fun w _ w₂ _ w713276 =>
      Finset.disjoint_left.2 fun w' h1 h2 => w713276 (((hs1 w w').1 h1).symm.trans ((hs1 w₂ w').1 h2))
    have hsum : ∑ w' ∈ W.biUnion s, v663616 w' = finrank K.F K'.F * ∑ w ∈ W, v663616 w := by
      rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← w344415 w, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w' hw' => ?_
      rw [w815067, (hs1 w w').1 hw']
    have w102971 : finrank ℚ K.F * finrank K.F K'.F = finrank ℚ K'.F := Module.finrank_mul_finrank ℚ K.F K'.F
    have hpos : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast Module.finrank_pos
    have w842435 : (0 : ℝ) < finrank K.F K'.F := by exact_mod_cast Module.finrank_pos
    unfold v896959.wt
    rw [hsum, ← w102971, Nat.cast_mul]
    field_simp
theorem w704212 (K : v896959) (W : Finset (FinitePlace K.F)) : v046139 {O | K.v163401 O ∈ W} = ENNReal.ofReal (K.wt W) := by
  apply le_antisymm
  · exact iInf₂_le_of_le K W (iInf_le_of_le (fun O hO => hO) le_rfl)
  · refine le_iInf fun K' => le_iInf fun W' => le_iInf fun hW' => ?_
    obtain ⟨U, hU, w819670⟩ := v896959.w942854 (K' := K.v479243 K') (le_sup_left : K.F ≤ K.F ⊔ K'.F) W
    obtain ⟨U', hU', w694337⟩ := v896959.w942854 (K' := K.v479243 K') (le_sup_right : K'.F ≤ K.F ⊔ K'.F) W'
    rw [← w819670, ← w694337]
    apply ENNReal.ofReal_le_ofReal
    have hsub : U ⊆ U' := by
      intro w hw
      obtain ⟨O, rfl⟩ := (K.v479243 K').w599171 w
      exact (hU' O).2 (hW' O ((hU O).1 hw))
    unfold v896959.wt
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => (w261742 w).2.2.le
theorem w615536 {T T' : Set v286093} (h : T ⊆ T') : v046139 T ≤ v046139 T' :=
  iInf₂_mono fun _ _ => iInf_mono' fun hW => ⟨fun O hO => hW O (h hO), le_rfl⟩
theorem w607528 (K : v896959) [DecidableEq (FinitePlace K.F)]
    (W₁ W₂ : Finset (FinitePlace K.F)) : K.wt (W₁ ∪ W₂) ≤ K.wt W₁ + K.wt W₂ := by
  unfold v896959.wt
  rw [← add_div]
  gcongr
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => (w261742 w).2.2.le)

theorem w085221 (T T' : Set v286093) : v046139 (T ∪ T') ≤ v046139 T + v046139 T' := by
  classical
  simp only [v046139]
  refine ENNReal.le_iInf_add_iInf fun K K' => ENNReal.le_iInf_add_iInf fun W W' =>
    ENNReal.le_iInf_add_iInf fun hW hW' => ?_
  obtain ⟨W₁, hW₁, e₁⟩ := v896959.w942854 (K' := K.v479243 K') (le_sup_left : K.F ≤ K.F ⊔ K'.F) W
  obtain ⟨W₂, hW₂, e₂⟩ := v896959.w942854 (K' := K.v479243 K') (le_sup_right : K'.F ≤ K.F ⊔ K'.F) W'
  have hcover : ∀ O ∈ T ∪ T', (K.v479243 K').v163401 O ∈ W₁ ∪ W₂ := by
    rintro O (hO | hO)
    · exact Finset.mem_union_left _ ((hW₁ O).2 (hW O hO))
    · exact Finset.mem_union_right _ ((hW₂ O).2 (hW' O hO))
  refine le_trans (iInf_le_of_le (K.v479243 K') (iInf_le_of_le (W₁ ∪ W₂) (iInf_le _ hcover))) ?_
  rw [← e₁, ← e₂]
  exact (ENNReal.ofReal_le_ofReal (w607528 _ W₁ W₂)).trans ENNReal.ofReal_add_le
theorem w352668 : v046139 ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  refine (iInf_le _ (v896959.gen (Fin.elim0 : Fin 0 → w687479))).trans ?_
  refine (iInf_le _ ∅).trans ?_
  refine (iInf_le _ (fun O h => h.elim)).trans ?_
  simp [v896959.wt]
theorem w327596 {N : ℕ} (h : 0 < N) : v046139 {O | O.v (N : w687479) ≠ 1} ≠ ⊤ := by
  let K : v896959 := v896959.gen (fun _ : Fin 0 => (0 : w687479))
  have hN : (N : K.F) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace K.F => w (N : K.F)).Finite :=
    FinitePlace.hasFiniteMulSupport hN
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K.wt hfin.toFinset)) ?_
  refine iInf_le_of_le K (iInf_le_of_le hfin.toFinset (iInf_le_of_le ?_ le_rfl))
  intro O hO
  rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
  have w974297 : O.v ((N : K.F) : w687479) < 1 := by
    have hle : O.v (N : w687479) ≤ 1 := O.1.valuation_le_one_iff _ |>.mpr (natCast_mem O.1 N)
    simpa using lt_of_le_of_ne hle hO
  have hlt : ¬ K.v163401 O 1 ≤ K.v163401 O (N : K.F) := by
    rw [K.w188865]
    simpa using w974297
  rw [map_one] at hlt
  exact (ne_of_lt (lt_of_not_ge hlt))

def v286093.w265173 (O : v286093) : Subfield w687479 := (w534400 O.1 O.v157470 O.w893713.1 ((O.w893713.2 _).2 dvd_rfl)).choose
theorem v286093.w442971 (O : v286093) : (∀ a ∈ O.w265173, O.v a < 1 → O.v a ≤ O.v (O.v157470 : w687479)) ∧
    ∀ (χ : Polynomial w687479) a, χ.Monic → (∀ i, χ.coeff i ∈ O.w265173 ∧ χ.coeff i ∈ O.1) → χ.eval a = 0 →
      O.v (χ.derivative.eval a) = 1 → a ∈ O.w265173 :=
  (w534400 O.1 O.v157470 O.w893713.1 ((O.w893713.2 _).2 dvd_rfl)).choose_spec
theorem w358286 {O : ValuationSubring w687479} {M N : ℕ} {c : w687479}
    (hM : (M : w687479) * c ∈ O) (h : M ∣ N) : (N : w687479) * c ∈ O := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, mul_comm (M : w687479), mul_assoc]
  exact mul_mem (natCast_mem O k) hM

theorem w535284 {O : ValuationSubring w687479} {N : ℕ} {c : w687479}
    (hc : (N : w687479) * c ∈ O) (hN : O.valuation (N : w687479) = 1) : c ∈ O := by
  rw [← O.valuation_le_one_iff] at hc ⊢
  rwa [map_mul, hN, one_mul] at hc

theorem w805346 {ι : Type} (s : Finset ι) (c : ι → w687479) :
    ∃ N : ℕ, 0 < N ∧ ∀ (O : ValuationSubring w687479), ∀ i ∈ s, (N : w687479) * c i ∈ O := by
  choose f w029106 hf using w876982
  exact ⟨∏ i ∈ s, f (c i), Finset.prod_pos fun i _ => w029106 _, fun O i hi =>
    w358286 (hf (c i) O) (Finset.dvd_prod_of_mem (fun i => f (c i)) hi)⟩

theorem w527572 (a : w687479) : ∃ N : ℕ, 0 < N ∧ ∀ O : v286093, O.v (N : w687479) = 1 → a ∈ O.w265173 := by
  have hint : IsIntegral ℚ a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  set χ : Polynomial w687479 := (minpoly ℚ a).map (algebraMap ℚ w687479) with hχ
  set d : w687479 := χ.derivative.eval a with hd
  have w579870 : d ≠ 0 := by
    rw [hd, hχ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ a)
  obtain ⟨N₁, hN₁, h₁⟩ := w805346 χ.support χ.coeff
  obtain ⟨N₂, hN₂, h₂⟩ := w876982 d
  obtain ⟨N₃, hN₃, h₃⟩ := w876982 d⁻¹
  refine ⟨N₁ * N₂ * N₃, by positivity, fun O hO => ?_⟩
  have hc : ∀ i, χ.coeff i ∈ O.1 := by
    intro i
    by_cases hi : i ∈ χ.support
    · exact w535284 (w358286 (h₁ O.1 i hi)
        (dvd_mul_of_dvd_left (dvd_mul_right N₁ N₂) N₃)) hO
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact O.1.zero_mem
  have w924089 : d ∈ O.1 := w535284
    (w358286 (h₂ O.1) (dvd_mul_of_dvd_left (dvd_mul_left N₂ N₁) N₃)) hO
  have w729690 : d⁻¹ ∈ O.1 := w535284
    (w358286 (h₃ O.1) (dvd_mul_left N₃ _)) hO
  have w573381 : O.v d = 1 := by
    apply le_antisymm ((O.1.valuation_le_one_iff d).2 w924089)
    calc _ = O.v d * O.v d⁻¹ := by rw [← map_mul, mul_inv_cancel₀ w579870, map_one]
      _ ≤ O.v d * 1 := by gcongr; exact (O.1.valuation_le_one_iff _).2 w729690
      _ = O.v d := mul_one _
  refine O.w442971.2 χ a ((minpoly.monic hint).map _) (fun i => ⟨?_, hc i⟩) ?_ w573381
  · rw [hχ, Polynomial.coeff_map, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ _
  · rw [hχ, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval ℚ a

def w618774 (a : w687479) : ℝ := (v046139 {O | a ∉ O.w265173}).toReal
theorem w244420 (a : w687479) : v046139 {O | a ∉ O.w265173} ≠ ⊤ := by
  obtain ⟨N, hN, hU⟩ := w527572 a
  refine ne_top_of_le_ne_top (w327596 hN) (w615536 ?_)
  intro O hO h1
  exact hO (hU O h1)

theorem w029936 (a : w687479) : ENNReal.ofReal (w618774 a) = v046139 {O | a ∉ O.w265173} :=
  ENNReal.ofReal_toReal (w244420 a)
theorem w340819 {ι : Type} (s : Finset ι) (T : ι → Set v286093) :
    v046139 (⋃ i ∈ s, T i) ≤ ∑ i ∈ s, v046139 (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w352668]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (w085221 _ _).trans (add_le_add le_rfl ih)

theorem w548205 {ι : Type} [Fintype ι] (x : ι → w687479) :
    v046139 {O | ∃ i, x i ∉ O.w265173} ≤ ENNReal.ofReal (∑ i, w618774 (x i)) := by
  have w181343 : {O : v286093 | ∃ i, x i ∉ O.w265173} = ⋃ i ∈ (Finset.univ : Finset ι), {O : v286093 | x i ∉ O.w265173} := by
    ext O
    simp
  calc v046139 {O | ∃ i, x i ∉ O.w265173}
      ≤ ∑ i, v046139 {O | x i ∉ O.w265173} := w181343 ▸ w340819 _ _
    _ = ∑ i, ENNReal.ofReal (w618774 (x i)) := by simp only [w029936]
    _ = ENNReal.ofReal (∑ i, w618774 (x i)) :=
      (ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg).symm
theorem w631569 {ι : Type} [Fintype ι] (x : ι → w687479) {a : w687479} (h : ∀ E : Subfield w687479, (∀ i, x i ∈ E) → a ∈ E) :
    w618774 a ≤ ∑ i, w618774 (x i) := by
  have hsub : {O : v286093 | a ∉ O.w265173} ⊆ {O : v286093 | ∃ i, x i ∉ O.w265173} := by
    intro O hO
    by_contra w713276
    exact hO (h O.w265173 fun i => by
      by_contra hi
      exact w713276 ⟨i, hi⟩)
  have hle : ENNReal.ofReal (w618774 a) ≤ ENNReal.ofReal (∑ i, w618774 (x i)) := by
    rw [w029936]
    exact (w615536 hsub).trans (w548205 x)
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).1 hle
theorem w137877 (K : IntermediateField ℚ w687479) [FiniteDimensional ℚ K] : ∃ C, ∀ a ∈ K, w618774 a ≤ C := by
  let b := Module.finBasis ℚ K
  refine ⟨∑ i, w618774 (b i : w687479), fun a ha => w631569 (fun i => (b i : w687479)) fun E hE => ?_⟩
  have key : a = ∑ i, ((b.repr ⟨a, ha⟩ i : ℚ) : w687479) * (b i : w687479) := by
    have h := congrArg (fun y : K => (y : w687479)) (b.sum_repr ⟨a, ha⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h
    conv_lhs => rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, eq_ratCast]
  rw [key]
  exact E.sum_mem fun i _ => E.mul_mem (SubfieldClass.ratCast_mem E _) (hE i)
theorem w155178 {ι : Type} [Fintype ι] (x : ι → w687479) : Real.log |(discr (v896959.gen x).F : ℝ)| ≤
    (finrank ℚ (v896959.gen x).F : ℝ) ^ 3 * ∑ i, w618774 (x i) := by
  classical
  have hx : ∀ (E : Subfield w687479), (∀ i, x i ∈ E) → ∀ a ∈ (v896959.gen x).F, a ∈ E := fun E h a ha =>
    (IntermediateField.adjoin_le_iff (T := E.toIntermediateField fun q => by simp)).2 (Set.range_subset_iff.2 h) ha
  generalize v896959.gen x = K at hx ⊢
  have w109557 := Int.natAbs_ne_zero.2 (discr_ne_zero K.F)
  have d0 : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast finrank_pos
  obtain ⟨s, hs⟩ : ∃ s, s = (discr K.F).natAbs.primeFactors := ⟨_, rfl⟩
  have sp : ∀ p ∈ s, p.Prime := fun p h => Nat.prime_of_mem_primeFactors (hs ▸ h)
  have m0 := Finset.prod_pos fun p h => (sp p h).pos
  have h1 := Int.natAbs_dvd_natAbs.2 (w702762.w129986.w419242 K.F _ m0 fun p hp h => Finset.dvd_prod_of_mem _
    (hs ▸ Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 h, w109557⟩))
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
  have h2 := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero w109557)) (Nat.cast_le.2 (Nat.le_of_dvd (pow_pos m0 _) h1))
  rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Real.log_pow, Nat.cast_prod,
    Real.log_prod fun p h => Nat.cast_ne_zero.2 (sp p h).ne_zero, ← Finset.sum_coe_sort] at h2
  choose w y e1 e2 w694113 using fun p : s => w312215 (F := K.F) (sp p p.2)
    (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors (hs ▸ p.2)))
  have h3 := (w704212 K (Finset.univ.image w)).ge.trans ((w615536 fun O hO => by_contra fun e => by
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hO
    have a1 : O.v (y p) < 1 := not_le.1 fun l => (e2 p).not_ge (by
      simpa [hp] using (K.w188865 O 1 (y p)).2 (by simpa using l))
    have a2 := O.w442971.1 _ (hx _ (fun i => not_not.1 fun h => e ⟨i, h⟩) _ (y p).2) a1
    rw [← K.w231831 O, ← hp, e1] at a2
    exact (w694113 p).not_ge (hp ▸ (K.w188865 O (y p) (p : ℕ)).2 (by simpa using a2))).trans (w548205 x))
  replace h3 := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)).1 h3
  rw [v896959.wt, div_le_iff₀ d0,
    Finset.sum_image fun p _ q _ e => Subtype.ext (by rw [← e1 p, ← e1 q, e])] at h3
  have h4 : ∑ p : s, Real.log (p : ℕ) ≤ ∑ p, v663616 (w p) := Finset.sum_le_sum fun p _ =>
    (by rw [← e1 p]; exact (w261742 (w p)).2.1.trans (w261742 (w p)).1)
  refine h2.trans ((mul_le_mul_of_nonneg_left (h4.trans h3) (Nat.cast_nonneg _)).trans_eq ?_)
  simp only [w618774]; push_cast; ring


end
end w955610
