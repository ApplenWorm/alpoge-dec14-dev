module
public import P.M16539
public import P.M59310
public import P.M65391
public import P.M72044
public import P.M79014
public import P.M40514
public import P.M98175

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870
open NumberField IsDedekindDomain Module
open scoped nonZeroDivisors

namespace w901816

theorem w611502 {n z P Q E w553964 : ℝ} (hE : 0 < E) (hQ : 0 < Q) (hP : 0 ≤ P) (hlg : 0 ≤ w553964)
    (h : E * n ≤ -z) : n * P / Q * w553964 ≤ -(z * P / (E * Q)) * w553964 := by
  have e1 : n * P / Q = (E * n) * P / (E * Q) := by
    field_simp
  rw [e1, show -(z * P / (E * Q)) = (-z) * P / (E * Q) by ring]
  gcongr

theorem v981075 {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem w956471 {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {ω : ⋀[K]^g Ω[K⁄L]} {I : FractionalIdeal (𝓞 L)⁰ L} (hI : (I : Set L) = w170831 L (𝓞 L) ω) :
    ω ≠ 0 := by
  rintro rfl
  have huniv : ∀ b : L, b ∈ I := by
    intro b
    have hb : b ∈ (I : Set L) := by
      rw [hI]
      intro O _ _
      rw [smul_zero]
      exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
    exact hb
  obtain ⟨a, ha, hint⟩ := I.isFractional
  have ha0 : algebraMap (𝓞 L) L a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 (nonZeroDivisors.ne_zero ha)
  apply RingOfIntegers.not_isField L
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {r} hr => ?_⟩
  have hr0 : algebraMap (𝓞 L) L r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hr
  obtain ⟨t, ht⟩ := hint ((algebraMap (𝓞 L) L (a * r))⁻¹) (huniv _)
  refine ⟨t, IsFractionRing.injective (𝓞 L) L ?_⟩
  rw [map_mul, ht, Algebra.smul_def, map_mul, map_one]
  field_simp

theorem w680850 {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : w219925 L K g) {L₁ K₁ L₄ w241775 : Type} [Field L₁] [NumberField L₁] [Algebra L L₁] [Field K₁]
    [Algebra L₁ K₁] [Algebra K K₁] [Field L₄] [NumberField L₄] [Field w241775] [Algebra L L₄] [Algebra L₁ L₄]
    [Algebra L₄ w241775] [Algebra K w241775] [Algebra K₁ w241775] [Algebra L₁ w241775] [IsScalarTower L L₁ L₄]
    [IsScalarTower L₁ L₄ w241775] [IsScalarTower L₁ K₁ w241775] [IsScalarTower K K₁ w241775]
    (w119982 : w862661) (w107972 : w766853)
    (w : HeightOneSpectrum (𝓞 L)) (w₁ : HeightOneSpectrum (𝓞 L₁)) (w₄ : HeightOneSpectrum (𝓞 L₄))
    (I : FractionalIdeal (𝓞 L₁)⁰ L₁) (O₁ : Subalgebra (𝓞 L₁) K₁) (w974312 : Subalgebra (𝓞 L₄) w241775) (T : Fin g → K₁)
    (hw₁ : w886516 w w₁) (hw₄ : w886516 w₁ w₄) (hT : w449565 w₁ O₁ T)
    (hT₄ : w449565 w₄ w974312 (algebraMap K₁ w241775 ∘ T)) (hsub : ∀ x ∈ O₁, algebraMap K₁ w241775 x ∈ w974312)
    (w342299 : ∀ c : L₁, c ≠ 0 → w620455 L₁ O₁ (algebraMap L₁ K₁ c • m.w876779 L₁ K₁) →
      FractionalIdeal.count L₁ w₁ I ≤ w316878 w₁ c)
    (w713276 : m.w876779 L₄ w241775 ≠ 0) :
    ∀ t ∈ m.w588572 w w₄ (w109672 w974312 hT₄.smooth.1), w763571 w w₁ I ≤ t := by
  classical
  choose A hA using fun j : Fin g =>
    w444226 (L := L₁) (O₁ : Set K₁) hT.smooth.1 T hT.span (algebraMap K K₁ (m.coord j : K))
  have w528381 : m.w876779 L₁ K₁ = (algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det) •
      exteriorPower.ιMulti K₁ g (fun i => KaehlerDifferential.D L₁ K₁ (T i)) := by
    unfold w219925.w876779
    simp_rw [hA]
    rw [w890030, smul_smul]
  have w445722 : ∀ j, KaehlerDifferential.D L₄ w241775 (algebraMap K w241775 (m.coord j : K)) =
      ∑ i, algebraMap K₁ w241775 (A j i) • KaehlerDifferential.D L₄ w241775 (algebraMap K₁ w241775 (T i)) := by
    intro j
    rw [IsScalarTower.algebraMap_apply K K₁ w241775]
    exact w114710 T _ (A j) (hA j)
  have w812099 : m.w876779 L₄ w241775 = algebraMap K₁ w241775 (algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det) •
      exteriorPower.ιMulti w241775 g (fun i => KaehlerDifferential.D L₄ w241775 ((algebraMap K₁ w241775 ∘ T) i)) := by
    unfold w219925.w876779
    simp_rw [w445722]
    rw [w890030, smul_smul, IsScalarTower.algebraMap_apply K K₁ w241775 (m.coeff : K), map_mul,
      RingHom.map_det]
    rfl
  set h₁ := algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det with w488347
  set W := exteriorPower.ιMulti w241775 g (fun i => KaehlerDifferential.D L₄ w241775 ((algebraMap K₁ w241775 ∘ T) i))
  have hW : W ≠ 0 := fun h => w713276 (by rw [w812099, h, smul_zero])
  have hh₁ : algebraMap K₁ w241775 h₁ ≠ 0 := fun h => w713276 (by rw [w812099, h, zero_smul])
  have w695136 : h₁ ≠ 0 := fun h => hh₁ (by rw [h, map_zero])
  rintro t ⟨c, hc0, w398026, rfl⟩
  have w763891 := w107972 L₄ w241775 w₄ w974312 hT₄.smooth hT₄.above
  obtain ⟨a, ha, heq⟩ := w119982 L₄ w241775 g (w109672 w974312 hT₄.smooth.1) (algebraMap K₁ w241775 ∘ T) hT₄.span
    (fun y hy => by
      obtain ⟨c', hc', h1, h2⟩ := w763891 y hy
      exact ⟨c', (map_ne_zero _).2 hc', h1, h2⟩) (algebraMap L₄ w241775 c) _ w398026
  have hψ : algebraMap K₁ w241775 h₁ = algebraMap L₄ w241775 c * a := by
    have h0 : (algebraMap K₁ w241775 h₁ - algebraMap L₄ w241775 c * a) • W = 0 := by
      rw [sub_smul, mul_smul, ← heq, ← w812099, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hW)
  obtain ⟨c₀, hc₀, w094685, w423175⟩ := w107972 L₁ K₁ w₁ O₁ hT.smooth hT.above h₁ w695136
  have hreg : w620455 L₁ O₁ (algebraMap L₁ K₁ c₀⁻¹ • m.w876779 L₁ K₁) := by
    refine ⟨1, fun _ => h₁ / algebraMap L₁ K₁ c₀, fun _ => T, fun _ => ⟨w094685, hT.mem⟩, ?_⟩
    rw [w528381, smul_smul, Fin.sum_univ_one, map_inv₀, div_eq_mul_inv, mul_comm]
  have w725415 := w342299 c₀⁻¹ (inv_ne_zero hc₀) hreg
  rw [w821658] at w725415
  have w055743 : algebraMap L₁ L₄ c₀ ≠ 0 := (map_ne_zero _).2 hc₀
  have hmem : algebraMap L₄ w241775 (algebraMap L₁ L₄ c₀ / c) ∈ w974312 := by
    have h2 := mul_mem (hsub _ w423175) ha
    convert h2 using 1
    have w148024 : algebraMap L₄ w241775 c ≠ 0 := (map_ne_zero _).2 hc0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hψ
      exact hh₁ hψ
    rw [map_div₀, ← IsScalarTower.algebraMap_apply L₁ L₄ w241775, IsScalarTower.algebraMap_apply L₁ K₁ w241775,
      map_div₀ (algebraMap K₁ w241775), hψ]
    field_simp
  have w573381 := (hT₄.above _).1 hmem
  rw [v559863 _ (div_ne_zero w055743 hc0), div_eq_mul_inv, w273439 _ w055743 (inv_ne_zero hc0),
    w821658] at w573381
  obtain ⟨e, he, hmul⟩ := w227276 hw₄
  rw [hmul c₀ hc₀] at w573381
  have w595136 := v830223 w
  have hP := w271583 w
  have hQ : 0 < w316878 w₁ (algebraMap L L₁ (Ideal.absNorm w.asIdeal : L)) :=
    (v331342 _ ((map_ne_zero _).2 w595136)).1 ((hw₁ _).2 ((v331342 w w595136).2 hP))
  have w463900 : 0 ≤ Real.log (Ideal.absNorm w.asIdeal) := by
    have hn : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w595136 (by simp [h])
    exact Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn))
  have hz : e * FractionalIdeal.count L₁ w₁ I ≤ -w316878 w₄ c := by nlinarith
  have w484762 : (e : ℝ) * FractionalIdeal.count L₁ w₁ I ≤ -(w316878 w₄ c : ℝ) := by exact_mod_cast hz
  unfold w763571 w823236
  rw [IsScalarTower.algebraMap_apply L L₁ L₄, hmul _ ((map_ne_zero _).2 w595136)]
  rw [Int.cast_mul]
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hQR : (0 : ℝ) < w316878 w₁ (algebraMap L L₁ (Ideal.absNorm w.asIdeal : L)) := by exact_mod_cast hQ
  have hPR : (0 : ℝ) < w316878 w (Ideal.absNorm w.asIdeal : L) := by exact_mod_cast hP
  exact w611502 heR hQR hPR.le w463900 w484762


theorem w850812 {L : Type} [Field L] [NumberField L] {L₄ w241775 : Type} [Field L₄]
    [NumberField L₄] [Field w241775] [Algebra L L₄] [Algebra L₄ w241775]
    (w107972 : w766853) (w : HeightOneSpectrum (𝓞 L)) (w₄ : HeightOneSpectrum (𝓞 L₄))
    (w974312 : Subalgebra (𝓞 L₄) w241775) (hw₄ : w886516 w w₄) (w387345 : w605109 L₄ w974312)
    (w726839 : ∀ c : L₄, algebraMap L₄ w241775 c ∈ w974312 ↔ w₄.valuation L₄ c ≤ 1) :
    ∀ x : w241775, ∃ k : ℕ, algebraMap L₄ w241775 (algebraMap L L₄ ((Ideal.absNorm w.asIdeal : L) ^ k)) * x ∈ w974312 := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  obtain ⟨c, hc, hxc, -⟩ := w107972 L₄ w241775 w₄ w974312 w387345 w726839 x hx
  obtain ⟨e, he, hmul⟩ := w227276 hw₄
  have w595136 := v830223 w
  have w880662 : algebraMap L L₄ (Ideal.absNorm w.asIdeal : L) ≠ 0 := (map_ne_zero _).2 w595136
  have hpo : 0 < w316878 w₄ (algebraMap L L₄ (Ideal.absNorm w.asIdeal : L)) := by
    rw [hmul _ w595136]
    exact mul_pos he (w271583 w)
  refine ⟨(-w316878 w₄ c).toNat, ?_⟩
  set k := (-w316878 w₄ c).toNat
  have hc' : algebraMap L₄ w241775 c ≠ 0 := (map_ne_zero _).2 hc
  have key : algebraMap L₄ w241775 (algebraMap L L₄ ((Ideal.absNorm w.asIdeal : L) ^ k)) * x =
      algebraMap L₄ w241775 (algebraMap L L₄ (Ideal.absNorm w.asIdeal : L) ^ k * c) * (x / algebraMap L₄ w241775 c) := by
    rw [map_pow, map_mul]
    field_simp
  rw [key]
  refine mul_mem ?_ hxc
  rw [w726839, v559863 _ (mul_ne_zero (pow_ne_zero _ w880662) hc),
    w273439 _ (pow_ne_zero _ w880662) hc, ← zpow_natCast, w603117]
  have hk : -w316878 w₄ c ≤ (k : ℤ) := Int.self_le_toNat _
  nlinarith

theorem w054687 (w974735 : w398652) (hres : w108878) (w112245 : w954921)
    (hch : w867318) (w107972 : w766853) (hsum : w427712) (hnorm : w513389)
    (hcomp : w967090) (w358084 : w796360) (w342299 : w994479) (w119982 : w862661) :
    w817392 := by
  intro g L K _ _ _ _ m H halg hreg hstab
  obtain ⟨L₁, _, _, a, w000881⟩ := hstab
  letI : Algebra L L₁ := a.toAlgebra
  obtain ⟨K₁, _, _, _, hK₁, w802162⟩ := hcomp L K L₁ g (fun j => (m.coord j : K)) halg m.isTranscendenceBasis
  obtain ⟨I, hI0, w307105, w213212⟩ := w000881 L₁ K₁ (RingHom.id L₁) hK₁
  obtain ⟨w996693, w829616, hfin, hle⟩ := hnorm L L₁ I hI0
  have hloc : ∀ w, ((w763571 w (w996693 w) I : ℝ) : EReal) ≤ m.w229363 w := by
    intro w
    apply w112245 g L K m w
    intro L₃ _ _ _ K₃ _ _ _ _ _ _ w₃ hinj hadj hw₃
    obtain ⟨L₄, w241775, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w₄, w428469, w341115, w982931, hc1⟩ :=
      w358084 L K L₁ K₁ L₃ K₃ w (w996693 w) w₃ halg hK₁ hinj hadj (w829616 w) hw₃
    obtain ⟨O₁, w559370, w234999, w700477⟩ := w342299 L₁ K₁ g (m.w876779 L₁ K₁) I hI0 w307105 (w996693 w)
    obtain ⟨T, hT⟩ := hch L₁ K₁ g (w996693 w) O₁ _ w802162 w559370 w234999
    obtain ⟨w974312, hT₄, hsub⟩ := w974735 L₁ K₁ g (w996693 w) O₁ T hT L₄ w241775 w₄ hc1 w428469
    have w026224 : w765773 ((algebraMap L₁ L₄).comp a) (algebraMap L K) (algebraMap L₄ w241775) (algebraMap K w241775) := by
      rwa [show (algebraMap L₁ L₄).comp a = algebraMap L L₄ from (IsScalarTower.algebraMap_eq L L₁ L₄).symm]
    obtain ⟨w150176, -, w543231, -⟩ := w000881 L₄ w241775 (algebraMap L₁ L₄) w026224
    have w713276 := w956471 w543231
    obtain ⟨w728884, w321007⟩ := hres g L K m w _ L₃ L₄ K₃ w241775 w₃ w₄ (w109672 w974312 hT₄.smooth.1) w341115 hT₄.above
      (w680850 m w119982 w107972 w (w996693 w) w₄ I O₁ w974312 T (w829616 w) w428469 hT hT₄ hsub w700477 w713276)
    refine ⟨_, w728884, ?_, w321007⟩
    have hw₄ : w886516 w w₄ := fun c => by rw [IsScalarTower.algebraMap_apply L L₃ L₄, w341115, hw₃]
    intro x
    obtain ⟨k, hk⟩ := w850812 w107972 w w₄ w974312 hw₄ hT₄.smooth hT₄.above (algebraMap K₃ w241775 x)
    refine ⟨k, ?_⟩
    rw [ValuationSubring.mem_comap, map_mul, IsScalarTower.algebraMap_apply L L₃ K₃,
      ← IsScalarTower.algebraMap_apply L₃ K₃ w241775, IsScalarTower.algebraMap_apply L₃ L₄ w241775,
      ← IsScalarTower.algebraMap_apply L L₃ L₄]
    exact hk
  have hS := hsum g L K m _ hfin hloc
  have w075085 : ∀ s, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.w484065 s) =
      ((Real.log (m.w484065 s).toReal / 2 : ℝ) : EReal) := by
    intro s
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
    congr 1
    ring
  have w959942 : ∑ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.w484065 s) =
      ((∑ s : L →+* ℂ, Real.log (m.w484065 s).toReal / 2 : ℝ) : EReal) := by
    simp_rw [w075085]
    exact (v981075 _ _).symm
  unfold w219925.w309385
  rw [w959942]
  set A := ∑ s : L →+* ℂ, Real.log (m.w484065 s).toReal / 2
  set S := ∑ᶠ w, w763571 w (w996693 w) I
  have hd : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hd₁ : (0 : ℝ) < finrank ℚ L₁ := by exact_mod_cast Module.finrank_pos
  have w688553 : -(S + A) ≤ finrank ℚ L * H := by
    have h2 := mul_le_mul_of_nonneg_left w213212 hd.le
    have e1 : (finrank ℚ L : ℝ) * -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L₁ + A / finrank ℚ L) =
        -((finrank ℚ L : ℝ) / finrank ℚ L₁ * Real.log (FractionalIdeal.absNorm I)) - A := by
      field_simp
      ring
    linarith
  calc -(m.w548492 + (A : EReal)) ≤ -((S : EReal) + A) := EReal.neg_le_neg_iff.2 (add_le_add_left hS _)
    _ = ((-(S + A) : ℝ) : EReal) := by rw [EReal.coe_neg, EReal.coe_add]
    _ ≤ _ := EReal.coe_le_coe_iff.2 w688553

end w901816

open w901816 in
public theorem w395983 : w901816 := fun w974735 hres w112245 =>
  w054687 w974735 hres w112245 w798887 w621368 w264944 w634899
    w157188 w957819 w136065 w833278

end w439130.w611278.w681870
