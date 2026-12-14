module

public import P.M48627

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.Flat
open w903466
open w919496 (w088851)
variable {L : Type*} [w694147 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : w560912 L} {A B : Set Ω} {S T : L}

private theorem w386651 (hx : Φ.Rep f x) : Integrable (fun ω => f ω ^ 2) ν :=
  (Φ.memLp hx).integrable_sq

private theorem v817523 (hx : Φ.Rep f x) (hy : Φ.Rep g y) :
    Integrable (fun ω => f ω * g ω) ν :=
  (Φ.memLp hx).integrable_mul (Φ.memLp hy)

theorem w803044 (hx : Φ.Rep f x) : w225675 x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← w206583, Φ.w360990 hx hx]; simp only [sq]

theorem w375710 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  rw [v758105, w803044 hx, w803044 hy, Φ.w360990 hx hy, ← integral_add (w386651 hx) (w386651 hy),
    ← integral_const_mul, ← integral_sub (f := fun ω => f ω ^ 2 + g ω ^ 2)
    ((w386651 hx).add (w386651 hy)) ((v817523 hx hy).const_mul 2)]
  congr 1; funext ω; ring

theorem v633342 (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using w375710 hx hy

theorem v665726 (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => (0 : ℝ)) measurable_const MemLp.zero'
  have : w225675 x ^ 2 = 0 := by simpa using w803044 hx
  rwa [w196176.1 (pow_eq_zero_iff two_ne_zero |>.1 this)] at hx

theorem w571808 (Φ : Flat L ν) : ν.real univ = v296260 L := by
  have h := w501527 (0 : w560912 L)
  rw [Φ.law (v665726 Φ), measureReal_def, Measure.map_apply measurable_const MeasurableSet.univ,
    preimage_univ] at h
  rw [measureReal_def, h]

theorem w997185 (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← w212221, Φ.law hx, measureReal_def, measureReal_def,
    Measure.map_apply (Φ.w766448 hx) measurableSet_Ici]

theorem w358507 (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ t, F t ∂x.v008408 = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.w766448 hx).aemeasurable hF.aestronglyMeasurable]

theorem w664658 (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.v008408 ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx]
  exact integrable_map_measure hF.aestronglyMeasurable (Φ.w766448 hx).aemeasurable

structure w820043 (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  w766448 : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (v777704 S)

theorem w820043.w360990 (hS : Φ.w820043 A S) (hx : Φ.Rep f x) : w530770 (v777704 S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.w360990 hS.rep hx, ← integral_indicator hS.w766448]
  congr 1; funext ω
  by_cases hω : ω ∈ A <;> simp [hω]

theorem w820043.v709744 (hS : Φ.w820043 A S) (hT : Φ.w820043 B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← w229852, Φ.w360990 hS.rep hT.rep, ← integral_indicator_one (hS.w766448.inter hT.w766448)]
  rw [inter_indicator_one]; rfl

theorem w820043.v994837 (hS : Φ.w820043 A S) : val S = ν.real A := by
  simpa using hS.v709744 hS

theorem w820043.mono (hS : Φ.w820043 A S) (hT : Φ.w820043 B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 <| w088851 inf_le_left <| le_of_eq <| by
    rw [hS.v709744 hT, inter_eq_left.2 h, hS.v994837]

variable [IsFiniteMeasure ν]
theorem w380268 (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.w820043 A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have pre : ∀ a, A.indicator (1 : Ω → ℝ) ⁻¹' Ici a =
      if a ≤ 0 then univ else if a ≤ 1 then A else ∅ := fun a => by
    ext ω; by_cases hω : ω ∈ A <;> split_ifs <;> simp [hω] <;> linarith
  have hx' : x = v777704 (x.step 1) := by
    ext a
    have w573381 := w997185 hx a
    rw [pre] at w573381
    rw [w340612]
    split_ifs at w573381 ⊢ with h0 h1
    · exact w088851 le_top (by rw [w573381, w571808 Φ]; rfl)
    · refine (w088851 (x.anti h1) ?_).symm
      rw [w573381, w997185 hx 1, pre]; norm_num
    · exact (w088851 bot_le (by simp [w573381, w694147.val_bot (L := L)])).symm
  exact hx' ▸ hx

theorem w820043.v467638 (hS : Φ.w820043 A S) (hT : Φ.w820043 B T) : Φ.w820043 (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := w380268 Φ (hS.w766448.inter hT.w766448)
  have hle : U ≤ S ⊓ T := le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right)
  exact w088851 hle (le_of_eq (by rw [hS.v709744 hT, hU.v994837])) ▸ hU

theorem w820043.v479243 (hS : Φ.w820043 A S) (hT : Φ.w820043 B T) : Φ.w820043 (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := w380268 Φ (hS.w766448.union hT.w766448)
  have hle : S ⊔ T ≤ U := sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right)
  have w573381 : val U ≤ val (S ⊔ T) := by
    linarith [w919496.w391512 S T, measureReal_union_add_inter (μ := ν) (s := A) hT.w766448,
      hS.v709744 hT, hS.v994837, hT.v994837, hU.v994837]
  exact (w088851 hle w573381).symm ▸ hU

private theorem w355297 (x : w560912 L) : w663959 x x = x.v008408.map fun t => (t, t) := by
  refine (w562734 (μ := x.v008408.map fun t => (t, t)) x x fun a b => ?_)
  rw [measureReal_def, Measure.map_apply (measurable_id'.prodMk measurable_id')
    (measurableSet_Ici.prod measurableSet_Ici), ← measureReal_def]
  have e : (fun t : ℝ => (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext t; simp
  rw [e, w212221]
  rcases le_total a b with hab | hab <;> simp [hab, x.anti hab]

private theorem w020391 (hx : Φ.Rep f x) (a : ℝ) :
    w530770 (v777704 (x.step a)) x = ∫ ω in f ⁻¹' Ici a, f ω ∂ν := by
  have hm : Measurable fun t : ℝ => if a ≤ t then t else 0 :=
    Measurable.ite measurableSet_Ici measurable_id measurable_const
  have w304552 : Measurable fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0 :=
    Measurable.ite (measurableSet_Ici.preimage measurable_fst) measurable_snd measurable_const
  rw [w315221, w355297, integral_map (measurable_id'.prodMk measurable_id').aemeasurable
    w304552.aestronglyMeasurable]
  dsimp only
  rw [w358507 hx hm, ← integral_indicator (measurableSet_Ici.preimage (Φ.w766448 hx))]
  congr 1

theorem w379873 (hx : Φ.Rep f x) (a : ℝ) : Φ.w820043 (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨U, hU⟩ := w380268 Φ (measurableSet_Ici.preimage (Φ.w766448 hx))
  have hvU : val U = val (x.step a) := by rw [hU.v994837, w997185 hx]
  have hip := sub_eq_zero.2 ((w020391 hx a).trans (hU.w360990 hx).symm)
  rw [w881173, w881173,
    ← integral_sub (w164374 _ x) (w164374 _ x)] at hip
  have hnn : ∀ b, 0 ≤ (val (x.step a ⊓ x.step b) - if b ≤ 0 then val (x.step a) else 0) -
      (val (U ⊓ x.step b) - if b ≤ 0 then val U else 0) := fun b => by
    rw [hvU, sub_sub_sub_cancel_right, sub_nonneg]
    rcases le_or_gt b a with hb | hb
    · rw [inf_eq_left.2 (x.anti hb), ← hvU]; exact w472769 inf_le_left
    · rw [inf_eq_right.2 (x.anti hb.le)]; exact w472769 inf_le_right
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    ((w164374 _ x).sub (w164374 _ x))).1 hip
  have hle : U ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    have w713276 : (ae (volume.restrict (Ioo b a))).NeBot := by
      rw [ae_neBot]; simpa using hb
    obtain ⟨t, ht, w378312⟩ := ((ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo b a))).and
      (ae_restrict_of_ae hae)).exists
    have e : val (U ⊓ x.step t) = val U := by
      simp only [Pi.zero_apply, hvU, sub_sub_sub_cancel_right, inf_eq_left.2 (x.anti ht.2.le)]
        at w378312
      linarith
    exact (inf_eq_left.1 (w088851 inf_le_left e.ge)).trans (x.anti ht.1.le)
  exact w088851 hle hvU.ge ▸ hU

theorem w468427 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : w663959 x y = ν.map fun ω => (f ω, g ω) := by
  refine w562734 x y fun a b => ?_
  rw [measureReal_def, Measure.map_apply ((Φ.w766448 hx).prodMk (Φ.w766448 hy))
    (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, ← measureReal_def,
    (w379873 hx a).v709744 (w379873 hy b)]

theorem w396899 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ w530770 (v777704 (y.step a ⊓ z.step b)) x)
    (sup : ∀ a b, 0 ≤ w530770 (v777704 (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, w530770 (v777704 (y.step a)) x = 0) (w333658 : ∀ b, w530770 (v777704 (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (w318804 : Integrable (fun ω => f ω * F (g ω, h ω)) ν) :
    ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hf := (Φ.memLp hx).integrable one_le_two
  refine w653511 (G := fun ω => (g ω, h ω)) (Φ.w766448 hx) hf
    ((Φ.w766448 hy).prodMk (Φ.w766448 hz)) (fun a b => ?_) hF w318804
  have hA := w379873 hy a
  have hB := w379873 hz b
  have key : w530770 (v777704 (y.step a ⊔ z.step b)) x + w530770 (v777704 (y.step a ⊓ z.step b)) x
      = w530770 (v777704 (y.step a)) x + w530770 (v777704 (z.step b)) x := by
    rw [(hA.v479243 hB).w360990 hx, (hA.v467638 hB).w360990 hx, hA.w360990 hx, hB.w360990 hx,
      ← integral_indicator (hA.w766448.union hB.w766448), ← integral_indicator (hA.w766448.inter hB.w766448),
      ← integral_indicator hA.w766448, ← integral_indicator hB.w766448,
      ← integral_add (hf.indicator (hA.w766448.union hB.w766448)) (hf.indicator (hA.w766448.inter hB.w766448)),
      ← integral_add (hf.indicator hA.w766448) (hf.indicator hB.w766448)]
    simp only [indicator_union_add_inter_apply]
  rw [mk_preimage_prod, ← (hA.v467638 hB).w360990 hx]
  linarith [inf a b, sup a b, hy0 a, w333658 b]

theorem w903528 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) :
    w848562 x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  have hG := (Φ.w766448 hx).prodMk (Φ.w766448 hy)
  rw [w848562, w468427 hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici)
    (measurable_fst.pow_const 2).aestronglyMeasurable hG.aemeasurable, mk_preimage_prod,
    preimage_univ, univ_inter]

theorem w981332 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) :
    w848562 (c • x) y a = c ^ 2 * w848562 x y a := by
  rw [w903528 (Φ.smul c hx) hy, w903528 hx hy, ← integral_const_mul]
  congr 1; funext ω; ring

theorem w093681 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) :
    w848562 (x ⊞₂ y) z a = w848562 x z a + w848562 y z a := by
  rw [w903528 (Φ.add hx hy) hz, w903528 hx hz, w903528 hy hz]
  simp only [add_sq', mul_assoc]
  have w674330 := (w386651 hx).restrict (s := h ⁻¹' Ici a)
  have w399631 := (w386651 hy).restrict (s := h ⁻¹' Ici a)
  rw [integral_add (f := fun ω => f ω ^ 2 + g ω ^ 2) (w674330.add w399631)
    (((v817523 hx hy).restrict).const_mul 2), integral_add w674330 w399631, integral_const_mul, h0,
    mul_zero, add_zero]

theorem w016690 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(w848562 x z a) - √(w848562 y z a)| ≤ dist x y := by
  have hB : MeasurableSet (h ⁻¹' Ici a) := measurableSet_Ici.preimage (Φ.w766448 hz)
  obtain ⟨x', hx'⟩ := Φ.ex ((Φ.w766448 hx).indicator hB) ((Φ.memLp hx).indicator hB)
  obtain ⟨y', hy'⟩ := Φ.ex ((Φ.w766448 hy).indicator hB) ((Φ.memLp hy).indicator hB)
  have e : ∀ {k : Ω → ℝ} {w w' : w560912 L}, Φ.Rep k w → Φ.Rep ((h ⁻¹' Ici a).indicator k) w' →
      w848562 w z a = w225675 w' ^ 2 := fun hw hw' => by
    rw [w903528 hw hz, w803044 hw', ← integral_indicator hB]
    congr 1; funext ω
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω]
  have hd : dist x' y' ^ 2 ≤ dist x y ^ 2 := by
    rw [w375710 hx' hy', w375710 hx hy]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
      ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω, sq_nonneg]
  rw [e hx hx', e hy hy', Real.sqrt_sq (w603083 _), Real.sqrt_sq (w603083 _)]
  exact (abs_dist_sub_le x' y' 0).trans
    ((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hd)

theorem w668475 (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ}
    (hc : ∀ a, w848562 x y a = val (y.step a) * c) {F : ℝ → ℝ} (hF : Measurable F)
    (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν) (i₂ : Integrable (fun ω => F (g ω)) ν) :
    ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · have w573381 : ∀ a, val (y.step a) = 0 := fun a => le_antisymm
      (by nlinarith [w919790 (y.step a), w444812 x y a, hc a]) (w919790 _)
    have r := w571808 Φ
    rw [← (by simpa [w573381] using w389876 y : 0 = v296260 L), measureReal_eq_zero_iff] at r
    simp [Measure.measure_univ_eq_zero.1 r]
  · have hg := Φ.w766448 hy
    have fin : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)) :=
      isFiniteMeasure_withDensity (w386651 hx).lintegral_lt_top.ne
    have hmeas : (ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)).map g =
        ENNReal.ofReal c • ν.map g := by
      refine Measure.ext_of_Ici _ _ fun a => ?_
      rw [Measure.map_apply hg measurableSet_Ici,
        withDensity_apply _ (measurableSet_Ici.preimage hg), Measure.smul_apply,
        Measure.map_apply hg measurableSet_Ici, smul_eq_mul,
        ← ofReal_integral_eq_lintegral_ofReal (w386651 hx).integrableOn
          (Eventually.of_forall fun ω => sq_nonneg (f ω)), ← w903528 hx hy, hc a, w997185 hy,
        ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
    have e1 : ∫ t, F t ∂((ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)).map g) =
        ∫ ω, f ω ^ 2 * F (g ω) ∂ν := by
      rw [integral_map hg.aemeasurable hF.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul
          ((Φ.w766448 hx).pow_const 2).ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext ω; simp [sq_nonneg]
    rw [← e1, hmeas, integral_smul_measure, integral_map hg.aemeasurable hF.aestronglyMeasurable,
      ENNReal.toReal_ofReal hc0, smul_eq_mul]

end w357961.w560912.Flat
