module

public import P.M56375
public import P.M95519

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961

theorem w653511 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (w318804 : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let μ₁ := (ν.withDensity fun ω => ENNReal.ofReal (f ω)).map G
  let μ₂ := (ν.withDensity fun ω => ENNReal.ofReal (-f ω)).map G
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.2
  have : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (-f ω)) :=
    isFiniteMeasure_withDensity_ofReal int.neg.2
  have push : ∀ g : Ω → ℝ, Measurable g → ∀ H : ℝ × ℝ → ℝ, Measurable H →
      ∫ p, H p ∂(ν.withDensity fun ω => ENNReal.ofReal (g ω)).map G
        = ∫ ω, max (g ω) 0 * H (G ω) ∂ν := by
    intro g hg H hH
    rw [integral_map hG.aemeasurable hH.aestronglyMeasurable]
    erw [integral_withDensity_eq_integral_smul hg.real_toNNReal]
    simp [NNReal.smul_def, Real.coe_toNNReal']
  have split : ∀ H : ℝ × ℝ → ℝ, Measurable H → Integrable (fun ω => f ω * H (G ω)) ν →
      ∫ ω, f ω * H (G ω) ∂ν = ∫ p, H p ∂μ₁ - ∫ p, H p ∂μ₂ := by
    intro H hH hi
    have part : ∀ g : Ω → ℝ, Measurable g → (∀ ω, |g ω| ≤ |f ω|) →
        Integrable (fun ω => max (g ω) 0 * H (G ω)) ν := fun g hg hgf =>
      hi.norm.mono' ((hg.max measurable_const).mul (hH.comp hG)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simp only [norm_mul, Real.norm_eq_abs]; gcongr ?_ * _
          rcases le_total (g ω) 0 with hg0 | hg0 <;> simp [hg0, hgf ω])
    rw [push f hf H hH, push (fun ω => -f ω) hf.neg H hH,
      ← integral_sub (part f hf fun _ => le_rfl)
        (part (fun ω => -f ω) hf.neg fun _ => (abs_neg _).le)]
    congr 1 with ω
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have eq : μ₁ = μ₂ := by
    refine w560912.w547726 fun a b => ?_
    have hQ : MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e : (fun ω => f ω * (Ici a ×ˢ Ici b).indicator 1 (G ω))
        = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f := by
      ext ω; simp only [Set.indicator, Pi.one_apply, mem_preimage]; split_ifs <;> simp
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_const.indicator hQ)
      (e ▸ int.indicator (hG hQ))
    rw [integral_indicator_one hQ, integral_indicator_one hQ, e, integral_indicator (hG hQ), h]
      at this
    linarith
  rw [split F hF w318804, eq, sub_self]

namespace w560912
open w903466
variable {L : Type*} [w694147 L]

private theorem w380018 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra w713276
  obtain ⟨l, hl, hsub⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually (eventually_ne_nhds w713276))
  have w532567 : volume (Ioo l a) = 0 :=
    measure_mono_null (fun b hb => by simpa using hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at w532567
  linarith [mem_Iio.1 hl]

theorem w998341 {x y : w560912 L} (hx : x.v463997 = 0)
    (h : ∀ a, 0 ≤ w530770 (v777704 (y.step a)) x) (h0 : w530770 y x = 0)
    (a : ℝ) : w530770 (v777704 (y.step a)) x = 0 := by
  let g : ℝ → ℝ := fun b => w530770 (v777704 (y.step b)) x
  have hg : (fun b => w530770 (v777704 (y.step b)) x - if b ≤ 0 then x.v463997 else 0) = g := by
    ext b; simp [g, hx]
  have int : Integrable g := hg ▸ w527455 y x
  have hint : ∫ b, g b = 0 := by rw [← h0, w447700 y x, hg]
  refine w380018 ((integral_eq_zero_iff_of_nonneg (fun b => h b) int).1 hint) ?_
  exact ((w491093.comp (continuous_id.prodMk continuous_const)).tendsto _).comp
    (w646039 y a)

theorem w946504 (c : ℝ≥0) (x : w560912 L) : (c • x).v008408 = x.v008408.map fun t : ℝ => c * t := by
  have hm : Measurable fun t : ℝ => (c : ℝ) * t := measurable_const.mul measurable_id
  refine (w556583 (c • x) (μ := x.v008408.map fun t : ℝ => (c : ℝ) * t) fun a => ?_)
  rw [map_measureReal_apply hm measurableSet_Ici]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [w903466.v720974, w767154]
    by_cases ha : a ≤ 0 <;> simp [ha, w501527, v296260, w694147.val_bot]
  · have hc' : (0 : ℝ) < c := by positivity
    have : (fun t : ℝ => (c : ℝ) * t) ⁻¹' Ici a = Ici (a / c) := by
      ext t; simp [div_le_iff₀' hc']
    rw [this, w212221, w927538 hc]

theorem w173550 {x y : w560912 L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    w663959 x y = x.v008408.prod y.v008408 := by
  refine (w562734 x y (μ := x.v008408.prod y.v008408) fun a b => ?_)
  rw [measureReal_prod_prod, w212221, w212221, h]

def w848562 (x y : w560912 L) (a : ℝ) : ℝ := ∫ p in univ ×ˢ Ici a, p.1 ^ 2 ∂w663959 x y

theorem w444812 (x y : w560912 L) (a : ℝ) : 0 ≤ w848562 x y a :=
  integral_nonneg fun p => sq_nonneg p.1

theorem w928803 (x y : w560912 L) (a : ℝ) : w848562 x y a ≤ w225675 x ^ 2 := by
  rw [w748461, ← w687610 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (w317781 x y).integrable_sq
    (Eventually.of_forall fun p => sq_nonneg p.1)

theorem w670866 {x y : w560912 L}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b))
    (a : ℝ) : w848562 x y a = val (y.step a) * w225675 x ^ 2 := by
  rw [w848562, w173550 h, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_fun_fst (fun t : ℝ => t ^ 2), measureReal_restrict_apply_univ, w212221, w748461,
    smul_eq_mul]

structure Flat (L : Type*) [w694147 L] {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) where
  Rep : (Ω → ℝ) → w560912 L → Prop
  w766448 : ∀ {f x}, Rep f x → Measurable f
  memLp : ∀ {f x}, Rep f x → MemLp f 2 ν
  ex : ∀ {f}, Measurable f → MemLp f 2 ν → ∃ x, Rep f x
  add : ∀ {f g x y}, Rep f x → Rep g y → Rep (fun ω => f ω + g ω) (x ⊞₂ y)
  smul : ∀ (c : ℝ≥0) {f x}, Rep f x → Rep (fun ω => c * f ω) (c • x)
  w360990 : ∀ {f g x y}, Rep f x → Rep g y → w530770 x y = ∫ ω, f ω * g ω ∂ν
  law : ∀ {f x}, Rep f x → x.v008408 = ν.map f

theorem w469112.w079459 {J : Type} [Fintype J] {x x' : J → w560912 L} (h : w469112 x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Flat L ν),
      ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, w499190, iso, w081924, w239453, w721131, w451795, -⟩ := h.w481693
  have w523585 : w499190 0 = 0 := by simpa using w239453 0 0
  have w048277 : ∀ F, w225675 (w499190 F) = ‖F‖ := fun F => by
    rw [w903466.w225675, ← w523585, iso.dist_eq, dist_zero_right]
  have w744208 : ∀ F G : Lp ℝ 2 ν, w530770 (w499190 F) (w499190 G) = ∫ ω, F ω * G ω ∂ν := fun F G => by
    have hi : inner ℝ F G = ∫ ω, F ω * G ω ∂ν := by simp [L2.inner_def, mul_comm]
    rw [w903466.w530770, w048277, w048277, iso.dist_eq, dist_eq_norm, norm_sub_sq_real, ← hi]; ring
  have toLp_eq : ∀ {g : (J → ℝ) → ℝ} (hg : MemLp g 2 ν) (F : Lp ℝ 2 ν),
      (F : (J → ℝ) → ℝ) =ᵐ[ν] g → hg.toLp g = F := fun hg F hF =>
    Lp.ext (hg.coeFn_toLp.trans hF.symm)
  refine ⟨ν, fin,
    { Rep := fun f z => Measurable f ∧ ∃ hf : MemLp f 2 ν, w499190 (hf.toLp f) = z
      w766448 := fun hz => hz.1
      memLp := fun hz => hz.2.1
      ex := fun w187845 hf => ⟨_, w187845, hf, rfl⟩
      add := ?_
      smul := ?_
      w360990 := ?_
      law := ?_ }, fun j => ?_⟩
  · rintro f g _ _ ⟨w187845, hf, rfl⟩ ⟨w894435, hg, rfl⟩
    refine ⟨w187845.add w894435, hf.add hg, ?_⟩
    rw [← w081924, toLp_eq _ _]
    exact (Lp.coeFn_add _ _).trans (hf.coeFn_toLp.add hg.coeFn_toLp)
  · rintro c f _ ⟨w187845, hf, rfl⟩
    refine ⟨measurable_const.mul w187845, hf.const_mul _, ?_⟩
    rw [← w239453, toLp_eq _ _]
    exact (Lp.coeFn_smul _ _).trans (hf.coeFn_toLp.mono fun ω e => by simp [e])
  · rintro f g _ _ ⟨-, hf, rfl⟩ ⟨-, hg, rfl⟩
    rw [w744208]
    exact integral_congr_ae (hf.coeFn_toLp.mul hg.coeFn_toLp)
  · rintro f _ ⟨-, hf, rfl⟩
    rw [w451795]
    exact Measure.map_congr hf.coeFn_toLp
  · obtain ⟨F, hF, hx, -⟩ := w721131 j
    exact ⟨measurable_pi_apply j, (Lp.memLp F).ae_eq hF, by rw [toLp_eq _ F hF, hx]⟩

end w560912
end w357961
