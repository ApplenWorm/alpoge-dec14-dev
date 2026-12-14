module

public import P.M56375
public import P.M95519

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961

theorem w653511 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → ℝ}
    {G : Ω → ℝ × ℝ} (hf : Measurable f) (int : Integrable f ν) (hG : Measurable G)
    (h : ∀ a b, ∫ ω in G ⁻¹' (Ici a ×ˢ Ici b), f ω ∂ν = 0) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (w318804 : Integrable (fun ω => f ω * F (G ω)) ν) : ∫ ω, f ω * F (G ω) ∂ν = 0 := by
  let part : (Ω → ℝ) → Measure (ℝ × ℝ) := fun u => (ν.withDensity fun ω => (u ω).toNNReal).map G
  have w627073 : ∀ u, Measurable u → ∀ F : ℝ × ℝ → ℝ, Measurable F →
      ∫ p, F p ∂part u = ∫ ω, max (u ω) 0 * F (G ω) ∂ν := fun u hu F hF => by
    rw [integral_map hG.aemeasurable hF.aestronglyMeasurable, integral_withDensity_eq_integral_smul hu.real_toNNReal]
    rfl
  have split : ∀ F : ℝ × ℝ → ℝ, Measurable F → Integrable (fun ω => f ω * F (G ω)) ν →
      ∫ ω, f ω * F (G ω) ∂ν = ∫ p, F p ∂part f - ∫ p, F p ∂part (-f) := fun F hF hi => by
    have dom : ∀ u : Ω → ℝ, Measurable u → (∀ ω, |u ω| = |f ω|) →
        Integrable (fun ω => max (u ω) 0 * F (G ω)) ν := fun u hu e =>
      hi.mono ((hu.max measurable_const).mul (hF.comp hG)).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs (f ω), ← e]
        exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (norm_nonneg _))
    rw [w627073 f hf F hF, w627073 (-f) hf.neg F hF,
      ← integral_sub (dom f hf fun _ => rfl) (dom (-f) hf.neg fun _ => abs_neg _)]
    simp only [← sub_mul, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
  have fin : ∀ u, Integrable u ν → IsFiniteMeasure (part u) := fun u hu =>
    have : IsFiniteMeasure (ν.withDensity fun ω => (u ω).toNNReal) := isFiniteMeasure_withDensity_ofReal hu.2
    inferInstanceAs (IsFiniteMeasure (Measure.map _ _))
  have := fin f int
  have := fin (-f) int.neg
  have eq : part f = part (-f) := w560912.w547726 fun a b => by
    have hs : MeasurableSet (Ici a ×ˢ Ici b) := measurableSet_Ici.prod measurableSet_Ici
    have e : ∀ ω, f ω * (Ici a ×ˢ Ici b).indicator 1 (G ω) = (G ⁻¹' (Ici a ×ˢ Ici b)).indicator f ω := fun ω => by
      by_cases hω : G ω ∈ Ici a ×ˢ Ici b
      · rw [indicator_of_mem hω, indicator_of_mem (mem_preimage.2 hω), Pi.one_apply, mul_one]
      · rw [indicator_of_notMem hω, indicator_of_notMem (mt mem_preimage.1 hω), mul_zero]
    have := split ((Ici a ×ˢ Ici b).indicator 1) (measurable_one.indicator hs)
      (by simpa only [e] using int.indicator (hG hs))
    simp only [e] at this
    rw [integral_indicator (hG hs), h, integral_indicator_one hs, integral_indicator_one hs] at this
    linarith
  rw [split F hF w318804, eq, sub_self]

namespace w560912
open w903466
variable {L : Type*} [w694147 L]

private theorem w019925 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! w713276
  have := measure_mono_null (s := Ioo l a) (fun b hb => w713276 b hb) ae
  simp [hl.not_ge] at this

theorem w998341 {x y : w560912 L} (hx : x.v463997 = 0) (h : ∀ a, 0 ≤ w530770 (v777704 (y.step a)) x) (h0 : w530770 y x = 0)
    (a : ℝ) : w530770 (v777704 (y.step a)) x = 0 := by
  have int := w527455 y x
  rw [w447700] at h0
  simp only [hx, ite_self, sub_zero] at int h0
  exact w019925 ((integral_eq_zero_iff_of_nonneg h int).1 h0)
    (((w491093.comp (Continuous.prodMk_left x)).tendsto _).comp (w646039 y a))

theorem w946504 (c : ℝ≥0) (x : w560912 L) : (c • x).v008408 = x.v008408.map fun t : ℝ => c * t :=
  w556583 _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [w903466.v720974, w767154]
      split_ifs with h
      · rw [eq_univ_of_forall (s := _ ⁻¹' Ici a) fun t => by simpa using h, w501527, v296260]
      · rw [eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun t => by simpa using h, measureReal_empty, w694147.val_bot]
    · rw [w927538 hc, ← w212221, preimage_const_mul_Ici₀ _ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))]

theorem w173550 {x y : w560912 L} (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) :
    w663959 x y = x.v008408.prod y.v008408 :=
  w562734 _ _ fun a b => by rw [measureReal_prod_prod, w212221, w212221, h]

def w848562 (x y : w560912 L) (a : ℝ) : ℝ := ∫ p in univ ×ˢ Ici a, p.1 ^ 2 ∂w663959 x y

theorem w444812 (x y : w560912 L) (a : ℝ) : 0 ≤ w848562 x y a := integral_nonneg fun _ => sq_nonneg _

theorem w928803 (x y : w560912 L) (a : ℝ) : w848562 x y a ≤ w225675 x ^ 2 := by
  rw [w748461, ← w687610 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
  exact setIntegral_le_integral (w317781 x y).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)

theorem w670866 {x y : w560912 L} (h : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b))
    (a : ℝ) : w848562 x y a = val (y.step a) * w225675 x ^ 2 := by
  have := setIntegral_prod_mul (μ := x.v008408) (ν := y.v008408) (fun s : ℝ => s ^ 2) (fun _ : ℝ => (1 : ℝ)) univ (Ici a)
  simp only [mul_one, setIntegral_univ, setIntegral_const, smul_eq_mul] at this
  rw [w848562, w173550 h, this, w212221, w748461, mul_comm]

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
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Flat L ν), ∀ j, Φ.Rep (fun ω => ω j) (x j) := by
  obtain ⟨ν, fin, w499190, iso, add, smul, coord, law, -⟩ := h.w481693
  have zero : w499190 0 = 0 := by simpa using smul 0 0
  have w744208 : ∀ f g, w530770 (w499190 f) (w499190 g) = ∫ ω, f ω * g ω ∂ν := fun f g => by
    have : w530770 (w499190 f) (w499190 g) = inner ℝ g f := by
      rw [w530770, w225675, w225675, ← zero, iso.dist_eq, iso.dist_eq, iso.dist_eq, dist_zero_right, dist_zero_right,
        dist_eq_norm, norm_sub_sq_real, real_inner_comm]
      ring
    rw [this, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
  refine ⟨ν, fin, ⟨fun f y => Measurable f ∧ ∃ F : Lp ℝ 2 ν, F =ᵐ[ν] f ∧ w499190 F = y, fun h => h.1, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, fun j => ⟨measurable_pi_apply j, (coord j).imp fun F hF => ⟨hF.1, hF.2.1⟩⟩⟩
  · rintro f _ ⟨-, F, e, rfl⟩
    exact (Lp.memLp F).ae_eq e
  · exact fun hf h2 => ⟨_, hf, h2.toLp _, h2.coeFn_toLp, rfl⟩
  · rintro f g _ _ ⟨hf, F, e, rfl⟩ ⟨hg, G, e', rfl⟩
    exact ⟨hf.add hg, F + G, (Lp.coeFn_add F G).trans (e.add e'), add F G⟩
  · rintro c f _ ⟨hf, F, e, rfl⟩
    exact ⟨hf.const_mul _, (c : ℝ) • F, (Lp.coeFn_smul _ F).trans (e.const_smul (c : ℝ)), smul c F⟩
  · rintro f g _ _ ⟨-, F, e, rfl⟩ ⟨-, G, e', rfl⟩
    exact (w744208 F G).trans (integral_congr_ae (e.mul e'))
  · rintro f _ ⟨-, F, e, rfl⟩
    rw [law, Measure.map_congr e]

end w560912
end w357961
