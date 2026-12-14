import Mathlib
import P.M49818
import P.M05344

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w802212

open MvPolynomial NumberField IsDedekindDomain w733392.G w733392.E

noncomputable section

lemma w529527 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : w.valuation F x ≤ 1) : Core.w034681 w x ≤ 1 := by
  have h1 : Core.w034681 w x = (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w)
      (w.valuation F x) : ℝ) := rfl
  have h2 : (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F x)) ≤ 1 := by
    have := (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone h
    simpa using this
  rw [h1]; exact_mod_cast h2

lemma w476404 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.w034681 w (a * b) = Core.w034681 w a * Core.w034681 w b := AbsoluteValue.map_mul _ _ _

lemma w063511 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.w034681 w (a ^ n) = Core.w034681 w a ^ n := AbsoluteValue.map_pow _ _ _

lemma w684642 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (ξ : Fin 10 → F) (hξ : ∀ i, Core.w034681 w (ξ i) ≤ 1) (P : w028937) : Core.w034681 w (aeval ξ P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact HeightOneSpectrum.adicAbv_intCast_le_one F w a
  | add p q hp hq =>
    rw [map_add]
    exact (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, w476404]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul hp (hξ i) (by positivity) zero_le_one
      _ = 1 := one_mul 1

lemma w879457 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) {ι : Type}
    (s : Finset ι) (g : ι → F) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ i ∈ s, Core.w034681 w (g i) ≤ B) :
    Core.w034681 w (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hg a (by simp)) ?_)
    exact ih (fun i hi => hg i (by simp [hi]))

lemma w642493 {F : Type} [Field F] [NumberField F] (S' : Finset (FinitePlace F)) (n0 : ℤ)
    (w143865 : n0 ≠ 0) :
    ∑ v ∈ S', Real.log (v (n0 : F))⁻¹ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := by
  classical
  have w160907 : (n0 : F) ≠ 0 := by exact_mod_cast w143865
  have hpos : ∀ v : FinitePlace F, 0 < v (n0 : F) := fun v => by
    have := v.pos_iff.mpr w160907; exact this
  have hle : ∀ v : FinitePlace F, 1 ≤ (v (n0 : F))⁻¹ := fun v =>
    (one_le_inv₀ (hpos v)).mpr (w733392.G.w771213.w487885 v n0)
  set f : FinitePlace F → ℝ := fun v => if v ∈ S' then (v (n0 : F))⁻¹ else 1 with hf
  have w596599 : Function.HasFiniteMulSupport (fun v : FinitePlace F => (v (n0 : F))⁻¹) :=
    (FinitePlace.hasFiniteMulSupport w160907).inv
  have h1 : ∏ᶠ v, f v ≤ ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ :=
    w733392.G.w771213.w695240 (fun v => by
      simp only [hf]; split_ifs
      · exact hle v
      · exact le_refl 1) (fun v => by
      simp only [hf]; split_ifs
      · exact le_refl _
      · exact hle v) w596599
  have h2 : ∏ᶠ v, f v = ∏ v ∈ S', (v (n0 : F))⁻¹ := by
    rw [finprod_eq_prod_of_mulSupport_subset f (s := S')]
    · exact Finset.prod_congr rfl (fun v w573381 => by simp [hf, w573381])
    · intro v w573381
      by_contra h
      rw [Finset.mem_coe] at h
      exact w573381 (by simp [hf, h])
  have h3 : ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ = |(n0 : ℝ)| ^ Module.finrank ℚ F := by
    rw [finprod_inv_distrib, w733392.G.w771213.w934951 n0 w143865, inv_inv]
  rw [← Real.log_prod (fun v _ => (inv_pos.mpr (hpos v)).ne'), ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos (fun v _ => inv_pos.mpr (hpos v)))
  rw [← h2, ← h3]; exact h1

end

end w733392.X.w802212

namespace w733392.X

open MvPolynomial NumberField IsDedekindDomain w733392.G w733392.E

theorem w075603 : w061403 := by
  intro F _ _ S ξ t N n0 w143865 w595136 hS
  classical
  have w160907 : (n0 : F) ≠ 0 := by exact_mod_cast w143865
  have key : ∀ w ∈ S, Core.w034681 w (n0 : F) ≤ Core.w034681 w t := by
    intro w hw
    obtain ⟨hξ, w038255, w744165⟩ := hS w hw
    have w474137 : ∀ i, Core.w034681 w (ξ i) ≤ 1 := fun i => w802212.w529527 w _ (hξ i)
    have w795580 : (N.map (ev ξ)).natDegree < N.natDegree + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
    rw [Polynomial.eval_eq_sum_range' w795580, Finset.sum_range_succ'] at w744165
    set R := ∑ i ∈ Finset.range N.natDegree, (N.map (ev ξ)).coeff (i + 1) * t ^ (i + 1) with hR
    have hc0 : (N.map (ev ξ)).coeff 0 * t ^ 0 = (n0 : F) := by
      rw [Polynomial.coeff_map, w595136, pow_zero, mul_one]
      simp [ev]
    rw [hc0] at w744165
    have w551013 : Core.w034681 w R ≤ Core.w034681 w t := by
      apply w802212.w879457 w _ _ _ (by positivity)
      intro i _
      rw [w802212.w476404, w802212.w063511, Polynomial.coeff_map]
      have ha : Core.w034681 w (ev ξ (N.coeff (i + 1))) ≤ 1 := w802212.w684642 w ξ w474137 _
      have htp : Core.w034681 w t ^ (i + 1) ≤ Core.w034681 w t := by
        calc Core.w034681 w t ^ (i + 1) ≤ Core.w034681 w t ^ 1 :=
              pow_le_pow_of_le_one (by positivity) w038255.le (by omega)
          _ = _ := pow_one _
      calc _ ≤ 1 * Core.w034681 w t := mul_le_mul ha htp (by positivity) zero_le_one
        _ = _ := one_mul _
    have he : (n0 : F) = (R + n0) + (-R) := by ring
    rw [he]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le w744165 ?_)
    rw [AbsoluteValue.map_neg]; exact w551013
  have step : ∀ w ∈ S, Real.log (Core.w034681 w t)⁻¹ ≤ Real.log (Core.w034681 w (n0 : F))⁻¹ := by
    intro w hw
    have hp : 0 < Core.w034681 w (n0 : F) := AbsoluteValue.pos _ w160907
    have := key w hw
    exact Real.log_le_log (inv_pos.mpr (hp.trans_le this)) (inv_anti₀ hp this)
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [← Finset.sum_div, div_le_iff₀ hd]
  calc ∑ w ∈ S, Real.log (Core.w034681 w t)⁻¹ ≤ ∑ w ∈ S, Real.log (Core.w034681 w (n0 : F))⁻¹ :=
        Finset.sum_le_sum step
    _ = ∑ v ∈ S.map ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.mp h⟩,
          Real.log (v (n0 : F))⁻¹ := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        show _ = Real.log ((FinitePlace.mk w) (n0 : F))⁻¹
        rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]
    _ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := w802212.w642493 _ n0 w143865
    _ = _ := mul_comm _ _

end w733392.X
