import Mathlib
import P.M33870
import P.M20871
import P.M60344

namespace v648205.w538264

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem w622888 (w673464 : w740790) {K : Type} [Field K] [NumberField K]
    {c : w043154 K} {M : Type} [Field M] [NumberField M] (h : w305961 c M) : c.w124057 := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, w701250, w759487⟩ := h
  obtain ⟨Z, w675658, w025614, w822317⟩ := w673464 M
  refine ⟨f, hf, hfeq, ?_⟩
  intro s hs w596599
  have hF : Differentiable ℂ (fun t => f t * g t - E t * Z t) :=
    (hf.mul hg).sub (hE.mul w675658)
  have hFa : AnalyticOnNhd ℂ (fun t => f t * g t - E t * Z t) Set.univ :=
    fun z _ => hF.analyticAt z
  have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {t : ℂ | 1 < t.re} := by norm_num
  have w000881 : (fun t => f t * g t - E t * Z t) =ᶠ[nhds (2 : ℂ)] 0 := by
    filter_upwards [hopen.mem_nhds h2] with t ht
    have ht' : 1 < t.re := ht
    simp only [Pi.zero_apply]
    rw [w025614 t ht', w759487 t ht', sub_self]
  have w579418 := hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) w000881 (Set.mem_univ s)
  simp only [Pi.zero_apply, w596599, zero_mul, zero_sub, neg_eq_zero] at w579418
  have w796781 : Z s = 0 := (mul_eq_zero.mp w579418).resolve_left (w701250 s hs)
  exact w822317 s hs w796781

end

end v648205.w538264
