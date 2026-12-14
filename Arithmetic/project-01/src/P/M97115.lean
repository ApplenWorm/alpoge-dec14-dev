import P.M99354
import P.M22425
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace w675311.w776185.w548382
variable {n N : ℕ} {Z : w990568 n} {e : Z.M → w427199 N} {c c' : w289150 n Z.M} {q q' : E n → E N} {x : Z.M} {y : E n}

theorem v343061 (cl : w889430) (a : AnalyticAt ℂ q y) (a' : AnalyticAt ℂ q' y) (h : ∀ᶠ z in 𝓝 y, q z ≠ 0 ∧ q' z ≠ 0 ∧ w314679 (q z) = w314679 (q' z)) :
    ∃ s : E n → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q' z = s z • q z := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.self_of_nhds.1
  have b := analyticAt_pi_iff.1 a l
  refine ⟨fun z => q' z l / q z l, (analyticAt_pi_iff.1 a' l).fun_div b hl, ?_⟩
  filter_upwards [h, b.continuousAt.eventually_ne hl] with z u v
  obtain ⟨t, t0, w⟩ := (((cl N Empty Empty.elim (q z)).2.2.2.1 u.1).2.2 _ u.2.1).1 u.2.2
  have : q' z l / q z l = t := by rw [w, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ v]
  rw [this]
  exact ⟨t0, w⟩

theorem ev (h : v436660 e c q x) : ∀ᶠ x' in 𝓝 x, v436660 e c q x' :=
  ((c.open_source.eventually_mem h.2.1).and ((c.continuousAt h.2.1).eventually h.2.2.eventually_nhds)).mono fun _ a => ⟨h.1, a⟩

theorem val (h : v436660 e c q x) : (AnalyticAt ℂ q (c x) ∧ q (c x) ≠ 0) ∧ w314679 (q (c x)) = e x := by
  obtain ⟨a, b, d⟩ := h.2.2.self_of_nhds
  rw [c.left_inv h.2.1] at d
  exact ⟨⟨a, b⟩, d⟩

theorem w464246 (o : w240972) (h : w660551 c) (h' : w660551 c') (m : x ∈ c.source) (m' : x ∈ c'.source) : AnalyticAt ℂ (c' ∘ c.symm) (c x) :=
  o.w725849 n _ _ _ (v972529.w623332 m (by
    filter_upwards [c.open_source.mem_nhds m, c'.open_source.mem_nhds m'] with z h3 h4
    exact (v972529.w683317 o.tov426013.tow623878.tov285448 h h' h3 h4).1))

theorem v481252 (o : w240972) (h : v436660 e c' q x) (hc : w660551 c) (m : x ∈ c.source) : v436660 e c (fun z => q ((c' ∘ c.symm) z)) x := by
  refine ⟨hc, m, (c.eventually_nhds _ m).2 ?_⟩
  filter_upwards [ev h, c.open_source.mem_nhds m] with z a b
  have t : (c' ∘ c.symm) (c z) = c' z := congrArg c' (c.left_inv b)
  refine ⟨AnalyticAt.comp_of_eq (val a).1.1 (w464246 o hc h.1 b a.2.1) t, ?_⟩
  rw [t, c.left_inv b]
  exact ⟨(val a).1.2, (val a).2⟩

theorem v224196 (o : w240972) (cl : w889430) (h : v436660 e c q x) (h' : v436660 e c' q' x) :
    ∃ s : E n → ℂ, AnalyticAt ℂ s (c x) ∧ ∀ᶠ z in 𝓝 (c x), s z ≠ 0 ∧ q' ((c' ∘ c.symm) z) = s z • q z :=
  have k := v481252 o h' h.1 h.2.1
  v343061 cl (val h).1.1 (val k).1.1 ((h.2.2.and k.2.2).mono fun _ a => ⟨a.1.2.1, a.2.2.1, a.1.2.2.trans a.2.2.2.symm⟩)
end w675311.w776185.w548382
