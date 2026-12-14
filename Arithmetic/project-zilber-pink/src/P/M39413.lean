import P.M48563
import P.M01579
import P.M92900

set_option autoImplicit false
noncomputable section
namespace w299695.C
open w810138 w810138.w468798 w810138.v028199 w810138.v028199.w123946 Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem w308778 {N J : Type} {φ : N → w541248 g → ℂ} {cf : J → w202744 g → w541248 g → ℂ} {Q : (w202744 g → ℂ) → w300491 g → Prop}
    (hQ : ∀ d z, (∀ n, φ n z = 0) ∧ (∀ l, ∑ a, d a * cf l a z = 0) → Q d (sym z)) {v : w202744 g → ℤ} {p : w541248 g}
    (hp : w624951 g ∈ 𝓝 p) (h : w141995 φ cf (fun a => v a) p) : v930162 Q v (sym p) := by
  obtain ⟨d, ζ, h1, h2, h3, h4, h5, w911673, h7⟩ := h
  choose H w152520 hH using h7
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h2.eventually_analyticAt.and
    (h1.eventually_analyticAt.and (w911673.and ((eventually_all.2 fun e => eventually_all.2 fun e' => hH e e').and
      (h2.continuousAt.eventually_mem (h3.symm ▸ hp))))))
  have hm : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) r := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr ht
  have hl : ∀ t : ℂ, DifferentiableAt ℂ (fun t : ℂ => (r : ℂ) * t) t := fun t => by fun_prop
  refine ⟨fun t => sym (ζ (r * t)), fun t => d (r * t), fun a b t ht => ?_, fun e t ht => ?_,
    by simp [h3], by simp [h4], ?_, fun e e' => ⟨H e e', w152520 e e', fun t ht =>
      (hb _ (hm t ht)).2.2.2.1 e e'⟩, fun t ht => ⟨(hb _ (hm t ht)).2.2.2.2.1, (hb _ (hm t ht)).2.2.2.2.2,
      hQ _ _ (hb _ (hm t ht)).2.2.1⟩⟩
  · exact ((w339855 (hb _ (hm t ht)).1 a b).differentiableAt.comp t (hl t)).differentiableWithinAt
  · exact ((analyticAt_pi_iff.1 (hb _ (hm t ht)).2.1 e).differentiableAt.comp t (hl t)).differentiableWithinAt
  · by_contra hcon
    apply h5
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    by_contra w713276
    refine hcon ⟨s / r, ?_, fun e => w713276 ?_⟩
    · rw [mem_ball_zero_iff] at hs ⊢
      rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
    · have := w401125 e
      rwa [mul_zero, h3, mul_div_cancel₀ _ hr0] at this

end w299695.C
