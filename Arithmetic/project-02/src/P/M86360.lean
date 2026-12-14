import P.M12990

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

def w357069 (r : ℝ) : Subalgebra ℂ (ball (0 : ℂ) r → ℂ) where
  carrier := {f | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 r) ∧ ∀ p, f p = F p}
  mul_mem' := by
    rintro _ _ ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨F * G, hF.mul hG, fun p => by simp [hf, hg]⟩
  add_mem' := by
    rintro _ _ ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨F + G, hF.add hG, fun p => by simp [hf, hg]⟩
  algebraMap_mem' c := ⟨fun _ => c, differentiableOn_const c, fun _ => rfl⟩

def w492717 {r : ℝ} (p : ball (0 : ℂ) r) : w357069 r →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp (w357069 r).val.toRingHom

theorem w376729 {r : ℝ} (Q : (w357069 r)[X]) : ∃ G : ℂ × ℂ → ℂ,
    (∀ z : ℂ × ℂ, z.1 ∈ ball (0 : ℂ) r → AnalyticAt ℂ G z) ∧
      ∀ (p : ball (0 : ℂ) r) (T : ℂ), G (p, T) = Q.eval₂ (w492717 p) T := by
  induction Q using Polynomial.induction_on' with
  | add Q Q' hQ hQ' =>
    obtain ⟨G, hG, e⟩ := hQ
    obtain ⟨G', hG', e'⟩ := hQ'
    exact ⟨G + G', fun z hz => (hG z hz).add (hG' z hz), fun p T => by rw [eval₂_add, Pi.add_apply, e, e']⟩
  | monomial n c =>
    obtain ⟨F, hF, hc⟩ := c.2
    refine ⟨fun z => F z.1 * z.2 ^ n, fun z hz => ?_, fun p T => ?_⟩
    · exact ((hF.analyticAt (isOpen_ball.mem_nhds hz)).comp analyticAt_fst).mul (analyticAt_snd.pow n)
    · rw [eval₂_monomial]
      exact congrArg (· * T ^ n) (hc p).symm

theorem w045599 {k : ℕ} {E : ℂ × ℂ → ℂ} {P : Fin k → Fin k → ℂ × ℂ → ℂ} {s T : ℂ} (Y : ℂ)
    (hE : AnalyticAt ℂ E (s, T)) (hP : ∀ a i, AnalyticAt ℂ (P a i) (s, T)) (h₀ : E (s, T) ≠ 0) :
    AnalyticAt ℂ (fun (z : ℂ × ℂ × ℂ) (a : Fin k) =>
      (∑ i, P a i (z.1, z.2.1) * z.2.2 ^ (i : ℕ)) / E (z.1, z.2.1)) (s, T, Y) := by
  have hπ : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => (z.1, z.2.1)) (s, T, Y) :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have hY : AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => z.2.2) (s, T, Y) := analyticAt_snd.comp analyticAt_snd
  refine analyticAt_pi_iff.2 fun a => AnalyticAt.div ?_ (hE.comp_of_eq hπ rfl) h₀
  exact Finset.analyticAt_fun_sum _ fun i _ => ((hP a i).comp_of_eq hπ rfl).mul (hY.pow _)

theorem w070559 {D : ℂ[X]} (hD : D ≠ 0) {c β : ℂ} (hc : c ≠ 0) {χ : ℂ → ℂ} (hχ : ContinuousAt χ β)
    (h : ∀ᶠ T in cofinite, D.eval T * χ T ^ 2 = c * D.eval T) : χ β ≠ 0 := by
  have h' : ∀ᶠ T in 𝓝[≠] β, χ T ^ 2 = c := by
    refine nhdsNE_le_cofinite β ?_
    filter_upwards [h, D.eventually_eval_ne_zero_cofinite hD] with T h₁ h₂
    exact mul_left_cancel₀ h₂ (h₁.trans (mul_comm _ _))
  have h₁ : Tendsto (fun T => χ T ^ 2) (𝓝[≠] β) (𝓝 (χ β ^ 2)) := (hχ.pow 2).continuousWithinAt
  have h₂ : χ β ^ 2 = c := tendsto_nhds_unique h₁ (tendsto_const_nhds.congr' (h'.mono fun _ e => e.symm))
  intro e
  exact hc (by rw [← h₂, e, zero_pow two_ne_zero])

end w439130.w705092.w742786
