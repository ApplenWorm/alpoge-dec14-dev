import Mathlib
import P.M16618
set_option autoImplicit false

namespace w230523
open Matrix Complex Filter Topology

private theorem w051315 {ι : Type} : w011396 (0 : ι → ℤ) = 0 := by
  funext i; simp [w011396]

private theorem w915804 {ι : Type} (a b : ι → ℤ) : w011396 (a + b) = w011396 a + w011396 b := by
  funext i; simp [w011396]

variable {ι : Type} [Fintype ι]

private theorem w455420 {g : ℝ → ℂ} (hg : Continuous g)
    (h : ∀ (n : ℕ) (j : ℤ), g ((j : ℝ) / 2 ^ n) = 0) (c : ℝ) : g c = 0 := by
  have ht : Tendsto (fun n : ℕ => ((⌊c * 2 ^ n⌋ : ℤ) : ℝ) / 2 ^ n) atTop (𝓝 c) := by
    have h0 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h0.const_sub c)
      tendsto_const_nhds (fun n => ?_) (fun n => ?_)
    · have hp : (0 : ℝ) < 2 ^ n := by positivity
      rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
      linarith [Int.sub_one_lt_floor (c * 2 ^ n)]
    · have hp : (0 : ℝ) < 2 ^ n := by positivity
      rw [div_le_iff₀ hp]
      exact Int.floor_le _
  exact tendsto_nhds_unique ((hg.tendsto c).comp ht)
    (tendsto_const_nhds.congr fun n => (h n _).symm)

private theorem w674766 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {f : (ι → ℝ) → ℂ}
    (hf : w750543 E J f) (q w : ι → ℝ) (h : ∀ t : ℝ, f (t • w + q) = 0) : f (J *ᵥ w + q) = 0 := by
  set g : ℂ → ℂ := fun t =>
    w062698 E q f (v015092 J t w) * exp ((Real.pi * ‖t‖ ^ 2 * w142498 E J w / 2 : ℝ) : ℂ) with hg
  have hd : Differentiable ℂ g := hf.w536605 q w
  have w688553 : ∀ t : ℝ, g t = 0 := by
    intro t
    simp [hg, w062698, v015092, h]
  have w450980 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall fun n => w688553 _)
  have hI : g I = 0 :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := g) (fun z _ => hd.analyticAt z)
      isPreconnected_univ (Set.mem_univ 0) w450980 (Set.mem_univ I)
  simpa [hg, w062698, v015092, w221971, Complex.exp_ne_zero] using hI

theorem w603605 : w029086 → w771673 := by
  intro w848249 ι _ _ E J f L N ω hN hL hf hz
  let P : Set (Submodule ℝ (ι → ℝ)) := {U | w011396 ω ∈ U ∧ ∀ u ∈ U, ∀ a ∈ L, f (u + w011396 a) = 0}
  have w706694 : Submodule.span ℝ {w011396 ω} ∈ P := by
    refine ⟨Submodule.mem_span_singleton_self _, fun u hu a ha => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact w455420 (g := fun c : ℝ => f (c • w011396 ω + w011396 a))
      (by have := hf.cont; fun_prop)
      (fun n j => hz n j a ha) c
  obtain ⟨U, w600352, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance P ⟨_, w706694⟩
  have w609506 : ∀ V ∈ P, U ≤ V → V ≤ U := fun V hV hUV => by
    by_contra hVU
    exact hmax V hV (lt_of_le_of_ne hUV fun e => hVU (e ▸ le_rfl))
  have w513829 : ∀ x ∈ U, J *ᵥ x ∈ U := by
    intro x hx
    let V := U ⊔ U.map (Matrix.mulVecLin J)
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left w600352.1, fun v w573381 a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 w573381
      obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.1 hy
      have := w674766 hf (u + w011396 a) u' fun t => by
        rw [← add_assoc]
        exact w600352.2 _ (U.add_mem (U.smul_mem t hu') hu) a ha
      rwa [Matrix.mulVecLin_apply, show u + J *ᵥ u' + w011396 a = J *ᵥ u' + (u + w011396 a) by abel]
    exact w609506 V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem (f := Matrix.mulVecLin J) hx))
  rcases w848249 ι U L N hN hL with w775088 | ⟨w, w616946, hw⟩
  · refine ⟨U, ⟨w775088, w513829, w600352.1⟩, fun x hx => ?_⟩
    simpa [w051315] using w600352.2 x hx 0 L.zero_mem
  · exfalso
    let S : Set (ι → ℝ) := {x | ∃ u ∈ U, ∃ a ∈ L, x = u + w011396 a}
    have hS : ∀ x ∈ closure S, f x = 0 := by
      have hsub : S ⊆ f ⁻¹' {0} := by
        rintro _ ⟨u, hu, a, ha, rfl⟩
        exact w600352.2 u hu a ha
      exact fun x hx => closure_minimal hsub (isClosed_singleton.preimage hf.cont) hx
    have w081924 : ∀ y ∈ S, ∀ x ∈ closure S, x + y ∈ closure S := by
      rintro _ ⟨u, hu, a, ha, rfl⟩ x hx
      refine map_mem_closure (f := fun x => x + (u + w011396 a)) (by fun_prop) hx ?_
      rintro _ ⟨u', hu', a', ha', rfl⟩
      refine ⟨u' + u, U.add_mem hu' hu, a' + a, L.add_mem ha' ha, ?_⟩
      simp only [w915804]
      abel
    let V := U ⊔ Submodule.span ℝ {w}
    have hV : V ∈ P := by
      refine ⟨Submodule.mem_sup_left w600352.1, fun v w573381 a ha => ?_⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 w573381
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have := hS _ (w081924 _ ⟨u, hu, a, ha, rfl⟩ _ (hw c))
      rwa [show c • w + (u + w011396 a) = u + c • w + w011396 a by abel] at this
    exact w616946 (w609506 V hV le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)))

end w230523
