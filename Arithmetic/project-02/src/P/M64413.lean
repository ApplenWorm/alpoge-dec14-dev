import P.M03148

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {g k d : ℕ}

theorem w447945 (pf : w396321) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    {C : ℂ → w569116 ℂ g} {r : ℝ} (hr : 0 < r) (hc : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hC : ∀ s ∈ ball (0 : ℂ) r, (C s).w658876 = (C 0).w658876 ∧ (C s).v225906) (a : Fin k → ℂ) :
    ∃ u : ℂ → w209440 k d, AnalyticAt ℂ u 0 ∧ (∀ s ∈ ball (0 : ℂ) r, w867960 (C s) a 0 (u s)) ∧
      ∀ s₀ ∈ ball (0 : ℂ) r, (v730958 (u s₀).2).Separable → ∀ᶠ s in 𝓝[≠] (0 : ℂ), (v730958 (u s).2).Separable := by
  let S : Subalgebra ℂ (ℂ → ℂ) :=
    { carrier := {F | DifferentiableOn ℂ F (ball 0 r)}
      mul_mem' := fun h h' => DifferentiableOn.mul h h'
      add_mem' := fun h h' => DifferentiableOn.add h h'
      algebraMap_mem' := fun c => differentiableOn_const c }
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := pf.w086469 (O := ball (0 : ℂ) r) ⟨0, mem_ball_self hr⟩ S
    (fun F hF F' h => DifferentiableOn.congr hF fun s hs => (h hs).symm) (G := (C 0).w658876) (C := C)
    (a := fun _ => a) (a' := fun _ => 0) hk hg hd (fun s hs => (hC s hs).symm) hc
    (fun j => differentiableOn_const (a j)) fun _ => differentiableOn_const 0
  have han : ∀ F ∈ S, AnalyticOnNhd ℂ F (ball 0 r) := fun F hF => DifferentiableOn.analyticOnNhd hF isOpen_ball
  refine ⟨u, ?_, h₄, fun s₀ hs₀ hsep => ?_⟩
  · exact AnalyticAt.prod (f := fun s => (u s).1) (g := fun s => (u s).2)
      (analyticAt_pi_iff.2 fun i => han _ (h₁ i) 0 (mem_ball_self hr))
      (analyticAt_pi_iff.2 fun i => han _ (h₂ i) 0 (mem_ball_self hr))
  · by_contra hno
    have hfr : ∃ᶠ s in 𝓝[≠] (0 : ℂ), (v730958 (u s).2).discr = 0 :=
      (not_eventually.1 hno).mono fun s hs => by simpa [w699099] using hs
    exact (w699099 _).1 hsep ((han _ h₃).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 r).isPreconnected (mem_ball_self hr) hfr hs₀)

theorem w152339 (cl : w325526) (w733344 : w223670) (pf : w396321) (sp : w281528) (w144888 : w498032)
    (hg : 2 * g + 2 ≤ k) (hd : d + 1 = 2 * g + k) {C : ℂ → w569116 ℂ g} {r : ℝ} (hr : 0 < r)
    (hc : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hC : ∀ s ∈ ball (0 : ℂ) r, (C s).w658876 = (C 0).w658876 ∧ (C s).v225906) (hb : ¬ (C 0).w839332) {s₀ : ℂ}
    (hs₀ : s₀ ∈ ball (0 : ℂ) r) {α : Fin k → ℂ} {α' : Fin (k + 1) → ℂ} {v : w209440 k d} (w573381 : w867960 (C s₀) α α' v)
    (hsep : (v730958 v.2).Separable) : ∃ (a : Fin k → ℂ) (u : ℂ → w209440 k d), AnalyticAt ℂ u 0 ∧ ¬ w209440.w519440 u ∧
      (∀ s ∈ ball (0 : ℂ) r, w867960 (C s) a 0 (u s)) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), (v730958 (u s).2).Separable := by
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have h₀ := (hC 0 (mem_ball_self hr)).2
  obtain ⟨B, -, hB, -⟩ := (w733344.2 _ g (w733344.1 g _ h₀)).2.2.2
  obtain ⟨Q₂, hQ₂, hinj⟩ := sp g k (C 0) B h₀ hB hg
  obtain ⟨Q₁, hQ₁⟩ := w921915 cl pf (hC s₀ hs₀).2 hk hg' hd
  have w713276 : Q₁ ≠ 0 := by
    rintro rfl
    exact (hQ₁ α α' v w573381).1 hsep (map_zero _)
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a (Q₁ * Q₂) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero w713276 hQ₂ (MvPolynomial.funext fun a => by rw [h a, map_zero])
  rw [map_mul, mul_ne_zero_iff] at ha
  obtain ⟨u, hu, w618899, hs⟩ := w447945 pf hk hg' hd hr hc hC a
  refine ⟨a, u, hu, fun hcusp => hb ?_, w618899, hs s₀ hs₀ ((hQ₁ a 0 _ (w618899 s₀ hs₀)).2 ha.1)⟩
  refine w144888 g k d C a u B hk hg' hd ⟨r, hr, hc, fun s hs => ⟨(hC s hs).1, (hC s hs).2, fun φ f hφ hf => ?_⟩⟩ hB
    (fun φ hφ => hinj a φ ha.2 hφ) hcusp
  exact w618899 s hs φ f hφ (hf.trans (w535229 _ _).symm)

end w439130.w705092.w742786
