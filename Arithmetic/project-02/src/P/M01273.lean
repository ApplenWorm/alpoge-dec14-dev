import P.M50809

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w620169 (cl : w325526) (w785338 : w414254) (fa : v861911) {g k : ℕ} (d : ℕ) {C : ℂ → w569116 ℂ g} {r : ℝ}
    (hr : (0 : ℂ) ∈ ball 0 r) (hd : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (w573381 : ∀ s ∈ ball (0 : ℂ) r, (C s).w658876 = (C 0).w658876 ∧ (C s).v225906) (hk₀ : 0 < k) (hk : 2 * g ≤ k) (a : Fin k → ℂ)
    (h : Fin k → (C 0).ring) : ∃ (χ E : ℂ × ℂ → ℂ) (P : Fin k → Fin k → ℂ × ℂ → ℂ) (H : ℂ → Fin k → ℂ⸨X⸩),
      (∀ z : ℂ × ℂ, z.1 ∈ ball (0 : ℂ) r → AnalyticAt ℂ χ z ∧ AnalyticAt ℂ E z ∧ ∀ i j, AnalyticAt ℂ (P i j) z) ∧
      (∀ i, H 0 i = (h i).1) ∧ ∀ s ∈ ball (0 : ℂ) r, (∀ i, H s i ∈ (C s).ring) ∧
        ∀ (φ f : (C s).ring) (h' : Fin k → (C s).ring) (u : w209440 k d), φ.1 = shift (C s) k a →
          f.1 = (C s).f (k + 1) → (∀ i, (h' i).1 = H s i) → w486150 φ f u → ∀ T, (u.F T).Separable →
            v376252 φ h' T = (v730958 u.2).eval T * χ (s, T) ^ 2 ∧ E (s, T) ≠ 0 ∧
              ∀ x ∈ w715738 φ T, ∀ i, E (s, T) * x (h' i) = ∑ j, P i j (s, T) * x f ^ (j : ℕ) := by
  classical
  obtain ⟨C₀, φ₀, f₀, h₀, hC₀, hφ, hf, w099521, hmf, hh, w428092, w579418⟩ := v768555 cl fa hr hd w573381 hk a h
  obtain ⟨c, -, hc⟩ := w785338 g k d hk₀
  obtain ⟨I, E, P, hI⟩ := hc _ C₀ φ₀ f₀ h₀ hC₀ hφ hf w099521 hmf hh
  obtain ⟨w611110, w669937, w595810⟩ := w376729 I
  obtain ⟨w686077, hGE, w525418⟩ := w376729 E
  choose GP w282145 w383254 using fun i j => w376729 (P i j)
  refine ⟨fun z => c * w611110 z, w686077, GP,
    fun s i => if hs : s ∈ ball (0 : ℂ) r then (h₀ i).map (w492717 ⟨s, hs⟩) else 0,
    fun z hz => ⟨analyticAt_const.mul (w669937 z hz), hGE z hz, fun i j => w282145 i j z hz⟩,
    fun i => (dite_eq_left hr).trans (w579418 i), fun s hs => ?_⟩
  obtain ⟨hC, w398641, w596599⟩ := w428092 ⟨s, hs⟩
  have hIs := hI (w492717 ⟨s, hs⟩)
  have hmem := ((cl g _ C₀ hC₀).2.2.2.2 ℂ (w492717 ⟨s, hs⟩)).2
  rw [hC] at hIs hmem
  simp only [dite_eq_left hs]
  refine ⟨fun i => hmem _ (hh i), fun φ f h' u e₁ e₂ e₃ hu T hT => ?_⟩
  simp only [w595810 ⟨s, hs⟩, w525418 ⟨s, hs⟩, fun i j => w383254 i j ⟨s, hs⟩]
  exact hIs φ f h' u (e₁.trans w398641.symm) (e₂.trans w596599.symm) e₃ hu T hT

end w439130.w705092.w742786
