import Mathlib
import P.M88794

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

theorem w127203 : w168754 := by
  intro g d e _ _ h S Γ hS g' X φ c hφ hinv hcov
  classical
  obtain ⟨w579066, hw0⟩ : ∃ w579066 : d → ℂ, MvPolynomial.eval w579066 h ≠ 0 := by
    by_contra w264725
    push Not at w264725
    exact hS.ne (MvPolynomial.funext fun x => by simp [w264725 x])
  obtain ⟨r, hr, 𝓑, hfin, w114966, hcover⟩ := hS.loc w579066 hw0
  have hopen : IsOpen {w : d → ℂ | MvPolynomial.eval w h ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
  obtain ⟨ε, hε, w374749⟩ := Metric.isOpen_iff.1 hopen w579066 hw0
  set B : Set (d → ℂ) := ball w579066 (min r ε)
  have w816854 : B ⊆ ball w579066 r := ball_subset_ball (min_le_left _ _)
  have w081617 : ∀ w ∈ B, MvPolynomial.eval w h ≠ 0 := fun w hw =>
    w374749 (ball_subset_ball (min_le_right _ _) hw)
  have w020163 : IsOpen B := isOpen_ball
  have w068587 : B.Nonempty := ⟨w579066, mem_ball_self (lt_min hr hε)⟩
  have hcont : ∀ σ ∈ 𝓑, ∀ w ∈ B, ContinuousAt (fun y => φ (X.pr (σ y).1)) w := by
    intro σ hσ w hw
    have hp : (w, σ w) ∈ S := (w114966 σ hσ).2 w (w816854 hw)
    obtain ⟨w422508, w378392⟩ := X.w464246 _ hp
    have w617200 : ContinuousAt σ w := ((w114966 σ hσ).1 w (w816854 hw)).continuousAt
    have h2 : ContinuousAt (fun y => (σ y).1) w := continuous_fst.continuousAt.comp w617200
    have h1 : ContinuousAt (fun y => X.pr (σ y).1) w :=
      ContinuousAt.comp (f := fun y => (σ y).1) w422508.continuousAt h2
    have hmaps : ∀ᶠ y in 𝓝 w, X.pr (σ y).1 ∈ w624951 g' := by
      filter_upwards [w020163.mem_nhds hw] with y hy
      exact (X.w464246 _ ((w114966 σ hσ).2 y (w816854 hy))).2
    exact (hφ _ w378392).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, hmaps⟩)
  let A : ((d → ℂ) → v996760 g e) → Set (d → ℂ) := fun σ => {w | w ∈ B ∧ φ (X.pr (σ w).1) = c}
  have w270031 : ∀ w ∈ B, ∃ σ ∈ 𝓑, w ∈ A σ := by
    intro w hw
    obtain ⟨q, hq, hqc⟩ := hcov w (w081617 w hw)
    obtain ⟨γ, hγ, σ, hσ, w521305⟩ := hcover (w, q) hq (w816854 hw)
    refine ⟨σ, hσ, hw, ?_⟩
    have hp : (w, σ w) ∈ S := (w114966 σ hσ).2 w (w816854 hw)
    have w646628 : X.pr (w177209 γ (σ w).1) = w177209 (X.π ⟨γ, hγ⟩) (X.pr (σ w).1) :=
      X.w163620 ⟨γ, hγ⟩ (w, σ w) hp
    have w094685 : q.1 = w177209 γ (σ w).1 := by
      change q = w468274 γ (σ w) at w521305
      rw [w521305]
      rfl
    rw [w094685, w646628, hinv _ _ (X.w464246 _ hp).2] at hqc
    exact hqc
  have : Finite 𝓑 := hfin.to_subtype
  let F : Option 𝓑 → Set (d → ℂ) := fun o => o.elim Bᶜ fun σ => closure (A σ.1)
  have hFc : ∀ o, IsClosed (F o) := by
    rintro (_ | σ)
    · exact w020163.isClosed_compl
    · exact isClosed_closure
  have w963781 : ⋃ o, F o = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ B
    · obtain ⟨σ, hσ, w056385⟩ := w270031 w hw
      exact Set.mem_iUnion.2 ⟨some ⟨σ, hσ⟩, subset_closure w056385⟩
    · exact Set.mem_iUnion.2 ⟨none, hw⟩
  obtain ⟨x, hxB, hxI⟩ := (dense_iUnion_interior_of_closed hFc w963781).inter_open_nonempty B w020163 w068587
  obtain ⟨o, hxo⟩ := Set.mem_iUnion.1 hxI
  rcases o with _ | ⟨σ, hσ⟩
  · exact absurd hxB (interior_subset hxo)
  · refine ⟨x, σ, (w114966 σ hσ).1 x (w816854 hxB), ?_⟩
    have hV : interior (closure (A σ)) ∩ B ∈ 𝓝 x :=
      (isOpen_interior.inter w020163).mem_nhds ⟨hxo, hxB⟩
    filter_upwards [hV] with w hw
    refine ⟨(w114966 σ hσ).2 w (w816854 hw.2), ?_⟩
    have w005232 := mem_closure_image (hcont σ hσ w hw.2) (interior_subset hw.1)
    have w102701 : (fun y => φ (X.pr (σ y).1)) '' A σ ⊆ {c} := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2
    simpa [closure_singleton] using closure_mono w102701 w005232

end w810138.w468798
