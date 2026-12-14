import P.M20876

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w581521.v783488
open w810138.w468798 w228282.w468798

private lemma w189747 {d : Type} [IsEmpty d] {D : Set ℂ} (hD : IsPreconnected D)
    {ξ : ℂ → d → ℂ} {φ : ℂ → ℂ} (hφ : ContinuousOn φ D) (h : w073487 D ξ φ) {w w' : ℂ}
    (hw : w ∈ D) (hw' : w' ∈ D) : φ w = φ w' := by
  obtain ⟨P, hP, w000881⟩ := h
  let e : d → ℂ := isEmptyElim
  have hξ : ∀ v, ξ v = e := fun v => Subsingleton.elim _ _
  have hinj : Function.Injective (MvPolynomial.eval e : MvPolynomial d ℂ →+* ℂ) := by
    intro x y hxy
    rw [MvPolynomial.eq_C_of_isEmpty x, MvPolynomial.eq_C_of_isEmpty y] at hxy ⊢
    simpa using hxy
  have hq : P.map (MvPolynomial.eval e) ≠ 0 := by
    intro hq
    apply hP
    apply Polynomial.map_injective _ hinj
    simpa using hq
  have hmaps : Set.MapsTo φ D ((P.map (MvPolynomial.eval e)).roots.toFinset : Set ℂ) := by
    intro v w573381
    have := w000881 v w573381
    rw [w634623, hξ v] at this
    simpa [Polynomial.mem_roots hq] using this
  exact hD.constant_of_mapsTo (Set.Finite.isDiscrete (Finset.finite_toSet _)) hφ hmaps hw hw'

theorem w369597 : w868029 := by
  intro n1 w261273 w200324 w711191 g m _ U α C hα hnc
  classical
  obtain ⟨r, hr, w999269⟩ := hα.exists_ball_analyticOnNhd
  obtain ⟨ε, hε, w444073⟩ := Metric.mem_nhds_iff.1
    (hα.continuousAt.preimage_mem_nhds (C.isOpen.mem_nhds C.mem))
  set ρ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  set D : Set ℂ := ball 0 ρ
  have w533637 : AnalyticOnNhd ℂ α D := w999269.mono (ball_subset_ball (min_le_left _ _))
  have w285079 : Set.MapsTo α D C.W := fun u hu => w444073 (ball_subset_ball (min_le_right _ _) hu)
  have w767005 : IsOpen D := isOpen_ball
  have w585663 : IsPreconnected D := (convex_ball 0 ρ).isPreconnected
  have w997120 : (0 : ℂ) ∈ D := mem_ball_self hρ
  have w564942 : D.Nonempty := ⟨0, w997120⟩
  have hxW : ∀ j, AnalyticOnNhd ℂ (fun v => U.x v j) C.W := fun j =>
    (analyticOnNhd_pi_iff.1 (U.w464246.mono C.sub)) j
  have w070626 : ∀ p, AnalyticOnNhd ℂ (fun u => α u p) D := fun p => analyticOnNhd_pi_iff.1 w533637 p
  have w052096 : ∀ j, AnalyticOnNhd ℂ (fun u => U.x (α u) j) D := fun j => (hxW j).comp w533637 w285079
  let F : ℂ → w612121 g ⊕ w612121 g → ℂ := fun u => Sum.elim (α u) (fun p => U.x (α u) (C.f p))
  have hF : ∀ i, AnalyticOnNhd ℂ (fun u => F u i) D := by
    rintro (p | p)
    · exact w070626 p
    · exact w052096 (C.f p)
  let w639849 : ℂ → w768082 g × w768082 g → ℂ := fun u e => C.G (α u) e.1 e.2
  have hGf : ∀ e, AnalyticOnNhd ℂ (fun u => w639849 u e) D := by
    intro e u hu
    have hW := w285079 hu
    have hμ : AnalyticAt ℂ (fun u => (C.μ (α u))⁻¹) u :=
      ((C.w835628 _ hW).comp (w533637 u hu)).inv (C.ne _ hW).1
    have hG : AnalyticAt ℂ (fun u => C.w517287 (α u) e.1 e.2) u :=
      (C.w681595 e.1 e.2 _ (C.sub hW)).comp (w533637 u hu)
    have w990265 : (fun u => w639849 u e) = fun u => (C.μ (α u))⁻¹ * C.w517287 (α u) e.1 e.2 := by
      funext u
      simp [w639849, w591428.G]
    rw [w990265]
    exact hμ.mul hG
  obtain ⟨s, w546181, w405923⟩ := (w711191 ℂ (w612121 g ⊕ w612121 g) D F).1 w564942
  have hFs : AnalyticOnNhd ℂ (fun u (i : s) => F u i.1) D :=
    analyticOnNhd_pi_iff.2 fun i => hF i.1
  have w713276 : Nonempty s := by
    rcases s.eq_empty_or_nonempty with h | h
    · exfalso
      subst h
      apply hnc
      filter_upwards [w767005.mem_nhds w997120] with u hu
      funext p
      exact w189747 w585663 (w070626 p).continuousOn (w405923 (.inl p)) hu w997120
    · exact h.to_subtype
  obtain ⟨t, w932184, w981017⟩ := (w711191 ℂ (w768082 g × w768082 g) D w639849).2 s (fun u (i : s) => F u i.1) w546181
  refine ⟨s, t, ρ, fun u => Sum.elim (fun i : s => F u i.1) (fun i : t => w639849 u i.1),
    ⟨hρ, w533637, w285079, ?_, w932184, w713276, fun p => w405923 (.inl p), ?_, fun i j => w981017 (i, j)⟩,
    (n1 s).2 D _ w585663 hFs w546181 0 w997120⟩
  · refine analyticOnNhd_pi_iff.2 ?_
    rintro (i | i)
    · exact hF i.1
    · exact hGf i.1
  · intro j
    obtain ⟨R, ⟨v0, ⟨u0, hu0, rfl⟩, w221876⟩, hR⟩ :=
      w261273 (w612121 g) C.W (α '' D) (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen
        (analyticOnNhd_pi_iff.2 fun p => hxW (C.f p)) C.w667821 (hxW j).continuousOn (C.w846424 j)
        (Set.image_subset_iff.2 w285079) (w564942.image α)
    exact w200324 ℂ s (w612121 g) D (fun u (i : s) => F u i.1) (fun u p => U.x (α u) (C.f p))
      (fun u => U.x (α u) j) R w767005 w585663 (fun i => hF i.1)
      (fun k => ⟨hF (.inr k), w405923 (.inr k)⟩) ⟨u0, hu0, w221876⟩
      (fun u hu => hR (α u) ⟨u, hu, rfl⟩)

end w581521.v783488
