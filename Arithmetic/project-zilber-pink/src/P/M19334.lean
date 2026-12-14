import Mathlib
import P.M88753

set_option autoImplicit false

namespace w228282.K

open MeasureTheory Metric Set

theorem w669240 {e : ℕ} (P : MvPolynomial (Fin e) ℂ) {U : Set (Fin e → ℂ)} (hU : IsOpen U)
    (w713276 : U.Nonempty) (h : ∀ t ∈ U, MvPolynomial.eval t P = 0) : P = 0 := by
  classical
  obtain ⟨c, hc⟩ := w713276
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU c hc
  let S : Fin e → Finset ℂ := fun i =>
    (Finset.range (P.degreeOf i + 1)).image fun n : ℕ => c i + ((ε / (n + 2) : ℝ) : ℂ)
  have hinj : ∀ i, Function.Injective fun n : ℕ => c i + ((ε / (n + 2) : ℝ) : ℂ) := by
    intro i a b hab
    have h1 : ((ε / (a + 2) : ℝ) : ℂ) = ((ε / (b + 2) : ℝ) : ℂ) := add_left_cancel hab
    have h2 : ε / (a + 2) = ε / (b + 2) := by exact_mod_cast h1
    have h3 : ((a : ℝ) + 2) = (b + 2) := by
      field_simp at h2
      nlinarith [h2]
    exact_mod_cast (by linarith : (a : ℝ) = b)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P S (fun i => ?_) (fun x hx => h x (hball ?_))
  · rw [Finset.card_image_of_injective _ (hinj i), Finset.card_range]
    omega
  · rw [mem_ball, dist_pi_lt_iff hε]
    intro i
    have hxi := hx i
    obtain ⟨n, -, hn⟩ := Finset.mem_image.1 hxi
    rw [← hn, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hε (by positivity))]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith

theorem w605307 {e : ℕ} (i₀ : Fin e) : volume {w : Fin e → ℂ | w i₀ = 0} = 0 := by
  classical
  have : {w : Fin e → ℂ | w i₀ = 0} = Set.pi Set.univ (Function.update (fun _ => (Set.univ : Set ℂ)) i₀ {0}) := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i
      by_cases hi : i = i₀
      · subst hi; simp [h]
      · simp [Function.update_of_ne hi]
    · intro h
      simpa using h i₀
  rw [this, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)

theorem w921260 {e f' : ℕ} (hfe : f' < e) (B : Set (Fin f' → ℂ)) (φ : (Fin f' → ℂ) → Fin e → ℂ)
    (hφ : DifferentiableOn ℂ φ B) : volume (φ '' B) = 0 := by
  classical
  let L : (Fin e → ℂ) →L[ℝ] (Fin f' → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => ℂ) (Fin.castLE hfe.le i)
  let s : Set (Fin e → ℂ) := {w | L w ∈ B ∧ w ⟨f', hfe⟩ = 0}
  have hs : volume s = 0 := measure_mono_null (fun w hw => hw.2) (w605307 ⟨f', hfe⟩)
  have hψ : DifferentiableOn ℝ (φ ∘ L) s :=
    (hφ.restrictScalars ℝ).comp L.differentiableOn (fun w hw => hw.1)
  have h1 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hψ hs
  refine measure_mono_null ?_ h1
  rintro _ ⟨b, hb, rfl⟩
  let w : Fin e → ℂ := fun i => if h : i.val < f' then b ⟨i.val, h⟩ else 0
  have w635146 : L w = b := by
    funext i
    simp [L, w, Fin.castLE, i.2]
  refine ⟨w, ⟨by rw [w635146]; exact hb, by simp [w]⟩, ?_⟩
  simp [w635146]

theorem w490410 {e : ℕ} {s : Set (Fin e → ℂ)} (h : volume s = 0) : interior s = ∅ := by
  by_contra w713276
  have h1 := isOpen_interior.measure_pos (μ := volume) (Set.nonempty_iff_ne_empty.2 w713276)
  have h2 := measure_mono_null interior_subset h
  rw [h2] at h1
  exact lt_irrefl _ h1

theorem w738541 {e f' : ℕ} (hfe : f' < e) (D : Set (Fin f' → ℂ)) (φ : (Fin f' → ℂ) → Fin e → ℂ)
    (hφ : AnalyticOnNhd ℂ φ D) : ∃ 𝒮 : Set (Set (Fin e → ℂ)), 𝒮.Countable ∧
      (∀ s ∈ 𝒮, IsClosed s ∧ interior s = ∅) ∧ φ '' D ⊆ ⋃₀ 𝒮 := by
  classical
  have hr : ∀ p : D, ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ φ (ball (p : Fin f' → ℂ) r) :=
    fun p => (hφ p p.2).exists_ball_analyticOnNhd
  choose r hr0 hra using hr
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun p : D => ball (p : Fin f' → ℂ) (r p / 2))
    (fun p => isOpen_ball)
  refine ⟨(fun p : D => φ '' closedBall (p : Fin f' → ℂ) (r p / 2)) '' T, hT.image _, ?_, ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    have hsub : closedBall (p : Fin f' → ℂ) (r p / 2) ⊆ ball (p : Fin f' → ℂ) (r p) :=
      closedBall_subset_ball (by linarith [hr0 p])
    have hd : DifferentiableOn ℂ φ (closedBall (p : Fin f' → ℂ) (r p / 2)) :=
      fun x hx => ((hra p x (hsub hx)).differentiableAt).differentiableWithinAt
    refine ⟨((isCompact_closedBall _ _).image_of_continuousOn hd.continuousOn).isClosed, ?_⟩
    exact w490410 (w921260 hfe _ φ hd)
  · rintro _ ⟨x, hx, rfl⟩
    have hxU : x ∈ ⋃ p : D, ball (p : Fin f' → ℂ) (r p / 2) :=
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (by linarith [hr0 ⟨x, hx⟩])⟩
    rw [← hTU] at hxU
    obtain ⟨p, hpT, hxp⟩ := mem_iUnion₂.1 hxU
    exact ⟨_, ⟨p, hpT, rfl⟩, x, ball_subset_closedBall hxp, rfl⟩

theorem w973555 : w228282.w446063 := by
  intro K e f 𝒴 hK w124265 w102701 hcov
  classical
  by_contra hlt
  push Not at hlt
  have hY : ∀ Y ∈ 𝒴, ∃ 𝒮 : Set (Set (Fin e → ℂ)), 𝒮.Countable ∧ (∀ s ∈ 𝒮, IsClosed s ∧ interior s = ∅) ∧ Y ⊆ ⋃₀ 𝒮 := by
    intro Y hY
    obtain ⟨f', hf', D, φ, hφ, rfl⟩ := w102701 Y hY
    exact w738541 (by omega) D φ hφ
  choose! 𝒮 w008495 w042600 w222401 using hY
  let Z : MvPolynomial (Fin e) K → Set (Fin e → ℂ) := fun P => {t | MvPolynomial.aeval t P = 0}
  let 𝒵 : Set (Set (Fin e → ℂ)) := Z '' {P | P ≠ 0}
  have w174633 : 𝒵.Countable := (Set.countable_univ.mono (Set.subset_univ _)).image _
  have w479524 : ∀ s ∈ 𝒵, IsClosed s ∧ interior s = ∅ := by
    rintro _ ⟨P, hP, rfl⟩
    refine ⟨isClosed_eq ((MvPolynomial.continuous_eval (MvPolynomial.map (algebraMap K ℂ) P)).congr fun t => by
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]) continuous_const, ?_⟩
    by_contra w713276
    apply hP
    have h1 := w669240 (MvPolynomial.map (algebraMap K ℂ) P) isOpen_interior
      (Set.nonempty_iff_ne_empty.2 w713276) (fun t ht => by
        rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
        have w082701 : t ∈ Z P := interior_subset (s := Z P) ht
        exact w082701)
    exact (MvPolynomial.map_injective _ (algebraMap K ℂ).injective) (by rw [h1, map_zero])
  let 𝒜 : Set (Set (Fin e → ℂ)) := (⋃ Y ∈ 𝒴, 𝒮 Y) ∪ 𝒵
  have w248680 : 𝒜.Countable := (w124265.biUnion fun Y hY => w008495 Y hY).union w174633
  have h𝒜 : ∀ s ∈ 𝒜, IsClosed s ∧ interior s = ∅ := by
    rintro s (hs | hs)
    · obtain ⟨Y, hY, hsY⟩ := mem_iUnion₂.1 hs
      exact w042600 Y hY s hsY
    · exact w479524 s hs
  have hcov' : ∀ t : Fin e → ℂ, ∃ s ∈ 𝒜, t ∈ s := by
    intro t
    by_cases ht : AlgebraicIndependent K t
    · obtain ⟨Y, hY, htY⟩ := hcov t ht
      obtain ⟨s, hs, w082701⟩ := w222401 Y hY htY
      exact ⟨s, Or.inl (mem_iUnion₂.2 ⟨Y, hY, hs⟩), w082701⟩
    · rw [algebraicIndependent_iff] at ht
      push Not at ht
      obtain ⟨P, hPz, hP0⟩ := ht
      exact ⟨Z P, Or.inr ⟨P, hP0, rfl⟩, hPz⟩
  have hden := dense_sInter_of_isOpen (S := compl '' 𝒜) (by rintro _ ⟨s, hs, rfl⟩; exact (h𝒜 s hs).1.isOpen_compl)
    (w248680.image _) (by rintro _ ⟨s, hs, rfl⟩; exact interior_eq_empty_iff_dense_compl.1 (h𝒜 s hs).2)
  obtain ⟨t, ht⟩ := hden.nonempty
  obtain ⟨s, hs, w082701⟩ := hcov' t
  exact (Set.mem_sInter.1 ht _ ⟨s, hs, rfl⟩) w082701

end w228282.K
