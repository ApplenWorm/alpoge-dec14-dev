import P.M96740

open Set

namespace w439130.w705092.w823593

variable {B : Type} [TopologicalSpace B] (A : v298554 B)

private theorem w202713 : IsCoveringMap A.π :=
  isCoveringMap_iff_isCoveringMapOn_univ.mpr A.principal.covering

private theorem w491585 {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] {f : Y → B} (hf : Continuous f) (y₀ : Y) (z₀ : A.Z)
    (h : A.π z₀ = f y₀) : ∃ F : Y → A.Z, Continuous F ∧ (∀ y, A.π (F y) = f y) ∧ F y₀ = z₀ := by
  obtain ⟨F, ⟨h0, hF⟩, -⟩ :=
    (w202713 A).existsUnique_continuousMap_lifts ⟨f, hf⟩ y₀ z₀ h
  exact ⟨F, F.continuous, fun y => congrFun hF y, h0⟩

private theorem w959797 {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    {F₁ F₂ : Y → A.Z} (h₁ : Continuous F₁) (h₂ : Continuous F₂) (h : ∀ y, A.π (F₁ y) = A.π (F₂ y))
    (y₀ : Y) (h₀ : F₁ y₀ = F₂ y₀) : F₁ = F₂ :=
  (w202713 A).eq_of_comp_eq h₁ h₂ (funext h) y₀ h₀

private theorem w327246 (g : A.G) {x : ℝ → B} (hx : Continuous x) {γ : ℝ → A.Z}
    (hγ : ContinuousOn γ (Icc 0 (2 * Real.pi))) (hπ : ∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = x θ)
    (hg : γ (2 * Real.pi) = g • γ 0) : v296056 A x g := by
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  have h2 : 2 * Real.pi ∈ Icc 0 (2 * Real.pi) := ⟨by positivity, le_rfl⟩
  obtain ⟨F, hF, w572051, hF0⟩ := w491585 A hx 0 (γ 0) (hπ 0 h0)
  have heq : EqOn F γ (Icc 0 (2 * Real.pi)) :=
    (w202713 A).eqOn_of_comp_eqOn isPreconnected_Icc hF.continuousOn hγ
      (fun θ hθ => by simp only [Function.comp_apply, w572051, hπ θ hθ]) h0 hF0
  exact ⟨F, hF, w572051, by rw [heq h2, hg, hF0]⟩

private theorem w068368 (g : A.G) {x : ℝ → B} (hper : Function.Periodic x (2 * Real.pi))
    (hl : v296056 A x g) (ω : ℝ) (n : ℕ) : v296056 A (fun θ => x (ω + n * θ)) (g ^ n) := by
  obtain ⟨γ, hγ, hπ, hg⟩ := hl
  have hshift : (fun θ => γ (θ + 2 * Real.pi)) = fun θ => g • γ θ := by
    refine w959797 A (hγ.comp (continuous_id.add continuous_const)) ((A.principal.cont g).comp hγ)
      (fun θ => ?_) 0 (by simpa using hg)
    simp only [A.principal.inv, hπ, hper θ]
  have w462571 : ∀ (m : ℕ) (θ : ℝ), γ (θ + m * (2 * Real.pi)) = g ^ m • γ θ := by
    intro m
    induction m with
    | zero => intro θ; simp
    | succ m ih =>
      intro θ
      have := congrFun hshift (θ + m * (2 * Real.pi))
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, this, ih, pow_succ', mul_smul]
  refine ⟨fun θ => γ (ω + n * θ), hγ.comp (continuous_const.add (continuous_const.mul continuous_id)),
    fun θ => hπ _, ?_⟩
  simp only [mul_zero, add_zero]
  rw [← w462571 n ω]

private theorem w701542 (g : A.G) {x : ℝ × ℝ → B} (hx : Continuous x)
    (w234761 : ∀ t, x (2 * Real.pi, t) = x (0, t)) (hl : v296056 A (fun θ => x (θ, 0)) g) :
    v296056 A (fun θ => x (θ, 1)) g := by
  obtain ⟨γ, hγ, hπ, hg⟩ := hl
  obtain ⟨F, hF, w572051, hF0⟩ := w491585 A hx (0, 0) (γ 0) (hπ 0)
  have w818774 : (fun θ => F (θ, 0)) = γ :=
    w959797 A (hF.comp (Continuous.prodMk_left 0)) hγ (fun θ => by rw [w572051, hπ]) 0 hF0
  have w910240 : (fun t => F (2 * Real.pi, t)) = fun t => g • F (0, t) := by
    refine w959797 A (hF.comp (Continuous.prodMk_right _))
      ((A.principal.cont g).comp (hF.comp (Continuous.prodMk_right _))) (fun t => ?_) 0 ?_
    · simp only [A.principal.inv, w572051, w234761]
    · rw [congrFun w818774 (2 * Real.pi), hg, hF0]
  exact ⟨fun θ => F (θ, 1), hF.comp (Continuous.prodMk_left 1), fun θ => w572051 _,
    congrFun w910240 1⟩

theorem w833435 : w684022 := by
  intro B _ A g
  refine ⟨fun x hx => ⟨fun γ hγ hπ hg => w327246 A g hx hγ hπ hg,
    fun hper hl ω n => w068368 A g hper hl ω n⟩,
    fun x hx w234761 hl => w701542 A g hx w234761 hl⟩

end w439130.w705092.w823593
