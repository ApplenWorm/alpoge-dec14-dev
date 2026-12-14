import Mathlib
import P.M21610
import P.M27385
import P.M34245
import P.M54198
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix

private lemma w302501 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) (x : E) (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma w582937 {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) :
    DifferentiableAt ℂ (fun w => (F w).det) x := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact (differentiableAt_const _).mul
    (w302501 _ (fun i w => F w (σ i) i) x fun i _ => hF _ _)

private lemma w504799 {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine w582937 (fun w => (F w).updateRow j (Pi.single i 1)) x fun a b => ?_
  by_cases h : a = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne h]
    exact hF a b

private lemma w308878 {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (w557112 : (F x).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((w582937 F x hF).inv w557112).mul (w504799 F x hF i j)

theorem w079355 : w800264 := by
  intro g 𝔩 τ₀ hN
  have h₀ : τ₀ ∈ w499241 g := hN.1
  obtain ⟨w734129, w036863, w448073, hconv, ⟨O, hO, hdisc⟩, w812574, -⟩ := w083142 g τ₀ h₀
  obtain ⟨-, -, -, h7⟩ := w070936 g τ₀ h₀
  obtain ⟨w721173, -, hrank, -⟩ := h7 𝔩 hN
  let b : Module.Basis (Fin (w457948 𝔩 τ₀)) ℂ (slice 𝔩 τ₀) := Module.finBasisOfFinrankEq ℂ _ hrank
  let E : (Fin (w457948 𝔩 τ₀) → ℂ) →ₗ[ℂ] w300491 g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let E' : (Fin (w457948 𝔩 τ₀) → ℂ) →L[ℂ] (Fin g → Fin g → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ E)
  have w745764 : ∀ w, E' w = E w := fun w => rfl
  have w558622 : ∀ w, E w ∈ slice 𝔩 τ₀ := fun w => (b.equivFun.symm w).2
  have w849332 : Function.Injective E := Subtype.val_injective.comp b.equivFun.symm.injective
  have w959949 : Continuous E := E'.continuous
  have w936296 : ∀ w, (E w).IsSymm := fun w => ((w721173 _).1 (w558622 w)).1
  have w426862 : ∀ w (i j : Fin g), DifferentiableAt ℂ (fun w => E w i j) w := fun w i j =>
    differentiableAt_pi.1 (differentiableAt_pi.1 E'.differentiableAt i) j
  have hD : E ⁻¹' w739387 τ₀ = E ⁻¹' O := by
    ext w
    simp [hdisc, w936296 w]
  have w767005 : IsOpen (E ⁻¹' w739387 τ₀) := hD ▸ w959949.isOpen_preimage _ hO
  have hD0 : (0 : Fin (w457948 𝔩 τ₀) → ℂ) ∈ E ⁻¹' w739387 τ₀ := by
    show E 0 ∈ w739387 τ₀
    rw [map_zero, ← w448073]
    exact (w734129 τ₀ h₀).1
  have hdiff : ∀ w ∈ E ⁻¹' w739387 τ₀,
      DifferentiableAt ℂ (fun w (i j : Fin g) => w840275 τ₀ (E w) i j) w := by
    intro w hw
    rw [differentiableAt_pi]
    intro i
    rw [differentiableAt_pi]
    intro j
    simp only [w840275, Matrix.add_apply]
    exact (differentiableAt_const _).add (w308878
      (fun w => (τ₀ - w199037 τ₀)⁻¹ + E w) w (fun a c => (differentiableAt_const _).add (w426862 w a c))
      (w036863 (E w) hw).2.2 i j)
  have w953043 : (τ₀ - w199037 τ₀).det ≠ 0 := by
    intro h
    have := (w036863 (E 0) hD0).2.2
    rw [map_zero, add_zero, Matrix.det_nonsing_inv, h, Ring.inverse_zero] at this
    exact this rfl
  refine ⟨E ⁻¹' w739387 τ₀, fun w => w840275 τ₀ (E w),
    ⟨w767005, hconv.linear_preimage (E.restrictScalars ℝ), hD0, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show w840275 τ₀ (E 0) = τ₀
    rw [map_zero, ← w448073]
    exact (w734129 τ₀ h₀).2
  · exact fun w hw => (hdiff w hw).differentiableWithinAt
  · ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hu := w036863 (E w) hw
      exact (w322059 g 𝔩 τ₀ hN _ hu.1).2 (by rw [hu.2.1]; exact w558622 w)
    · intro hτ
      have w925897 : τ ∈ w499241 g := hτ.1
      have w479874 := (w322059 g 𝔩 τ₀ hN τ w925897).1 hτ
      have hE : E (b.equivFun ⟨co τ₀ τ, w479874⟩) = co τ₀ τ := by simp [E]
      refine ⟨b.equivFun ⟨co τ₀ τ, w479874⟩, ?_, ?_⟩
      · show E _ ∈ w739387 τ₀
        rw [hE]
        exact (w734129 τ w925897).1
      · show w840275 τ₀ (E _) = τ
        rw [hE]
        exact (w734129 τ w925897).2
  · obtain ⟨F, hF⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 w849332)
    refine ⟨fun τ => F (co τ₀ τ), (LinearMap.continuous_of_finiteDimensional F).comp_continuousOn w812574,
      fun w hw => ?_⟩
    show F (co τ₀ (w840275 τ₀ (E w))) = w
    rw [(w036863 (E w) hw).2.1]
    exact LinearMap.congr_fun hF w
  · let ψ : (Fin g → Fin g → ℂ) → (Fin g → Fin g → ℂ) := fun X i j =>
      ((Matrix.of X - w199037 τ₀)⁻¹ - (τ₀ - w199037 τ₀)⁻¹) i j
    have w120671 : (fun (i j : Fin g) => w840275 τ₀ (E 0) i j) = τ₀ := by
      rw [map_zero, ← w448073, (w734129 τ₀ h₀).2]
    have w572745 : DifferentiableAt ℂ ψ (fun (i j : Fin g) => w840275 τ₀ (E 0) i j) := by
      rw [differentiableAt_pi]
      intro i
      rw [differentiableAt_pi]
      intro j
      simp only [ψ, Matrix.sub_apply]
      refine DifferentiableAt.sub ?_ (differentiableAt_const _)
      refine w308878 (fun X => Matrix.of X - w199037 τ₀) _ (fun a c => ?_) ?_ i j
      · simp only [Matrix.sub_apply, Matrix.of_apply]
        exact DifferentiableAt.sub (by fun_prop) (differentiableAt_const _)
      · rw [w120671]
        exact w953043
    have hcomp : ψ ∘ (fun w (i j : Fin g) => w840275 τ₀ (E w) i j) =ᶠ[nhds 0] E' := by
      filter_upwards [w767005.mem_nhds hD0] with w hw
      show (co τ₀ (w840275 τ₀ (E w)) : Fin g → Fin g → ℂ) = E w
      rw [(w036863 (E w) hw).2.1]
    have key : (fderiv ℂ ψ (fun (i j : Fin g) => w840275 τ₀ (E 0) i j)).comp
        (fderiv ℂ (fun w (i j : Fin g) => w840275 τ₀ (E w) i j) 0) = E' := by
      rw [← fderiv_comp 0 w572745 (hdiff 0 hD0), hcomp.fderiv_eq, E'.fderiv]
    intro v v' h
    have := congrArg (fderiv ℂ ψ (fun (i j : Fin g) => w840275 τ₀ (E 0) i j)) h
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, key] at this
    exact w849332 this

end w810138
