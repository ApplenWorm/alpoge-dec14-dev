import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w246902

theorem w432077 (hS : Scheme.w123865) (E K : Type) [Field E] [NumberField E] [Algebra E w687479]
    [Field K] [Algebra w687479 K] (C : w285463 E) (j : C.field →+* K) (hj : w502244 C j)
    (σ : w687479 →+* ℂ) :
    ∃ e : w285463.v106995 K σ ≃ w285463.v106995 C.field (σ.comp (algebraMap E w687479)),
      ∀ χ, (e χ).1 = χ.1.comp j := by
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra E K := ((algebraMap w687479 K).comp (algebraMap E w687479)).toAlgebra
  have _ : IsScalarTower E w687479 K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hj.1 a).symm
  have _ : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  have _ : Algebra.IsAlgebraic E w687479 := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  have w990265 : w285463.w199692 E C.field := (hS.w395860 E C).1
  obtain ⟨w489992, -, -⟩ := hS.w012388 E C.field w687479 K w990265 inferInstance hj.2
  have _ := w489992
  let _ : Algebra E ℂ := (σ.comp (algebraMap E w687479)).toAlgebra
  have back : ∀ ψ : w285463.v106995 C.field (σ.comp (algebraMap E w687479)),
      ∃ χ : K →+* ℂ, χ.comp (algebraMap w687479 K) = σ ∧ χ.comp j = ψ.1 := by
    intro ψ
    have hc : ∀ a : E, ψ.1 (algebraMap E C.field a) = algebraMap E ℂ a :=
      fun a => congrArg (fun g : E →+* ℂ => g a) ψ.2
    let f : C.field →ₐ[E] ℂ := { ψ.1 with commutes' := hc }
    let g : w687479 →ₐ[E] ℂ := { σ with commutes' := fun a => rfl }
    refine ⟨(Algebra.pushoutDesc K f g fun x y => mul_comm _ _).toRingHom, ?_, ?_⟩
    · ext a
      exact Algebra.pushoutDesc_right K f g (fun x y => mul_comm _ _) a
    · ext a
      exact Algebra.pushoutDesc_left K f g (fun x y => mul_comm _ _) a
  have inj : ∀ χ₁ χ₂ : K →+* ℂ, χ₁.comp (algebraMap w687479 K) = χ₂.comp (algebraMap w687479 K) →
      χ₁.comp j = χ₂.comp j → χ₁ = χ₂ := by
    intro χ₁ χ₂ h₁ h₂
    ext x
    have hx : x ∈ IntermediateField.adjoin w687479 (Set.range j) := by
      rw [hj.2]; exact IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact congrArg (fun g : C.field →+* ℂ => g y) h₂
    | algebraMap a => exact congrArg (fun g : w687479 →+* ℂ => g a) h₁
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  refine ⟨{ toFun := fun χ => ⟨χ.1.comp j, ?_⟩
            invFun := fun ψ => ⟨(back ψ).choose, (back ψ).choose_spec.1⟩
            left_inv := ?_
            right_inv := ?_ }, fun χ => rfl⟩
  · ext a
    change χ.1 (j (algebraMap E C.field a)) = σ (algebraMap E w687479 a)
    rw [hj.1 a]
    exact congrArg (fun g : w687479 →+* ℂ => g (algebraMap E w687479 a)) χ.2
  · intro χ
    apply Subtype.ext
    exact inj _ _ ((back _).choose_spec.1.trans χ.2.symm) (back _).choose_spec.2
  · intro ψ
    apply Subtype.ext
    exact (back ψ).choose_spec.2

end w246902

theorem w246902 : w300451 := by
  intro hS E K _ _ _ _ _ _ C j hj σ m φ t
  obtain ⟨e, he⟩ := w246902.w432077 hS E K C j hj σ
  have key : ∀ T : ℂ,
      (∑' χ : {χ : w285463.v106995 K σ // χ.1 (j t) = T}, ‖χ.1.1 (j φ)‖ₑ ^ (2 / m : ℝ)) =
        ∑' ψ : {ψ : w285463.v106995 C.field (σ.comp (algebraMap E w687479)) // ψ.1 t = T},
          ‖ψ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
    intro T
    rw [← (e.subtypeEquiv (p := fun χ => χ.1 (j t) = T) (q := fun ψ => ψ.1 t = T)
      fun χ => by rw [he, RingHom.comp_apply]).tsum_eq]
    refine tsum_congr fun χ => ?_
    rw [Equiv.subtypeEquiv_apply, he, RingHom.comp_apply]
  simp only [w285463.w588337]
  exact MeasureTheory.lintegral_congr fun T => key T

end w439130.w893729.w303889
