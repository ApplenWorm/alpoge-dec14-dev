import P.M64402
import P.M50149

namespace w439130.w611278.Dual

open w595962 Matrix

namespace w750708

variable {g : ℕ}

private def w980166 (g : ℕ) (q : Fin g ⊕ Fin g → ℚ) : w242173.K.V (Fin g) :=
  (fun i => (q (.inl i) : ℝ), fun i => (q (.inr i) : ℝ))

private theorem w872302 (τ : Matrix (Fin g) (Fin g) ℂ) : w443008 τ = w242173.K.w443008 τ ∘ w980166 g := by
  funext q
  have hc : ∀ v : Fin g → ℚ, (w242173.K.w040329 fun i => (v i : ℝ)) = fun i => (v i : ℂ) := fun v => by
    funext i
    simp [w242173.K.w040329]
  simp [Function.comp_def, w242173.K.w443008, w980166, hc, w443008, fromCols_mulVec]

private theorem w637826 : Function.Injective (w980166 g) := by
  intro q q' h
  funext j
  cases j with
  | inl i =>
    have e : ((q (.inl i) : ℚ) : ℝ) = q' (.inl i) := congrFun (congrArg Prod.fst h) i
    exact_mod_cast e
  | inr i =>
    have e : ((q (.inr i) : ℚ) : ℝ) = q' (.inr i) := congrFun (congrArg Prod.snd h) i
    exact_mod_cast e

private theorem w601719 : DenseRange (w980166 g) := by
  have e : w980166 g = Homeomorph.sumArrowHomeomorphProdArrow ∘ fun (q : Fin g ⊕ Fin g → ℚ) j => (q j : ℝ) := rfl
  rw [e]
  exact Homeomorph.sumArrowHomeomorphProdArrow.surjective.denseRange.comp
    (DenseRange.piMap fun _ => Rat.denseRange_cast) Homeomorph.sumArrowHomeomorphProdArrow.continuous

end w750708

open w750708 in
theorem w420848 : w918926 := by
  intro _ g M hM τ hE hτ
  have T := tor hM hE hτ
  have s : w242173.K.w421579 τ := hτ.1
  obtain ⟨P, hP⟩ := s.w867373
  have hper : w443008 τ = P ∘ w980166 g := by rw [w872302, ← hP]
  refine ⟨T.ne, fun z w => (T.inj z w).trans (w265595 _), fun σ z => ?_, ?_, ?_, fun c =>
    ⟨w093723 s c, w982218 g M τ hτ.1 c⟩⟩
  · have hcomp : (σ : ℂ →+* ℂ).comp (algebraMap w687479 ℂ) = algebraMap w687479 ℂ := RingHom.ext fun a => σ.commutes a
    obtain ⟨w, c, hc⟩ := T.v417229 (y := fun i => σ (w304546 M τ z i)) (fun h => T.ne z (funext fun i =>
      (map_eq_zero_iff σ σ.injective).1 (congrFun h i))) fun p d _ hp => by
        have e := MvPolynomial.eval₂_comp_left (σ : ℂ →+* ℂ) (algebraMap w687479 ℂ) (w304546 M τ z) p
        rw [hcomp, hp z, map_zero] at e
        exact e.symm
    exact ⟨w, c, hc⟩
  · rw [hper]
    exact P.surjective.denseRange.comp w601719 P.continuous
  · rw [hper]
    exact P.injective.comp w637826

end w439130.w611278.Dual
