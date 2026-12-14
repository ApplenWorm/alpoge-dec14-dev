module
public import P.M68954
public import P.M97108

@[expose] public section

noncomputable section
namespace w387988.w430892.w736963
open NumberField Height Module MvPolynomial w439130.V.w618655

namespace v352400

theorem w426117 {F E : Type} [Field F] [Field E] [Algebra F E] (F₁ : IntermediateField F E) {κ : Type}
    (t : κ → F₁) {w011638 : ℕ} (x : E) (R : Polynomial (MvPolynomial κ ℤ)) (hRb : w596923 w011638 R)
    (w937202 : ∃ k, aeval t (R.coeff k) ≠ 0) (w924505 : R.eval₂ (aeval fun q => (t q : E)).toRingHom x = 0) :
    ∃ p : Polynomial F₁, p ≠ 0 ∧ p.natDegree ≤ w011638 ∧ Polynomial.aeval x p = 0 := by
  obtain ⟨k, hk⟩ := w937202
  refine ⟨R.map (aeval t).toRingHom, fun h0 => hk ?_, Polynomial.natDegree_map_le.trans hRb.1, ?_⟩
  · have h := congrArg (fun p => Polynomial.coeff p k) h0
    simpa [Polynomial.coeff_map] using h
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F₁ E).comp (aeval (R := ℤ) t).toRingHom = (aeval fun q => (t q : E)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show algebraMap F₁ E (aeval t p) = aeval (fun q => (t q : E)) p
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e1]
    exact w924505

end v352400

theorem w530342 {G : ℕ → ℕ} (w051453 : w805659.w210951 G) {F E : Type} [Field F] [NumberField F] [Field E]
    [Algebra F E] (F₁ : IntermediateField F E) [NumberField F₁] {κ : Type} [Fintype κ] (t : κ → F₁) {r w011638 : ℕ}
    (e : Fin (r + 1) → E) (R : Fin (r + 1) → Polynomial (MvPolynomial κ ℤ)) (hRb : ∀ l, w596923 w011638 (R l))
    (w937202 : ∀ l, ∃ k, aeval t ((R l).coeff k) ≠ 0)
    (w924505 : ∀ l, (R l).eval₂ (aeval fun q => (t q : E)).toRingHom (e l) = 0) :
    ∃ (F' : IntermediateField F E) (_ : NumberField F') (y : Fin (r + 1) → F'), (∀ l, (y l : E) = e l) ∧
      finrank F F' ≤ finrank F F₁ * w011638 ^ (r + 1) ∧
      logHeight y ≤ finrank ℚ F' * ((r + 1) * (G w011638 * (1 + ∑ q, w351061.ht (t q)))) := by
  classical
  obtain ⟨F', hF', hle, hmem, w795580⟩ := w270468 F₁ e (fun _ => w011638) fun l =>
    v352400.w426117 F₁ t (e l) (R l) (hRb l) (w937202 l) (w924505 l)
  have := hF'
  let _ : Algebra F₁ F' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let y : Fin (r + 1) → F' := fun l => ⟨e l, hmem l⟩
  let w : κ → F' := fun q => algebraMap F₁ F' (t q)
  have hw : ∀ c : MvPolynomial κ ℤ, aeval w c = algebraMap F₁ F' (aeval t c) := fun c =>
    aeval_algebraMap_apply _ _ _
  have w774704 : ∀ l, w351061.ht (y l) ≤ G w011638 * (1 + ∑ q, w351061.ht (t q)) := by
    intro l
    have h := w051453 w011638 F' κ w (y l) (R l) (hRb l) ?_ ?_
    · simpa only [w, w842550.w428660] using h
    · obtain ⟨k, hk⟩ := w937202 l
      exact ⟨k, by rw [hw]; exact (map_ne_zero _).2 hk⟩
    · apply (algebraMap F' E).injective
      rw [Polynomial.hom_eval₂, map_zero]
      have e1 : (algebraMap F' E).comp (aeval (R := ℤ) w).toRingHom = (aeval fun q => (t q : E)).toRingHom := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' E (aeval w p) = aeval (fun q => (t q : E)) p
        rw [← aeval_algebraMap_apply]
        rfl
      rw [e1]
      exact w924505 l
  refine ⟨F', hF', y, fun l => rfl, ?_, ?_⟩
  · simpa [Finset.prod_const] using w795580
  · calc logHeight y ≤ finrank ℚ F' * ∑ l, w351061.ht (y l) := w842550.w896710 y
      _ ≤ finrank ℚ F' * ((r + 1) * (G w011638 * (1 + ∑ q, w351061.ht (t q)))) := by
        gcongr
        calc ∑ l, w351061.ht (y l) ≤ ∑ _l : Fin (r + 1), (G w011638 * (1 + ∑ q, w351061.ht (t q)) : ℝ) :=
              Finset.sum_le_sum fun l _ => w774704 l
          _ = _ := by simp

end w387988.w430892.w736963
