import P.M93984
import P.M42168

set_option autoImplicit false
open MvPolynomial w341306

namespace w675311.B
open w407725

theorem w768576 : w639336 → w728145 := by
  intro o k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω w925231 _ ga N d N' d' q e' q' l S G x x₂ G' P P₂ z _ pa _
  have _ : CharZero k := (algebraMap k ℂ).charZero
  have kill : ∀ u c, D (.inr u) (algebraMap E L c) = 0 := fun u c => by
    rw [((o.w643805 k L).2.2 E).2 p τ δ w925231.basis w925231.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((ga.dual (.inr u) (.inl i)).trans (ite_eq_right Sum.inr_ne_inl))
  have w586492 : ∀ j, aeval z (G' j) = 0 := fun j => (pa.w630204.2 _ _ (pa.w002935.1 j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩
  have on : ∀ {A : Type} [CommRing A] (ψ : A →+* L) (F : Fin q' → v288669 N' A), (∀ j, eval₂ ψ z (F j) = 0) → ∀ f ∈ gen F, eval₂ ψ z f = 0 := fun ψ F h =>
    show gen F ≤ RingHom.ker (eval₂Hom ψ z) from Ideal.span_le.2 (Set.range_subset_iff.2 h)
  obtain ⟨β, hβ⟩ := pa.cover L (algebraMap E L) z ⟨pa.w630204.1, on _ G' w586492⟩
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 pa.w630204.1
  obtain ⟨h0, -, hω⟩ := pa.val β fun e => hβ (by rw [e, eval₂_zero])
  obtain ⟨T, w298886, hT⟩ := w940999 (E := E) (Sum.elim z (Sum.elim (fun c : (Fin r × Fin n) × Fin N' => D (.inr c.1) (z c.2)) fun c : Bool =>
    cond c (aeval z (P.h β))⁻¹ (z i₀ * ω)⁻¹))
  refine ⟨T, w298886, fun A _ _ _ G₁ P₁ _ _ w605006 _ _ _ w659517 w188036 _ φ => ?_⟩
  subst w659517 w188036
  obtain ⟨w, hw⟩ := hT A (A.val : A →+* E) Subtype.val_injective (fun c h => ⟨⟨c, w605006 h⟩, rfl⟩) ℂ (φ : A →+* ℂ)
  simp only [w689945.w910061, w689945.v749107, w910061, aeval_def, eval₂_map] at w586492 h0 hω hw
  have z0 := on _ G₁ w586492
  have w500368 : ∀ u c, D (.inr u) (((algebraMap E L).comp (A.val : A →+* E)) c) = 0 := fun u c => kill u _
  obtain ⟨x', w', h⟩ := w407725.pass P₁ β _ _ (gen G₁) _ w hw i₀ z0 (fun u f q => (v113546 _ (D (.inr u)) (w500368 u) z f).symm.trans (by rw [z0 f q, map_zero]))
    (mul_inv_cancel₀ h0) ((congrArg (z i₀ * · * (z i₀ * ω)⁻¹) ((w923952 P₁ β _ (fun u => D (.inr u)) w500368 z).trans hω)).trans
      (mul_inv_cancel₀ (mul_ne_zero hi ga.ne)))
  exact ⟨x', β, w', h⟩

end w675311.B
