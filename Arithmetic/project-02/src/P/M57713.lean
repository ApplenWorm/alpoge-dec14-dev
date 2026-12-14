import P.M41424
import P.M84789
import P.M90755
import P.M11756
import P.M20487

namespace w630365.w167906

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial w387988.w430892

open w730583 w630365.w827606 w827606 in
theorem w253972 : w730583 := by
  intro w331879 w290048 presentation w634787 w058790 w667729 finite α β h K _ G
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, hΛ, he, w469651⟩ := w667729 K G
  have w157548 : ∀ m : ℕ, m ≠ 0 → ∀ p : H.v294081 v864631, ∃ q, m • q = p := by
    intro m hm p
    obtain ⟨Q, hQ⟩ := w133838 w331879 w290048 presentation w634787 w058790 K G m hm (e.symm p).toMul
    exact ⟨e (.ofMul Q), by rw [← map_nsmul, ← ofMul_pow, hQ, ofMul_toMul, AddEquiv.apply_symm_apply]⟩
  obtain ⟨L, _, _, o, ζ, hgen⟩ := w115223 w058790 hρ H span closed w157548
  refine ⟨r + 1, c, fun X hX => ?_⟩
  obtain ⟨n', σ, w845741, hσ⟩ := w469651 X hX
  obtain ⟨g, θ, w270241, w947525, w619246⟩ := w630365.w809715.w426947 ω H σ
  have hfin := finite K r (Fin n) ρ ω H (α g) v864631
  refine ⟨g, (hfin.image (v576004 e)).toFinset, fun F _ w345919 P z hz hP => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion w345919).toRingHom.toAlgebra
  have : IsScalarTower K F v864631 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  obtain ⟨H', Q', F', hF', y, w837062, hQ', hPQ, hon, w795580, w774704⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω H span closed
    w270241 w947525 L o ζ hgen σ w845741 w619246 F v864631 z (e (.ofMul P)) ((he P _).2 hz) ((hσ P).1 hP)
  have hQe : e (.ofMul (e.symm Q').toMul) = Q' := by rw [ofMul_toMul, AddEquiv.apply_symm_apply]
  refine ⟨v576004 e H', (Set.Finite.mem_toFinset _).2 ⟨H', w837062, rfl⟩, (e.symm Q').toMul, F'.restrictScalars ℚ, hF',
    fun l => y l, fun x hx => F'.algebraMap_mem ⟨x, hx⟩, (he _ _).1 (by rw [hQe]; exact hQ'), ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [w901920, ofMul_mul, ofMul_inv, map_add, map_neg, hQe, neg_add_eq_sub]
    exact hPQ
  · rw [hσ, ofMul_mul, map_add, hQe]
    exact hon _ ((w901920 e H' b).1 hb)
  · calc finrank ℚ (F'.restrictScalars ℚ) = finrank ℚ F * finrank F F' := (finrank_mul_finrank ℚ F F').symm
      _ ≤ α g * finrank ℚ F := by rw [mul_comm]; exact Nat.mul_le_mul_right _ w795580
  · rw [← w012806 hΛ]
    exact w774704

end w630365.w167906
