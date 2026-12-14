import P.M89192
import P.M54452
import P.M41699

noncomputable section

open Set

namespace w439130.w705092.w303889
open w772194 (v506607)

open w027204 in
theorem w433807 : w551783 := by
  intro l k d m B _ U u E hk hU hu hE h
  obtain ⟨Q, hQ⟩ := w777856 l hU hE
  have hΔ : ∀ ξ : v506607 2, MvPolynomial.eval ξ (MvPolynomial.rename (fun _ => 0) U.Δ * Q) ≠ 0 ↔
      MvPolynomial.eval (v929462 ξ) U.Δ ≠ 0 ∧ ∀ x ∈ U.v288850 (v929462 ξ), ∑ i, E i x * ξ 1 ^ (i : ℕ) ≠ 0 := fun ξ => by
    rw [map_mul, w785667, mul_ne_zero_iff]
    exact and_congr_right (hQ ξ)
  have hs : w337320 U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q) := fun ξ hξ =>
    ⟨((hΔ ξ).1 hξ).1, fun x hx => (h x hx.1).2 _ (((hΔ ξ).1 hξ).2 x hx)⟩
  have ht : ∀ v : v506607 1, MvPolynomial.eval v U.Δ ≠ 0 →
      ∃ t, MvPolynomial.eval ![v 0, t] (MvPolynomial.rename (fun _ => 0) U.Δ * Q) ≠ 0 := fun v w573381 =>
    (w031747 hU (fun x hx => (h x hx).1) v).imp fun t ht => (hΔ _).2 (by rw [w055272]; exact ⟨w573381, ht⟩)
  have h₀ : MvPolynomial.rename (fun _ => 0) U.Δ * Q ≠ 0 := fun e => by
    obtain ⟨v, w573381⟩ := v776857.w060488 hU.1
    obtain ⟨t, ht⟩ := ht v w573381
    exact ht (by rw [e, map_zero])
  have hu' := fun p => (hu p).1
  refine ⟨w323645 U u _, ⟨hU, w216538 l hk hU hu' hs h₀, continuous_fst.continuousOn,
    fun z hz => ⟨hz.1, rfl⟩, fun x hx => ?_⟩, fun _ => rfl, w541663 hk (w623702 l hk hU hu' hs h₀) fun p =>
      w206355 (hu p) (w534324 l hk hU hu' hs h₀ (hu' p)), fun f hf => w534324 l hk hU hu' hs h₀ hf,
    fun z hz => ((hΔ _).1 hz.2.1).2 z.1 ⟨hz.1, (w055272 _ _).symm⟩, rfl⟩
  obtain ⟨t, ht⟩ := ht _ (hU.2.1 x hx)
  exact w765690 ht

end w439130.w705092.w303889
