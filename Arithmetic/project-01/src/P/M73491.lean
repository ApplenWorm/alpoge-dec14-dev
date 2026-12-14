import P.M36082
import P.M04042
import P.M08061

noncomputable section

open Polynomial w439130.V

namespace w439130.w733592.w977071

def v576004 {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : v294081 K E) : v294081 F E where
  A := z.A.comap ι
  φ := z.φ.comp (ι.restrict (z.A.comap ι) z.A fun _ h => h)

theorem w393241 {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : v294081 K E) (x : F) :
    (v576004 ι z).val x = z.val (ι x) := by
  by_cases h : ι x ∈ z.A
  · rw [w557432 z h, w557432 (v576004 ι z) (show x ∈ z.A.comap ι from h)]
    rfl
  · have h' : x ∉ (v576004 ι z).A := h
    simp only [v294081.val, h, h', dite_false]

theorem w274540 {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : v294081 K E)
    (hz : w399005 z) : w399005 (v576004 ι z) := by
  intro a
  rcases hz (ι a) with h | ⟨h, h'⟩
  · exact Or.inl h
  · refine Or.inr ⟨show ι a⁻¹ ∈ z.A by rwa [map_inv₀], ?_⟩
    rw [w393241, map_inv₀, h']

end w439130.w733592.w977071

namespace w439130.w733592

theorem w811912 : w807599 := by
  intro F E _ _ _ _ r t θ P t₀ w930615 ht hgen hP hirr hθ w432456 w585416
  obtain ⟨K, _, _, z, ψ, hz, w366857, hψ, w952944⟩ := w977071.w719260 E r t₀
  obtain ⟨ρ, w574023, hρ, w079759⟩ := w952944 P w930615 hP w432456 w585416
  obtain ⟨ι, w875141, w062821⟩ := w977071.w138472 r t θ P ψ w366857 ρ ht hgen hP hirr hθ
    (by rwa [IsRoot, eval_map] at hρ)
  refine ⟨w977071.v576004 ι z, w977071.w274540 ι z hz,
    show ι θ ∈ z.A from w875141 ▸ w574023, ?_, fun i => ⟨show ι (t i) ∈ z.A from (w062821 i).symm ▸ (hψ _).1, ?_⟩⟩
  · rw [w977071.w393241, w875141, w079759]
  · rw [w977071.w393241, w062821, (hψ _).2, MvPolynomial.eval_X]

end w439130.w733592
