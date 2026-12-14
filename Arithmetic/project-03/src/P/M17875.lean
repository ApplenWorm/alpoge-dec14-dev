module
public import P.M13684

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Polynomial

variable {g M : ℕ}

private lemma w228405 {R K : Type} [CommRing R] [Field K] (f : R →+* K)
    (O : ValuationSubring K) (hO : ∀ a, f a ∈ O) {x : K} (hx : f.IsIntegralElem x) : x ∈ O := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : R →+* O := f.codRestrict O.toSubring hO
  have hφ : (algebraMap O K).comp φ = f := by ext; rfl
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [eval₂_map, hφ, hpx]
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

private lemma w742636 {L F : Type} [Field L] [NumberField L] [Field F] [Algebra L F]
    (hM : 0 < M) (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (b : w935068 g M)
    (O : ValuationSubring (w508860 hM ρ))
    (hO : ∀ a : 𝓞 L, algebraMap L (w508860 hM ρ) a ∈ O)
    (hb : ∀ c, w944897 hM ρ c / w944897 hM ρ b ∈ O) :
    w353274 hM ρ b ≤ O.toSubring := by
  rw [w353274, Subring.closure_le]
  rintro x (hx | ⟨c, rfl⟩)
  · exact w228405 _ O hO hx
  · exact hb c

theorem w125313 : w885533 := by
  intro hcover w477261 g
  obtain ⟨M₀, w140021, h⟩ := w477261 g
  refine ⟨M₀, w140021, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨c, hc, hcs⟩ := h M hM hdvd τ hτ L i y hy F ρ hρ m hm
  let e := Fintype.equivFin (w935068 g M)
  refine ⟨c, Fintype.card (w935068 g M), fun k => w353274 hM ρ (e.symm k), hc,
    fun O hO => ?_, fun k => hcs _⟩
  obtain ⟨b, hb⟩ := hcover g M hM τ hτ L i F ρ hρ O
  refine ⟨e b, ?_⟩
  simpa only [Equiv.symm_apply_apply] using w742636 hM ρ b O hO hb

end w439130.w611278
