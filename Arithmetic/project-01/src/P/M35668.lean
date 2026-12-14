import P.M97090
import P.M13495

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.w749787
open MvPolynomial IntermediateField w970999
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {O V : ValuationSubring Ω} {E : IntermediateField k Ω} {m : ℕ}

theorem w214906 {O' : ValuationSubring Ω} {E' : IntermediateField k Ω} (hle : E ≤ E') (hO : Over k O)
    (G : Finset (MvPolynomial ι Ω)) (hG : w142557 G ⊆ E) {x : ι → Ω} (h0 : ∀ g ∈ G, eval x g = 0)
    (hd : w230632 G {P | w201609 P E ∧ eval x P = 0})
    (hc : ∀ a ∈ Algebra.adjoin k (w142557 G), a ∈ O ∧ a ∈ O' ∧ (O.valuation a < 1 ↔ O'.valuation a < 1))
    {h : MvPolynomial ι k} (H : w925012 E' O' x m h) : w925012 E O x m h := by
  obtain ⟨V, ⟨h1, h2, w, h3⟩, h4⟩ := H
  have hR : ∀ r ∈ Algebra.adjoin k (w142557 G), r ∈ E' := fun r hr => hle ((Algebra.adjoin_le hG : _ ≤ E.toSubalgebra) hr)
  refine w543345 hO x w h fun j Q P a1 a2 a3 w560602 w531508 => ?_
  let A : Subring Ω := E.toSubring ⊓ O.toSubring
  let c : k →+* A := (algebraMap k Ω).codRestrict A fun a => ⟨E.algebraMap_mem a, hO a⟩
  have hA : w201609 (MvPolynomial.map (algebraMap k Ω) h ^ j * bind₁ (fun i => MvPolynomial.map (algebraMap k Ω) (w i)) Q - P)
      A := fun α => by
    obtain ⟨Q, rfl⟩ := w364122 A.subtype Q fun α => ⟨⟨_, a1 α, a2 α⟩, rfl⟩
    have e : ∀ T : MvPolynomial ι k, MvPolynomial.map (algebraMap k Ω) T =
      MvPolynomial.map A.subtype (MvPolynomial.map c T) := fun T => (MvPolynomial.map_map c A.subtype T).symm
    simp only [e]
    rw [← map_bind₁, ← map_pow, ← map_mul, coeff_sub, coeff_map]
    exact sub_mem (Subtype.property _) ⟨a3 α, (O.valuation_le_one_iff _).1 (w560602 α).le⟩
  obtain ⟨a, w747348, w583709⟩ := hd A (fun r hr => ⟨hG hr, (hc r (Algebra.subset_adjoin hr)).1⟩) _ ⟨fun α => (hA α).1, by
    rw [map_sub, map_mul, map_pow, w011741, ← w531508, sub_eq_zero, ← funext fun a => w011741 x (w a)]
    exact congrArg _ (eval₂Hom_bind₁ _ _ _ _)⟩ hA
  exact w524325 G (fun r hr => hle (hG hr)) (fun r hr => ⟨(hc r hr).1, (h1 r (hR r hr)).2 (hc r hr).2.1,
    (hc r hr).2.2.trans (v120212 h1 (hR r hr)).symm⟩) h2 h0 h3 h4 j Q P a a2 w560602 (fun g α => (w747348 g α).2) w583709

end
end w955610.w749787
