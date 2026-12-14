import P.M18323
import P.M67032

namespace w439130.w824234

open NumberField Module Height V.w052580

def w410638 {R : Type} [CommRing R] (θ : R) (N : ℕ) (G : List v107705) : Set (Fin N → R) :=
  {y | ∀ c ∈ G, c.val ((θ :: List.ofFn y).getD · 0) = 0}

def w846844 : Prop := ∃ f : (ℕ × v107705 × List v107705 × List v107705) × ℕ →. ℕ, Partrec f ∧
  ∀ (N : ℕ) (w : v107705) (G H : List v107705) (θ : ℂ), Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ)) →
    w.val (fun _ => θ) = 0 → (∀ c : ℂ, ∀ y ∈ w410638 θ N G, c • y ∈ w410638 θ N G) →
    (∀ c : ℂ, ∀ y ∈ w410638 θ N H, c • y ∈ w410638 θ N H) →
    w772194.w910908 (w410638 θ N G \ {0}) (w410638 θ N H) → ∀ d, ∃ C ∈ f ((N, w, G, H), d),
      ∀ (F : Type) [Field F] [NumberField F] (t : F), finrank ℚ F = d → w.val (fun _ => t) = 0 →
        ∀ y ∈ w410638 t N G \ w410638 t N H, logHeight y ≤ C * (1 + Real.log |(discr F : ℝ)|)

end w439130.w824234
