import P.M50522

noncomputable section
namespace w439130.w893729.w052580
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain w285463 IsLocalRing

def w905337 (P : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (_ : w285463 F)
    (C' : w285463 E) {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C'.X ⟶ 𝒳), Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : w285463 F)
    (C' : w285463 E) (p : C'.X ⟶ C.X) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
    v624124 p → P C C' f i

def w906366 : Prop := w905337 fun {_ E} _ _ _ _ _ C C' _ f i => w887255 C' f i → 2 ≤ C.w236986 →
  finrank (𝓞 E) (v019152 C' f i 1) = C.w236986 ∧ ∀ m ≥ 2, finrank (𝓞 E) (v019152 C' f i m) = (2 * m - 1) * (C.w236986 - 1)

def w207938 : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : w285463 E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), w887255 C f i ↔
    IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap A E))) ∧ IsProper f ∧ Flat f ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
        ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ v599059 (Limits.pullback.snd f o) y 0

def w117800 (g d : ℕ) (ε A : ℝ) : Prop := w905337 fun {F E} _ _ _ _ _ C C' _ f i => finrank ℚ F ≤ d → C.w236986 = g →
  v776336 C' f i → ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → v019152 C' f i 1) (ξ₂ : Fin n₂ → v019152 C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), w012146 C' f i 1 ξ₁ s₁ t₁ → w012146 C' f i 2 ξ₂ s₂ t₂ →
  κ = w885298 C' 2 ξ₂ s₂ t₂ / finrank F E - w885298 C' 2 ξ₁ s₁ t₁ / finrank F E → δ = w579827 f / finrank F E →
  Δ = Real.log |(discr F : ℝ)| → (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) → {l | v885041 C l ≠ 0}.Finite ∧
    κ ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * v885041 C l)).toNat * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : v885041 C l ≠ 0), N l) + A ∧
    κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : v885041 C l ≠ 0), (v918804 C l + ε) * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : v885041 C l ≠ 0), ((2 * g + 1) / (g - 1) * v918804 C l + ε) * N l + A

def v798222 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A, w117800 g d ε A

def w600715 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → w285463 F), ∀ C : w285463 F, C.w236986 = g → (∀ l, v885041 C l ≠ 0 → w848343 C l m) →
    ∃ j, C.v896800 (T j)

def w710469 : Prop := ∀ m : ℕ, ∃ (C : w285463 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.w236986 ∧ v885041 C l ≠ 0 ∧
  w848343 C l m

end w439130.w893729.w052580
