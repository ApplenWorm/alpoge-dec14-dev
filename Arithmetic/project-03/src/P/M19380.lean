module
public import P.M36938

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w331952
open MvPolynomial w439130.V.w618655 NumberField Height Module

def w124369 : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι κ : Type) [Fintype ι] [Fintype κ]
  (s m : ℕ) (ζ : K) (x : ι → K) (R : κ → MvPolynomial (Option ι) ℤ), 0 < m → ζ ^ m = 1 →
  (∀ q, v992012 s (R q) ∧ (R q).IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) 3) →
  logHeight (fun q => aeval (fun o : Option ι => o.elim ζ x) (R q)) ≤ 3 * logHeight x + s * finrank ℚ K

def w628571 : Prop := ∀ (g M s : ℕ) (R : w935068 g M → w246527 g M →
    w246527 g M → w935068 g M → MvPolynomial (Option (w935068 g M)) ℤ),
  w631448 s R → ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ E₀ : Fin g → w246527 g M,
  w652013 M τ (Subtype.val ∘ E₀) ≠ 0 → ∀ (a : w935068 g M) (κ μ : ℂ)
  (B : Matrix (Fin g) (Fin g) ℂ), κ * w667951 M τ a ≠ 0 → B.IsSymm →
  (∀ e e', ∑ c, aeval (fun o : Option (w935068 g M) => o.elim (w794249 M) fun b =>
      κ * w667951 M τ b) (R a e e' c) *
    (μ * (κ * w667951 M τ c) + ∑ j, ∑ k, B j k * w970752 {j, k} M τ 0 c) = 0) → B = 0

end w439130.w611278.w960669.w331952
