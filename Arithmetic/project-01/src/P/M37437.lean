module
public import P.M37356

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial NumberField Height Module

namespace Cone

variable (𝒞 : Cone)

def w071940 {L L' : Type} [Field L] [Field L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') :
    𝒞.θ ⊕ 𝒞.η → L' :=
  Sum.elim (fun a => algebraMap L L' (t a)) y

def w738372 (g e d : ℕ) (ε : ℝ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
    finrank ℚ L' ≤ d → ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'),
      (∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) → (∃ α, aeval (𝒞.w071940 t y) (𝒞.Δ α) ≠ 0) →
      t ≠ 0 →
      g * logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L' ≤
        (e + ε) * logHeight t / finrank ℚ L +
          err (Real.log |(discr L : ℝ)| / finrank ℚ L) (Real.log |(discr L' : ℝ)|)

end Cone

def w986477 : Prop :=
  ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.v768034 g e b → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ,
    𝒞.w738372 g e d ε fun D _ => g * D + C

def w422490 : Prop :=
  ∀ (𝒞 : Cone) (g M : ℕ), 𝒞.v907411 g M → ∃ D : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    (∃ f, w593078 M τ f ≠ 0) →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
        (w693887 : 𝒞.θ ≃ w935068 g M) (w322887 : 𝒞.Φ ≃ Frame g M) (y' : 𝒞.η → L') (κ : ℂ),
        i'.comp (algebraMap L L') = i ∧ finrank L L' ≤ D ∧ κ ≠ 0 ∧ y ≠ 0 ∧
        (∀ G ∈ 𝒞.I, aeval (𝒞.w071940 (y ∘ w693887) y') G = 0) ∧
        (∃ α, aeval (𝒞.w071940 (y ∘ w693887) y') (𝒞.Δ α) ≠ 0) ∧
        ∀ f, i' (aeval (𝒞.w071940 (y ∘ w693887) y') (𝒞.W f)) = κ * w593078 M τ (w322887 f)

def w134122 : Prop :=
  ∀ (L L₁ L₂ ι ι' : Type) [Field L] [NumberField L] [Field L₁] [NumberField L₁] [Algebra L L₁]
    [Field L₂] [NumberField L₂] [Algebra L L₂] [Finite ι] [Finite ι'] (i₁ : L₁ →+* ℂ)
    (i₂ : L₂ →+* ℂ) (e : ι ≃ ι') (w₁ : ι → L₁) (w₂ : ι' → L₂) (κ : ℂ),
    i₁.comp (algebraMap L L₁) = i₂.comp (algebraMap L L₂) → κ ≠ 0 →
    (∀ j, i₁ (w₁ j) = κ * i₂ (w₂ (e j))) → w274347 L w₁ = w274347 L w₂

end w439130.w611278
