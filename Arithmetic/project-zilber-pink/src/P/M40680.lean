import P.M99013

set_option autoImplicit false
noncomputable section
namespace w175273
open Matrix w581521

variable {n : ℕ} (D : w194980 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def w843849 (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), ∃ μ₁ ∈ v202846 D μ₀, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (∀ x ∈ U, ad D.L ℂ μ₁ *ᵥ v508012 ℂ x ∈ w228282.w534672 ℂ (U : Set (Fin n → ℚ))) ∧
    S = w228282.v954721 (Eqv D Γ) {μ ∈ v202846 D μ₀ | μ - μ₁ ∈ w228282.w534672 ℂ (U : Set (Fin n → ℚ))}

def w548916 (μ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {μ' ∈ v202846 D μ₀ | ∃ (U : Submodule ℚ (Fin n → ℚ)) (φ : Matrix (Fin n) (Fin n) ℚ), D.u ≤ U ∧ μ ∈ v232593 D μ₀ U ∧
    (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U ∧ φ *ᵥ ad D.L ℚ x *ᵥ y - ad D.L ℚ (φ *ᵥ x) *ᵥ φ *ᵥ y ∈ D.u) ∧
    (∀ s ∈ D.u, φ *ᵥ s ∈ D.u) ∧ μ' - φ.map (Rat.cast : ℚ → ℂ) *ᵥ μ ∈ w228282.w534672 ℂ (D.u : Set (Fin n → ℚ))}

def w924124 (a : Fin n → ℂ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ G : Submodule ℚ (Fin n ⊕ Fin n → ℚ),
    (∀ x ∈ G, ∀ y ∈ G, Sum.elim (ad D.L ℚ (x ∘ .inl) *ᵥ y ∘ .inl) (ad D.L ℚ (x ∘ .inr) *ᵥ y ∘ .inr) ∈ G) ∧
    (∀ s ∈ D.u, Sum.elim s (fun _ => 0) ∈ G ∧ Sum.elim (fun _ => 0) s ∈ G) ∧ S.Nonempty ∧
    S = w228282.v954721 (Eqv D Γ) {μ ∈ v202846 D μ₀ | Sum.elim a μ ∈ w228282.w534672 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))}

def w555635 : Prop :=
  ∀ (n : ℕ) (D : w194980 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ w715738 D → v724242 D μ₀ Γ → ∀ a ∈ v202846 D μ₀,
    w228282.w924622 (v202846 D μ₀) (w382262 D μ₀ Γ) (w924124 D μ₀ Γ a) (Eqv D Γ) (w293545 D μ₀ - Module.finrank ℚ D.u)

def w361060 : Prop :=
  ∀ (n : ℕ) (D : w194980 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ w715738 D → v724242 D μ₀ Γ →
    ∀ V, w228282.w989219 (v202846 D μ₀) (w382262 D μ₀ Γ) V → {Q | Maximal (fun S => w733592 D μ₀ Γ S ∧ S ⊆ V) Q}.Finite ∧
      ∀ S, w733592 D μ₀ Γ S → S ⊆ V → ∃ Q, Maximal (fun S => w733592 D μ₀ Γ S ∧ S ⊆ V) Q ∧ S ⊆ Q

def w833730 : Prop :=
  ∀ (n : ℕ) (D : w194980 n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ w715738 D → v724242 D μ₀ Γ →
    ∀ V μ, w228282.w989219 (v202846 D μ₀) (w382262 D μ₀ Γ) V →
      (∀ F ∈ w382262 D μ₀ Γ, (∀ p ∈ V ∩ w548916 D μ₀ μ, F p = 0) → ∀ p ∈ V, F p = 0) → w843849 D μ₀ Γ V

end w175273
