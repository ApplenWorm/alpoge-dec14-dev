module
public import P.M36938
public import P.M35192

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655 Matrix

namespace w303889
variable {𝒞 : Cone} {g : ℕ} (𝓗 : w303889 𝒞 g) {S : Type} [CommRing S]

def w028352 (x v : 𝒞.θ ⊕ 𝒞.η → S) : Prop :=
  ∀ a e e', 𝓗.v137121 x a v e e' = 𝓗.v137121 x a v e' e ∧
    (∀ b, x (.inl b) ^ 2 * 𝓗.v137121 x a v e e' = x (.inl a) ^ 2 * 𝓗.v137121 x b v e e') ∧
    ∀ E₀, aeval x (𝓗.D E₀) * 𝓗.v137121 x a v e e' = ∑ j, 𝓗.v412643 x E₀ e j * 𝓗.v137121 x a v (E₀ j) e'

end w303889

namespace w273462

def w879685 (g : ℕ) (t : w594081 g) : Derivation ℂ (w951984 g) (w951984 g) :=
  w439130.w056416.Derivation.w675239 (w439130.w056416.w999892.w459871 (w144373 g) (Pi.single t 1))

def w945843 : Prop := w738352 fun g _ _ T 𝓗 =>
  (∀ E₀ E : Fin g → 𝓗.E, 𝓗.D E₀ ^ g * 𝓗.D E -
      𝓗.D E₀ * (Matrix.of fun i j => 𝓗.D (Function.update E₀ j (E i))).det ∈ T.cone.I) ∧
  (∀ (E₀ : Fin g → 𝓗.E) i j, i ≠ j → 𝓗.D (Function.update E₀ j (E₀ i)) ∈ T.cone.I) ∧
  ∀ a e e', ∑ c, 𝓗.R a e e' c * X (.inl c) ∈ T.cone.I

def w375330 : Prop := w738352 fun g _ _ T 𝓗 => ∀ t : w594081 g,
  𝓗.w028352 (fun l => T.ρ (X l)) fun l => w879685 g t (T.ρ (X l))

def w827852 : Prop := w738352 fun g _ _ T 𝓗 =>
  (∀ t : w594081 g, 𝓗.w028352 (fun l => T.ρ (X l)) fun l => w879685 g t (T.ρ (X l))) →
  ∀ (F : Type) [Field F] [CharZero F] (x : T.cone.θ ⊕ T.cone.η → F), 𝓗.v606273 x →
    ∀ v, w303889.v864413 T.cone x v → 𝓗.w028352 x v

theorem w708520 (h₁ : w945843) (h₂ : w375330) (h₃ : w827852) : w273462 := by
  intro g M s T R U hM hT hR hU
  obtain ⟨l₁, l₂, l₃⟩ := h₁ g M s T R U hM hT hR hU
  intro F _ _ x hx
  refine ⟨fun E₀ E => ?_, fun E₀ i j hij => ?_, fun a e e' => ?_, fun v w573381 => ?_⟩
  · have h := hx.1 _ (l₁ E₀ E)
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, AlgHom.map_det] at h
    exact h
  · exact hx.1 _ (l₂ E₀ i j hij)
  · have h := hx.1 _ (l₃ a e e')
    simpa [w303889.v137121, map_sum] using h
  · exact h₃ g M s T R U hM hT hR hU (h₂ g M s T R U hM hT hR hU) F x hx v w573381

end w273462
end w439130.w611278.w960669
