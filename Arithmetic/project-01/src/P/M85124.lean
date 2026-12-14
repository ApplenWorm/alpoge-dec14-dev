import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473

namespace w820714

variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]

theorem w642458 (hF : w989151) (P : w308973 s r φ) (𝓛 : v963597 (Fin s) r)
    (c : 𝓛.γ → R) (x : w033810 s r φ → R) (E : R)
    (hden : w021680 c x (v796865 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * w021680 c x (v022325 P 𝓛 g 0 a) = w021680 c x a := by
  have hE : E * ∏ i, w021680 c x (w252402 P 𝓛 i) ^ v495401 g = 1 := by
    rw [v796865, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (w991129 s r φ) (fun i => w021680 c x (w252402 P 𝓛 i)) (v495401 g) 0 E
    (w021680 c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [v022325, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h

end w820714

open w820714 in
theorem w244931 : w820714 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, w308973.v493246, w515368, w811814, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (w642458 hF P 𝓛 c x E hden _).symm

end w439130.w078010
