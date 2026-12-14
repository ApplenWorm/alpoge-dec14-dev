import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473
open Fintype (card)

namespace w987452

theorem w344873 {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (w991129 s r φ) ≤ (g + 2) ^ 3 := by
  simp only [w991129, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith

theorem w185658 (hL : w450958) (hF : w388015) (hU : w368317)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : w308973 s r φ} {𝓛 : v963597 (Fin s) r}
    (hP : w359020 D W T θ e t g P 𝓛) (k : w991129 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : v992012 b a) : v992012 (b + 9 * (g + 2) ^ 7) (v022325 P 𝓛 g k a) := by
  have hc : card (w991129 s r φ) ≤ (g + 2) ^ 3 :=
    w344873 (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (w252402 P 𝓛) a (v495401 g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (w991129 s r φ) * (v495401 g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (v495401 g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have w586233 : (g + 2) ^ 3 * (v495401 g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [v495401]; ring
  omega

theorem w802182 (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end w987452

open w987452 in
theorem w629855 : w987452 := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have w754179 := w802182 g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : v992012 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ w033810 s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := w185658 hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : v022325 P 𝓛 g (fun _ => 0) 1 = v796865 P 𝓛 g := by
      simp [v022325, v796865]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := w185658 hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h

end w439130.w078010
