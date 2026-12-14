import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473
open w439130.V.w214750.v126221 (subst)

namespace w244392

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem w998682 (c : γ → F) (z : v295377 s r φ F) (l : Fin s ⊕ Fin r) :
    w021680 c (w452128 z) (v724479 (γ := γ) (φ := φ) l) = z.x l := by
  simp [w021680, v724479, w452128]

theorem w214718 (c : γ → F) (z : v295377 s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    w021680 c (w452128 z) (w697876 (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [w021680, w697876, w452128]

theorem w829749 (c : γ → F) (z : v295377 s r φ F) (a : Bool) :
    w021680 c (w452128 z) (w405995 (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [w021680, w405995, w452128]

theorem w428968 (c : γ → F) (z : v295377 s r φ F) :
    w021680 c (w452128 z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [w021680, size, w452128]

theorem w017114 (c : γ → F) (z : v295377 s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    w021680 c (w452128 z) (w907641 (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [w021680, w907641, w452128]

end w244392

open w244392 in
theorem w659812 : w244392 := by
  intro hF w513829 s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU w083319
  rw [v796865, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show w252402 P 𝓛 (.inl l) = v724479 l from rfl, w998682]
    exact hU.1 l
  · rw [show w252402 P 𝓛 (.inr (.inl a)) = w405995 a from rfl, w829749]
    exact (hU.2.1 a).1
  · rw [show w252402 P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, w428968]
    exact (hU.2.1 true).2
  · rw [show w252402 P 𝓛 (.inr (.inr (.inr (.inl j)))) = w982110 P j from rfl,
      (hF s r φ 𝓛.γ F P c (w452128 z) z fun l k => (w214718 c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show w252402 P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      w907641 j f (i, i) from rfl, w017114]
    exact (hU.2.2 j).2 f i
  · rw [show w252402 P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = w200581 𝓛 from rfl,
      ← w513829 s r φ F 𝓛 c (w452128 z)]
    simpa only [w998682] using w083319

end w439130.w078010
