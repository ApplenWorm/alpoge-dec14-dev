import P.M61294

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473
open Fintype (card)

namespace w368317

variable {σ : Type}

theorem w586498 (hL : w450958) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  (hL σ σ g g' P P).1 h hP

theorem w231464 (hL : w450958) (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1

theorem w721313 (hL : w450958) (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem w002415 (hL : w450958) : v992012 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

theorem w954167 (hL : w450958) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (i : σ) :
    v992012 (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem w903527 {τ : Type} (hL : w450958) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P)
    (f : σ → τ) : v992012 g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem w975226 (hL : w450958) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, v992012 g (M i j)) : v992012 (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem w939727 (hL : w450958) {s r : ℕ} {φ γ : Type} (P : w308973 s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    v992012 1 (P.v761929 (w696835 (γ := γ) (φ := φ)) j l k) := by
  unfold w308973.v761929
  split_ifs
  · exact w721313 hL _
  · exact w002415 hL
  · exact w231464 hL 1

theorem w268673 (hL : w450958) {s r : ℕ} {φ γ : Type} (P : w308973 s r φ) (j : ℕ) :
    v992012 ((s + r) * (1 + (s + r))) (w982110 (γ := γ) (φ := φ) P j) :=
  w975226 hL _ fun _ _ => w939727 hL P j _ _

theorem w753561 (hL : w450958) {s r g : ℕ} {φ : Type} (𝓛 : v963597 (Fin s) r)
    (h : 𝓛.v074912 g) : v992012 (r * (2 * g + r)) (w200581 (φ := φ) 𝓛) := by
  unfold w200581 v882934
  refine w903527 hL (w975226 hL _ fun i j => ?_) _
  exact w954167 hL (w903527 hL (h.2.2 i) _) _

end w368317

open w368317 in
theorem w057865 : w368317 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact w586498 hL h1 (w721313 hL _)
  · exact w586498 hL h1 (w721313 hL _)
  · exact w586498 hL h1 (by simpa [w252402, size] using w721313 hL _)
  · refine w586498 hL ?_ (w268673 hL P j)
    nlinarith
  · refine w586498 hL h1 ?_
    show v992012 1 (w907641 _ _ _)
    simpa [w907641] using w721313 hL _
  · refine w586498 hL ?_ (w753561 hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith

end w439130.w078010
