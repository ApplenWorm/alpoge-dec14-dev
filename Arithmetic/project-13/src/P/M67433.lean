import P.M29086

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w545473

namespace w734558

lemma mono (hB : w450958) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  (hB σ σ g g' P P).1 h hP

lemma w465224 (hB : w450958) {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (hB σ σ 0 0 0 0).2.2.1 i

lemma w291414 (hB : w450958) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (hB σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

lemma w292312 (hB : w450958) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : v992012 g P) (i : σ) : v992012 (2 * g) (pderiv i P) :=
  (hB σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

lemma w643945 (hB : w450958) {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : v992012 g P) (f : σ → τ) : v992012 g (rename f P) :=
  (hB σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

lemma w516026 (hB : w450958) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) :=
  ((hB σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

lemma w452826 (g : ℕ) : 3 * g + 2 ≤ (g + 2) ^ 20 := by
  have h : (g + 2) ^ 2 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end w734558

open w734558 in
theorem w822785 : w734558 := by
  intro hB s r D W T θ e t g φ _ _ P 𝓛 hS i
  obtain ⟨-, ⟨-, -, hρ⟩, hcard⟩ := hS
  have key := w452826 g
  rcases i with ⟨i, _ | a⟩
  · exact mono hB (by omega) (w643945 hB (hρ i) _)
  · simp only [w165129, Option.elim]
    refine mono hB ?_ (w516026 hB (g := 2 * g + (1 + 1)) _ _ fun l _ =>
      w291414 hB (w643945 hB (w292312 hB (hρ i) _) _)
        (w291414 hB (w465224 hB _) (w465224 hB _)))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
