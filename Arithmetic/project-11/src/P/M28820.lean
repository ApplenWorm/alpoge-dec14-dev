import P.M88220
import P.M41329

section

noncomputable section
namespace w403962.w179356
open w439130 w439130.V w439130.V.w704960
namespace w018697
open w439130.V.w704960.w018697
open MvPolynomial w439130.V.w618655
open Fintype (card)

namespace w442648

theorem w586498 (w727006 : w450958) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  (w727006 σ σ g g' P P).1 h hP

def w192970 {σ : Type} [Fintype σ] {d : ℕ} (x : σ → MvPolynomial (Fin d) ℤ) :
    MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ :=
  ∑ p, rename Sum.inl (x p) * X (Sum.inr (Sum.inl p))

theorem w524408 (w727006 : w450958) {σ : Type} [Fintype σ] {d g : ℕ}
    (x : σ → MvPolynomial (Fin d) ℤ) (hx : ∀ p, v992012 g (x p)) :
    v992012 (g + 1 + card σ) (w192970 x) := by
  have term : ∀ p ∈ (Finset.univ : Finset σ),
      v992012 (g + 1) (rename Sum.inl (x p) * X (Sum.inr (Sum.inl p)) :
        MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ) := by
    intro p _
    obtain ⟨-, -, -, -, -, -, -, -, -, w994600, -⟩ :=
        w727006 (Fin d) (Fin d ⊕ (σ ⊕ Fin d)) g g (x p) (x p)
    obtain ⟨-, -, hX, -, -, -, hmul, -⟩ := w727006 (Fin d ⊕ (σ ⊕ Fin d)) (Fin d ⊕ (σ ⊕ Fin d)) g 1
      (rename Sum.inl (x p)) (X (Sum.inr (Sum.inl p)))
    exact hmul (w994600 (hx p) Sum.inl) (hX _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ :=
    w727006 (Fin d ⊕ (σ ⊕ Fin d)) σ (g + 1) (g + 1) 0 0
  have := (hsum Finset.univ _ term).1
  rwa [Finset.card_univ] at this

theorem v713420 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ B] (f : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) :
    aeval (f ∘ v) P = f (aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w622139 {d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : Fin d → A) :
    w018697.v716576 (f ∘ z) = f ∘ w018697.v716576 z := by
  funext i
  simp only [w018697.v716576, Function.comp_apply, ← Polynomial.coeff_map, Polynomial.map_prod,
      Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]

theorem w863579 {σ ι A : Type} [CommRing A] {inst : Algebra ℤ (MvPolynomial σ A)}
    (e : ι → A) (R : MvPolynomial (σ ⊕ ι) ℤ) :
    aeval (Sum.elim X (C ∘ e) : σ ⊕ ι → MvPolynomial σ A) R =
      map (aeval e).toRingHom (sumAlgEquiv ℤ σ ι R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem w247304 {σ : Type} [Fintype σ] {d : ℕ} {A : Type} [CommRing A]
    {inst : Algebra ℤ (MvPolynomial σ A)}
    (x : σ → MvPolynomial (Fin d) ℤ) (z : Fin d → A) (s : Fin d → Fin d) :
    aeval (Sum.elim ((C ∘ z) ∘ s) (Sum.elim X (C ∘ w018697.v716576 z)) :
        Fin d ⊕ (σ ⊕ Fin d) → MvPolynomial σ A) (w192970 x) =
      ∑ p, C (aeval (z ∘ s) (x p)) * X p := by
  simp only [w192970, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr,
    Sum.elim_inl]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (C ∘ z) ∘ s = (C : A →+* MvPolynomial σ A) ∘ (z ∘ s) from rfl, v713420]

theorem v555435 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (2 * g + 1) ≤ G' g := by
  have h₀ : 2 * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.1.2 g)
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  exact hG.le (hG.1.v073861 h₀) (by norm_num)

end w442648

open w442648 in
theorem w419146 : w018697.w442648 := by
  intro w727006 G G' hG maps g d σ _ x hd hx
  have hH : v992012 (2 * g + 1) (w192970 x) :=
    w586498 w727006 (by omega) (w524408 w727006 x hx)
  obtain ⟨R, hR, w107972⟩ := maps (2 * g + 1) d d (σ ⊕ Fin d) Sum.inr (w192970 x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w734129, -⟩ :=
      w727006 σ (Fin d) (G (2 * g + 1)) 0 0 0
    exact w586498 w727006 (v555435 hG g) (w734129 R hR α)
  · have hy : (Sum.elim X (C ∘ w018697.v716576 z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
      w018697.v716576 (C ∘ z) := by
      rw [w622139]; rfl
    have h := w107972 (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ w018697.v716576 z)) hy
    rw [w863579] at h
    simp only [w247304] at h
    rw [← h, coeff_map]
    rfl

end w403962.w179356.w018697
