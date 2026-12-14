import Mathlib
import P.M83901

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I.w179731

open MvPolynomial

noncomputable section

theorem w063804 {σ : Type} (ξ : σ → Fin 3 → ℚ) (k : σ) :
    w099071.I.w107538 ξ (X k) = w099071.I.w669254 (ξ k) k := by
  simp [w099071.I.w107538, mkDerivation_X]

theorem w785230 {σ : Type} (ξ : σ → Fin 3 → ℚ) (p : Fin 3 → ℚ) (k : σ) :
    w099071.I.w107538 ξ (w099071.I.w669254 p k) =
      (C (p 1 : ℂ) + C (2 * p 2 : ℂ) * X k) * w099071.I.w669254 (ξ k) k := by
  simp only [w099071.I.w669254, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, w063804, smul_eq_mul, mul_zero, add_zero, zero_add]
  push_cast
  simp only [map_mul, map_ofNat]
  ring_nf

theorem w444829 {σ : Type} (ξ w005195 : σ → Fin 3 → ℚ) :
    w099071.I.w107538 (ξ + w005195) = w099071.I.w107538 ξ + w099071.I.w107538 w005195 := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.add_apply, w063804, w099071.I.w669254, Pi.add_apply]
  push_cast
  simp only [map_add, add_mul]
  ring

theorem w693286 {σ : Type} (q : ℚ) (ξ : σ → Fin 3 → ℚ) :
    w099071.I.w107538 (q • ξ) = (q : ℂ) • w099071.I.w107538 ξ := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.smul_apply, w063804, w099071.I.w669254, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [map_mul, MvPolynomial.smul_eq_C_mul]
  ring

theorem w836126 {σ : Type} : w099071.I.w107538 (0 : σ → Fin 3 → ℚ) = 0 := by
  apply MvPolynomial.derivation_ext
  intro k
  simp [w063804, w099071.I.w669254]

theorem w938337 {n : ℕ} (α0 : w099071.w558414 n) (S0 : Finset (Fin n)) : (0 : MvPolynomial S0 ℂ) ∈ w099071.I.w235974 α0 S0 :=
  fun u _ => by simp

theorem w810769 {n : ℕ} {α0 : w099071.w558414 n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ w099071.I.w235974 α0 S0) (h' : Q' ∈ w099071.I.w235974 α0 S0) : Q + Q' ∈ w099071.I.w235974 α0 S0 :=
  fun u hu => by simp [map_add, h u hu, h' u hu]

theorem w357860 {n : ℕ} {α0 : w099071.w558414 n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ w099071.I.w235974 α0 S0) (h' : Q' ∈ w099071.I.w235974 α0 S0) : Q - Q' ∈ w099071.I.w235974 α0 S0 :=
  fun u hu => by simp [map_sub, h u hu, h' u hu]

theorem w798711 {n : ℕ} {α0 : w099071.w558414 n} {S0 : Finset (Fin n)} (c : ℂ) {Q : MvPolynomial S0 ℂ}
    (h : Q ∈ w099071.I.w235974 α0 S0) : c • Q ∈ w099071.I.w235974 α0 S0 :=
  fun u hu => by simp [MvPolynomial.smul_eval, h u hu]

end

end w099071.I.w179731

namespace w099071.I

open MvPolynomial

theorem w708368 : w099071.I.w356825 := by
  intro σ ξ w005195
  apply MvPolynomial.derivation_ext
  intro k
  rw [Derivation.commutator_apply]
  simp only [w179731.w063804]
  simp only [w179731.w785230]
  simp only [w099071.I.w415667, w099071.I.w059037, w099071.I.w669254,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  push_cast
  simp only [map_sub, map_mul, map_ofNat]
  ring

theorem w154305 : w099071.I.w318190 := by
  intro n α0 S0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q _
    rw [w179731.w836126]
    exact w179731.w938337 α0 S0
  · intro ξ hξ w005195 w474137 Q hQ
    rw [w179731.w444829, Derivation.add_apply]
    exact w179731.w810769 (hξ Q hQ) (w474137 Q hQ)
  · intro q ξ hξ Q hQ
    rw [w179731.w693286, Derivation.smul_apply]
    exact w179731.w798711 _ (hξ Q hQ)
  · intro ξ hξ w005195 w474137 Q hQ
    rw [w099071.I.w708368, Derivation.commutator_apply]
    exact w179731.w357860 (hξ _ (w474137 Q hQ)) (w474137 _ (hξ Q hQ))

end w099071.I
