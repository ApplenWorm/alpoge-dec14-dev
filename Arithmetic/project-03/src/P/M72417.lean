module
public import P.M33002

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable (p : ℕ)

def w321856 (i j : Fin 2) : v973332 w184290 := ⟨(i, (j : ℕ)), j.isLt⟩

def w861641 (Φ : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ m ∈ (expand p Φ - Φ ^ p).support, monomial m ((expand p Φ - Φ ^ p).coeff m / (p : ℤ))

def w652651 (a b : ℕ) (x : Fin 2 → ℤ) : MvPolynomial (Fin 2) ℤ := C (x 1 ^ a) * X 0 ^ b - C (x 0 ^ b) * X 1 ^ a

def w247045 (a b w : ℕ) : ℕ := ((Finset.range (w + 1) ×ˢ Finset.range (w + 1)).filter fun q => a * q.1 + b * q.2 = w).card

variable [Fact p.Prime]

abbrev w646443 : Type := w080701.w702044 p
abbrev w669257 : Type := MvPolynomial (Fin 2) (w646443 p)
abbrev w101355 : Type := Polynomial (w669257 p)

def w454857 (Φ : MvPolynomial (Fin 2) ℤ) : w669257 p := map (Int.castRingHom (w646443 p)) Φ

def w116538 (Φ : MvPolynomial (Fin 2) ℤ) : w669257 p := map (Int.castRingHom (w646443 p)) (w861641 p Φ)

def w032595 (a b : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  Squarefree (w454857 p Φ) ∧ ((a = 1 ∧ b = 1) ∨ (¬ (X 0 : w669257 p) ∣ w454857 p Φ ∧ ¬ (X 1 : w669257 p) ∣ w454857 p Φ))

def lo : w669257 p →ₐ[w646443 p] v129527 (w646443 p) w184290 := rename fun i => w321856 i 0

def w847231 (a b : ℕ) : v129527 (w646443 p) w184290 :=
  C (b : w646443 p) * X (w321856 1 0) ^ p * X (w321856 0 1) - C (a : w646443 p) * X (w321856 0 0) ^ p * X (w321856 1 1)

def v602423 (a b : ℕ) : w101355 p →+* v129527 (w646443 p) w184290 := Polynomial.eval₂RingHom (lo p).toRingHom (w847231 p a b)

def w271110 (a b : ℕ) (x : Fin 2 → ℤ) (f : w101355 p) : w646443 p := ev (w646443 p) w184290 (w664217 p (w646443 p) x) (v602423 p a b f)

def w908460 (b : ℕ) (f : w101355 p) : w101355 p :=
  f.sum (fun j q => Polynomial.monomial j (pderiv 0 q)) -
    Polynomial.C (C (b : w646443 p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f

def w603970 (b : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : w101355 p :=
  Polynomial.C (pderiv 0 (w454857 p Ψ) ^ p) * Polynomial.X + Polynomial.C (C (b : w646443 p) * X 1 ^ p * w116538 p Ψ)

def w989800 (a : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : w101355 p :=
  -(Polynomial.C (pderiv 1 (w454857 p Ψ) ^ p) * Polynomial.X) + Polynomial.C (C (a : w646443 p) * X 0 ^ p * w116538 p Ψ)

def w697402 (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : w669257 p :=
  C (algebraMap (ZMod p) (w646443 p) l) * pderiv 0 (w454857 p Ψ) + C (algebraMap (ZMod p) (w646443 p) m) * pderiv 1 (w454857 p Ψ)

def w988498 (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : w101355 p :=
  Polynomial.C (C (algebraMap (ZMod p) (w646443 p) l)) * w603970 p b Ψ - Polynomial.C (C (algebraMap (ZMod p) (w646443 p) m)) * w989800 p a Ψ

def w239030 (a b E : ℕ) (f : w101355 p) : Prop :=
  ∀ j, (f.coeff j).IsWeightedHomogeneous (w439130.v447140.wt a b) (E - p * (a + b) * j) ∧
    (E < p * (a + b) * j → f.coeff j = 0)

def w166059 (a b : ℕ) (h : w669257 p) (om : w101355 p) (r : ℕ) (Q : w101355 p) : Prop :=
  ∃ (s : w669257 p) (w n : ℕ) (c : ℕ → w669257 p), s.IsWeightedHomogeneous (w439130.v447140.wt a b) w ∧ IsRelPrime s h ∧
    (∀ j, h ^ (r - p * j) ∣ c j) ∧ Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j

def w299659 (a b : ℕ) (h : w669257 p) (om : w101355 p) : Prop :=
  ∃ (u v g : w669257 p) (w : ℕ), om = Polynomial.C u * Polynomial.X + Polynomial.C v ∧
    u.IsWeightedHomogeneous (w439130.v447140.wt a b) w ∧ IsRelPrime u h ∧ w908460 p b om = Polynomial.C (h ^ (p - 1) * g)

def v778588 (b T : ℕ) (Q : w101355 p) : Matrix (Fin (T + 1)) (Fin (T + 1)) (w669257 p) := fun k j => ((w908460 p b)^[k] Q).coeff j

end

end w439130.v447140.w851393
