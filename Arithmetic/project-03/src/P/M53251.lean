module
public import P.M72417

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

def w474073 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ), (w582686 p Φ).coeff 0 = lo p (w454857 p Φ)

def w138148 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ),
  (w582686 p Φ).coeff 1 = lo p (pderiv 0 (w454857 p Φ)) ^ p * X (w321856 0 1) + lo p (pderiv 1 (w454857 p Φ)) ^ p * X (w321856 1 1) +
    lo p (w116538 p Φ)

def w118111 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ),
  IsWeightedHomogeneous (w439130.v447140.wt a b) Ψ δ →
  v602423 p a b (w603970 p b Ψ) = C (b : w646443 p) * X (w321856 1 0) ^ p * (w582686 p Ψ).coeff 1 -
          C (δ : w646443 p) * (w582686 p Ψ).coeff 0 ^ p * X (w321856 1 1) ∧
  v602423 p a b (w989800 p a Ψ) = C (a : w646443 p) * X (w321856 0 0) ^ p * (w582686 p Ψ).coeff 1 -
          C (δ : w646443 p) * (w582686 p Ψ).coeff 0 ^ p * X (w321856 0 1)

def w362078 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : Fin 2 → ℤ) (f : w669257 p),
  w271110 p a b x (Polynomial.C f) = eval (fun i => (x i : w646443 p)) f

def w878540 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : w101355 p), w239030 p a b E Q →
  v602423 p a b Q ∈ w271546 p w184290 (w646443 p) (w755173 a b) ((E : ℝ) / p)

def w517786 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ω : Fin 2 → ℝ) (n : ℕ) (F : v129527 (w646443 p) w184290) (G A : ℕ → v129527 (w646443 p) w184290)
  (w : ℝ) (g : ℕ → ℝ), F ∈ w548977 p w184290 (w646443 p) ω w → (∀ j, G j ∈ w548977 p w184290 (w646443 p) ω (g j)) →
  F = ∑ j ∈ Finset.range (n + 1), G j * A j →
  ∃ A' : ℕ → v129527 (w646443 p) w184290, (∀ j, A' j ∈ w271546 p w184290 (w646443 p) ω (w - g j)) ∧ F = ∑ j ∈ Finset.range (n + 1), G j * A' j

def w618295 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ),
  w908460 p b (w603970 p b Ψ) = -Polynomial.C (C (b : w646443 p) * X 1 ^ p * w454857 p Ψ ^ (p - 1) * pderiv 0 (w454857 p Ψ)) ∧
  (IsWeightedHomogeneous (w439130.v447140.wt a b) Ψ δ → ∀ l m : ZMod p,
    ∃ g : w669257 p, w908460 p b (w988498 p a b l m Ψ) = Polynomial.C (w454857 p Ψ ^ (p - 1) * g))

def w567037 : Prop := ∀ (p : ℕ) [Fact p.Prime] (b : ℕ) (f : w101355 p),
  (w908460 p b)^[p] f = Polynomial.C (C (b : w646443 p) * X 1 ^ p) * Polynomial.derivative f

def w732475 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E : ℕ) (f g : w101355 p),
  (w239030 p a b E f → w239030 p a b (E - a) (w908460 p b f)) ∧ (w908460 p b f).natDegree ≤ f.natDegree ∧
  w908460 p b (f * g) = w908460 p b f * g + f * w908460 p b g ∧ w908460 p b (f + g) = w908460 p b f + w908460 p b g

def w783950 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (h : w669257 p) (om Q : w101355 p), w299659 p a b h om → w166059 p a b h om 0 Q

def w952228 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r : ℕ) (h : w669257 p) (om Q : w101355 p),
  w299659 p a b h om → w166059 p a b h om r Q → w166059 p a b h om (r - 1) (w908460 p b Q)

def w298411 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r k : ℕ) (h g : w669257 p) (om Q : w101355 p),
  w166059 p a b h om r Q → w166059 p a b h om (r + k) (Polynomial.C (h ^ k * g) * Q)

def w716917 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ r : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (l m l' m' : ZMod p) (Q : w101355 p),
  v999155 a b δ Φ → w032595 p a b Φ → δ + 2 < p →
  IsRelPrime (w697402 p l m Φ) (w454857 p Φ) → (a = b ∨ l * m = 0) → IsRelPrime (w697402 p l' m' Φ) (w454857 p Φ) → (a = b ∨ l' * m' = 0) →
  w166059 p a b (w454857 p Φ) (w988498 p a b l m Φ) r Q → w166059 p a b (w454857 p Φ) (w988498 p a b l' m' Φ) r Q

def w833813 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (l m : ZMod p),
  IsWeightedHomogeneous (w439130.v447140.wt a b) Φ δ → IsRelPrime (w697402 p l m Φ) (w454857 p Φ) → (a = b ∨ l * m = 0) →
  w299659 p a b (w454857 p Φ) (w988498 p a b l m Φ)

def w406868 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : Fin 2 → ℤ), 0 < a → 0 < b → Nat.Coprime a b → a * b < p →
  ¬ (p : ℤ) ∣ x 0 * x 1 → w299659 p a b (w454857 p (w652651 a b x)) (w603970 p b (w652651 a b x))

def w137002 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ),
  v999155 a b δ Φ → w032595 p a b Φ → δ < p → ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ → IsRelPrime (w454857 p (w652651 a b x)) (w454857 p Φ)

def w831683 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E i : ℕ) (x : Fin 2 → ℤ) (Q : w101355 p),
  0 < a → 0 < b → Nat.Coprime a b → a * b < p → ¬ (p : ℤ) ∣ x 0 * x 1 → w239030 p a b E Q → i + 1 < p →
  w166059 p a b (w454857 p (w652651 a b x)) (w603970 p b (w652651 a b x)) i Q →
  ¬ w166059 p a b (w454857 p (w652651 a b x)) (w603970 p b (w652651 a b x)) (i + 1) Q →
  w271110 p a b x ((w908460 p b)^[i] Q) ≠ 0


def w516981 : Prop := ∀ (p : ℕ) [Fact p.Prime] (b T : ℕ) (Q : w101355 p), 0 < b → b < p → Q ≠ 0 → Q.natDegree = T → T < p →
  (v778588 p b T Q).det ≠ 0

def w157103 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b T r m : ℕ) (h : w669257 p) (om Q : w101355 p),
  w299659 p a b h om → Q.natDegree ≤ T → w166059 p a b h om r Q →
  m + T * (T + 1) / 2 ≤ ∑ j ∈ Finset.range (T + 1), (r - p * j) → h ^ m ∣ (v778588 p b T Q).det

def w293752 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T : ℕ) (Q : w101355 p), w239030 p a b E Q →
  ∃ w : ℕ, (v778588 p b T Q).det.IsWeightedHomogeneous (w439130.v447140.wt a b) w ∧
    w ≤ ∑ j ∈ Finset.range (T + 1), (E - p * (a + b) * j)

def w794096 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b w r : ℕ) (f : w669257 p) (h : Fin r → w669257 p) (δ m : Fin r → ℕ),
  0 < a → 0 < b → f ≠ 0 → f.IsWeightedHomogeneous (w439130.v447140.wt a b) w →
  (∀ s, (h s).IsWeightedHomogeneous (w439130.v447140.wt a b) (δ s) ∧ h s ^ m s ∣ f) →
  Pairwise (fun s t => IsRelPrime (h s) (h t)) → ∑ s, δ s * m s ≤ w

def w533093 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T r : ℕ) (h : Fin r → w669257 p) (om : Fin r → w101355 p) (δ i : Fin r → ℕ)
  (Q : w101355 p), 0 < a → 0 < b → b < p → Q ≠ 0 → Q.natDegree = T → T < p → w239030 p a b E Q →
  (∀ s, (h s).IsWeightedHomogeneous (w439130.v447140.wt a b) (δ s) ∧ w299659 p a b (h s) (om s) ∧ w166059 p a b (h s) (om s) (i s) Q) →
  Pairwise (fun s t => IsRelPrime (h s) (h t)) →
  ∑ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1)) ≤
    (T + 1) * (2 * E - p * (a + b) * T)

def w618893 : Prop := ∀ a b w : ℕ, 0 < a → 0 < b → Nat.Coprime a b → w + 1 ≤ a * b * (w247045 a b w + 1)

def w876595 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ E T n : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ),
  0 < a → 0 < b → Nat.Coprime a b → a * b ∣ δ → δ < p → IsWeightedHomogeneous (w439130.v447140.wt a b) Φ δ → w454857 p Φ ≠ 0 →
  IsRelPrime (w697402 p l m Φ) (w454857 p Φ) → (a = b ∨ l * m = 0) →
  ∑ j ∈ Finset.range (T + 1), p * (n - j) * (δ / (a * b)) < ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then w247045 a b (E - p * (a + b) * j) else 0) →
  ∃ Q : w101355 p, Q ≠ 0 ∧ w239030 p a b E Q ∧ Q.natDegree ≤ T ∧ w166059 p a b (w454857 p Φ) (w988498 p a b l m Φ) (p * n) Q

def v448086 : Prop := ∀ a b δ ν p : ℕ, 0 < a → a ≤ b → Nat.Coprime a b → a + b < δ → a * b ∣ δ → 1 ≤ ν →
  (δ + ν + 2) ^ 5 < p → ∃ T E : ℕ, 2 * δ * T ≤ (δ + ν + 2) ^ 3 ∧
  ∑ j ∈ Finset.range (T + 1), p * (ν - j) * (δ / (a * b)) < ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then w247045 a b (E - p * (a + b) * j) else 0) ∧
  ∀ T' i : ℕ, T' ≤ T →
    (δ : ℤ) * (2 * ∑ j ∈ Finset.range (T' + 1), ((p * ν - p * j : ℕ) : ℤ) - T' * (T' + 1)) +
      (a * b : ℕ) * (2 * ∑ j ∈ Finset.range (T' + 1), ((i - p * j : ℕ) : ℤ) - T' * (T' + 1)) ≤
      (T' + 1) * (2 * E - p * (a + b) * T') →
    i + 1 < p ∧ ((E + i * (δ - a) : ℕ) : ℝ) ≤ p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1)

def w329879 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ ν : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ),
  v999155 a b δ Φ → w032595 p a b Φ → 1 ≤ ν → (δ + ν + 2) ^ 5 < p →
  IsRelPrime (w697402 p l m Φ) (w454857 p Φ) → (a = b ∨ l * m = 0) → ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ →
  ∃ (Q : w101355 p) (E T : ℕ), Q.natDegree ≤ T ∧ 2 * δ * T ≤ (δ + ν + 2) ^ 3 ∧ w239030 p a b E Q ∧
    (E : ℝ) ≤ p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1) ∧
    w166059 p a b (w454857 p Φ) (w988498 p a b l m Φ) (p * ν) Q ∧ w271110 p a b x Q ≠ 0

def w213354 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T w413722 : ℕ) (u v : w669257 p) (Q : w101355 p), Q.natDegree ≤ T →
  ∃ c : ℕ → w669257 p, Polynomial.C (u ^ T) * Q =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j ∧
    (w239030 p a b E Q → u.IsWeightedHomogeneous (w439130.v447140.wt a b) w413722 →
      v.IsWeightedHomogeneous (w439130.v447140.wt a b) (w413722 + p * (a + b)) →
      ∀ j, (c j).IsWeightedHomogeneous (w439130.v447140.wt a b) (E + T * w413722 - j * (w413722 + p * (a + b))))

def w586370 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r T : ℕ) (h u v : w669257 p) (c : ℕ → w669257 p) (Q : w101355 p),
  IsRelPrime u h → w166059 p a b h (Polynomial.C u * Polynomial.X + Polynomial.C v) r Q → Q.natDegree ≤ T →
  Polynomial.C (u ^ T) * Q =
    ∑ j ∈ Finset.range (T + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j →
  ∀ j ≤ T, h ^ (r - p * j) ∣ c j

def w326355 : Prop := ∀ (R : Type) [CommRing R] (A B β γ : R) (ν T : ℕ) (e : ℕ → R), ∃ A' : ℕ → R,
  ∑ j ∈ Finset.range (T + 1), A ^ (ν - j) * e j * (β * B + γ * A) ^ j =
    ∑ j ∈ Finset.range (ν + 1), A ^ (ν - j) * B ^ j * A' j

def w946769 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b wf w814908 K : ℕ) (f g : w669257 p) (i : Fin 2), 0 < a → 0 < b → Nat.Coprime a b →
  f.IsWeightedHomogeneous (w439130.v447140.wt a b) wf → g.IsWeightedHomogeneous (w439130.v447140.wt a b) w814908 → IsRelPrime f g →
  wf + w814908 < w439130.v447140.wt a b i * K + a + b → ∃ A B : w669257 p, X i ^ K = A * f + B * g

def w372629 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), v999155 a b δ Φ → w032595 p a b Φ →
  δ + 2 < p → ∃ (l₁ m₁ l₂ m₂ : ZMod p) (w₁ w₂ : ℕ), w₁ < δ ∧ w₂ < δ ∧
    IsRelPrime (w697402 p l₁ m₁ Φ) (w454857 p Φ) ∧ (a = b ∨ l₁ * m₁ = 0) ∧ (w697402 p l₁ m₁ Φ).IsWeightedHomogeneous (w439130.v447140.wt a b) w₁ ∧
    IsRelPrime (w697402 p l₂ m₂ Φ) (w454857 p Φ) ∧ (a = b ∨ l₂ * m₂ = 0) ∧ (w697402 p l₂ m₂ Φ).IsWeightedHomogeneous (w439130.v447140.wt a b) w₂ ∧
    IsRelPrime (w697402 p l₁ m₁ Φ) (w697402 p l₂ m₂ Φ)

def w290315 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ ν E T : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (Q : w101355 p),
  v999155 a b δ Φ → w032595 p a b Φ → 1 ≤ ν → (δ + ν + 2) ^ 5 < p → Q.natDegree ≤ T → 2 * δ * T ≤ (δ + ν + 2) ^ 3 →
  w239030 p a b E Q →
  (∀ l m : ZMod p, IsRelPrime (w697402 p l m Φ) (w454857 p Φ) → (a = b ∨ l * m = 0) →
    w166059 p a b (w454857 p Φ) (w988498 p a b l m Φ) (p * ν) Q) →
  ∀ i : Fin 2, ∃ (K : ℕ) (A : ℕ → v129527 (w646443 p) w184290), K ≤ (δ + ν + 2) ^ 3 ∧
    (∀ j, A j ∈ w271546 p w184290 (w646443 p) (w755173 a b) ((E : ℝ) / p + w755173 a b i * K - δ * ν)) ∧
    w199037 p w184290 (w646443 p) (X i) ^ K * v602423 p a b Q = ∑ j ∈ Finset.range (ν + 1),
      (w582686 p Φ).coeff 0 ^ (p * (ν - j)) * (w582686 p Φ).coeff 1 ^ j * A j

def w409826 : Prop := ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), v999155 a b δ Φ →
  ∃ D : ℤ, D ≠ 0 ∧ v023688 D ≤ 8 * δ * (Real.log (max 1 (w859874 Φ)) + δ) ∧
    ∀ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ D → δ < p → w032595 p a b Φ


def w366460 : Prop := ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), v999155 a b δ Φ → a * b ∣ δ

def w797495 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ m w : ℕ) (h : w669257 p), 0 < a → 0 < b → Nat.Coprime a b → a * b ∣ δ →
  h ≠ 0 → h.IsWeightedHomogeneous (w439130.v447140.wt a b) δ →
  ∃ L : w669257 p →ₗ[w646443 p] (Fin (m * (δ / (a * b))) → w646443 p),
    ∀ f : w669257 p, f.IsWeightedHomogeneous (w439130.v447140.wt a b) w → L f = 0 → h ^ m ∣ f

end w439130.v447140.w851393
