module
public import P.M90914

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

def w633485 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    w199037 p (w049505 r m) K (map (v224228 p K m) (ρ j)) ∈ w635708 p K r m k ρ

def w867010 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ)
    (ρ : Fin d → Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) (i : Fin d),
    (w635708 p K r m k (ρ i)).map (w126839 p K d r m i).toLinearMap ≤ w402618 p K d r m k ρ ∧
    (∀ f : MvPolynomial (w667447 r) K,
      w126839 p K d r m i (w199037 p (w049505 r m) K f) = w199037 p (w025609 d r m) K (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : w667447 r → ℝ) (x : ℝ) (Q : v129527 K (w049505 r m)), Q ∈ w271546 p (w049505 r m) K τ x →
      w126839 p K d r m i Q ∈ w271546 p (w025609 d r m) K (fun y => τ y.1) x

def w022056 : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ) (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (w667447 r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (w667447.w136368, i) ^ δ i =
        w368838 K d r h i * Q₁ + X (w667447.w136368, i) ^ G * Q₂ + w058155 K d r c i * Q₃

def w676097 : Prop :=
  ∀ (K : Type) [Field K] (d r w103971 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ),
    w249105 K d r w103971 E h δ d = ∏ i, X (w667447.w136368, i) ^ w743224 d w103971 E δ i

end w439130.w000119.w851393
