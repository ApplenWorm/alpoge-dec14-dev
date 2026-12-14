module
public import P.M08333

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Matrix

def w684879 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (μ : K), μ ≠ 0 →
      v818239 (μ • x) = v818239 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin R)
      (w461042 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) (μ : K), μ ≠ 0 →
      lhs L T w254510 w461042 (μ • x) = lhs L T w254510 w461042 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
      0 < w126728 x ∧ 0 ≤ v818239 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (m n : ℕ) (x : Fin n → K) (e : Fin m ↪ Fin n),
      (fun i => x (e i)) ≠ 0 → v818239 (fun i => x (e i)) ≤ v818239 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (h : ℝ), x ≠ 0 →
      (∀ j, IsIntegral ℤ (x j)) → (∀ j, house (x j) ≤ Real.exp h) → v818239 x ≤ h) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (r : Fin R),
      L r ≠ 0 → v818239 (L r) ≤ w819823 (L r) ∧ w819823 (L r) ≤ w224273 L) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)), 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (w285502 T) ∧
      0 ≤ w224273 L ∧ 1 ≤ v674267 L T) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin R)
      (w461042 : FinitePlace K → Fin n → Fin R), v249888 L T w254510 w461042 →
      ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
        (x : Fin n → Fin n → K) (lam : Fin n → ℝ), w226327 (w911996.w539137 L T w254510 w461042) a b x lam →
        (∀ k, 0 < lam k) ∧ Monotone lam)

end w439130.v447140.v804606
