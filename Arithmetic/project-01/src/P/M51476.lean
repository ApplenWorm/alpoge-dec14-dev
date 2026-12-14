module
public import P.M91794
public import P.M51620

@[expose] public section

namespace w387988.w167031

open w351061 MvPolynomial Module

def w162147 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] K),
    w937727 ⊥ ψ → ∃ w107538 : Basis (Fin 2) K (Derivation ℚ K K),
      ∀ a b, w107538 a (ψ (X b)) = if a = b then 1 else 0

def w665617 : Prop :=
  w251319 → w162377 → w270866 →
    w162147

def w671987 : Prop :=
  ∀ (Q : Pair) (q : ℕ) (l : Fin q → Fin (Q.M + 1) → ℤ),
    (∀ j, Q.g j = ∏ i, ∑ k, C (l i k) * X k) → (∀ i, ∑ k, (l i k : Q.K) * Q.x k ≠ 0) →
    ∀ u : Fin Q.n → Fin q × Fin q, Q.w248041 1 0 (Q.w965591 fun a =>
      (∑ k, (l (u a).1 k : Q.K) * Q.x k) / ∑ k, (l (u a).2 k : Q.K) * Q.x k)

def w097573 : Prop :=
  ∀ (Q : Pair) (q : ℕ) (l : Fin q → Fin (Q.M + 1) → ℤ) (y : Fin (Q.M + 1) → ℤ),
    (∀ j, Q.g j = ∏ i, ∑ k, C (l i k) * X k) → Nonempty (Fin Q.r) → y 0 ≠ 0 →
    Finset.univ.gcd y = 1 → (∀ i, ∑ k, l i k * y k ≠ 0) →
    Q.w372658 (fun k => (y k : ℚ) / y 0) ≤ Real.log (w856042 (∏ i, ∑ k, l i k * y k).natAbs)

def w910164 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s t : K) (w107538 : Basis (Fin 2) K (Derivation ℚ K K)),
    (∀ a, w107538 a s = if a = 0 then 1 else 0) → (∀ a, w107538 a t = if a = 1 then 1 else 0) →
    ∀ a b c : Fin 3 → ℤ, (a 0 + a 1 * s + a 2 * t : K) ≠ 0 → (b 0 + b 1 * s + b 2 * t : K) ≠ 0 →
      (c 0 + c 1 * s + c 2 * t : K) ≠ 0 →
      w544777 w107538 ![(b 0 + b 1 * s + b 2 * t : K) / (a 0 + a 1 * s + a 2 * t),
          (c 0 + c 1 * s + c 2 * t : K) / (a 0 + a 1 * s + a 2 * t)] id =
        ((Matrix.of ![a, b, c]).det : K) /
          ((a 0 + a 1 * s + a 2 * t) * (b 0 + b 1 * s + b 2 * t) * (c 0 + c 1 * s + c 2 * t))

def v154141 : Prop :=
  ∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 → ∃ (H : MvPolynomial (Fin 3) ℤ) (e : ℕ), H ≠ 0 ∧
    H.IsHomogeneous e ∧ ∀ x : Fin 3 → ℤ, x 0 ≠ 0 → eval x H ≠ 0 →
      eval ![(x 1 : ℚ) / x 0, (x 2 : ℚ) / x 0] G ≠ 0

def w417497 : Prop :=
  w175491 → w270866 → w600794 → w162147 →
    w671987 → w097573 → w910164 → v154141 →
    w552837.w847550 → w552837.w819543

end w387988.w167031
