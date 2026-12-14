import P.M60969
import P.M44987
import P.M47699

section

noncomputable section
namespace w439130.w385435
open Module MvPolynomial Filter Height Real
open w439130.V (v294081)
open w439130.V.w564828 (w946322 w440787 w188345)

abbrev w877358 : Type := Option Nat.Primes

structure w816080 : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : w946322 U J fun _ => ℚ

def w816080.v251885 (𝒮 : w816080) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ))
    (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i

def w816080.v843634 (𝒮 : w816080) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ)
    (w : w877358) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (w440787 w (𝒮.𝔸.val i (g a)))

structure System extends w816080 where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  w050415 : ∀ j x, tow816080.v251885 (P (j + 1)) x → tow816080.v251885 (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, tow816080.v251885 (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  w223354 : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  w891976 : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)

namespace System
variable (𝒯 : System)
end System

end w439130.w385435

end

end

section

noncomputable section
namespace w439130.w385435
open Module Real NumberField Matrix w351061
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ :=
  v.elim (fun v => v a ^ v.mult) fun w => w a

structure v100803 (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  w783438 : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace v100803
variable (g : v100803 K n)
end v100803

end w439130.w385435

end

end
