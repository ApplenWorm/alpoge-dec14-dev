import Mathlib
set_option autoImplicit false

namespace w740347.Y
open MvPolynomial
noncomputable section
structure v974137 (K : Type) [Field K] (M δ β r : ℕ) where
  G : Fin r → MvPolynomial (Fin (M + 1)) K
  F : Fin (M + 1) → MvPolynomial (Fin (M + 1)) K
  w882434 : ∀ i, (G i).IsHomogeneous β
  w169362 : ∀ j, (F j).IsHomogeneous δ
namespace v974137
variable {K : Type} [Field K] {M δ β r r' : ℕ} (f : v974137 K M δ β r)
def w662836 {L : Type} [Field L] [Algebra K L] (x : Fin (M + 1) → L) : Prop := ∀ i, aeval x (f.G i) = 0
def v089970 {L : Type} [Field L] [Algebra K L] (x : Fin (M + 1) → L) : Fin (M + 1) → L := fun j => aeval x (f.F j)
def w929671 (P : MvPolynomial (Fin (M + 1)) (AlgebraicClosure K)) : Prop := ∀ x, f.w662836 x → eval x P = 0
structure w704041 : Prop where
  w403806 : ∀ P Q, f.w929671 (P * Q) → f.w929671 P ∨ f.w929671 Q
  lin : ∀ P, f.w929671 P → P.IsHomogeneous 1 → P = 0
  w831843 : ∀ P Q n (c : Fin n → MvPolynomial (Fin (M + 1)) (AlgebraicClosure K)), ¬ f.w929671 Q → (∀ i, (c i).IsHomogeneous (n - i)) →
    f.w929671 (P ^ n + ∑ i, c i * P ^ i.1 * Q ^ (n - i)) → ∃ L, L.IsHomogeneous 1 ∧ f.w929671 (P - L * Q)
  maps : ∀ x : Fin (M + 1) → AlgebraicClosure K, f.w662836 x → f.w662836 (f.v089970 x) ∧ (f.v089970 x = 0 → x = 0)
def v089376 (u : GL (Fin (M + 1)) K) (g : v974137 K M δ β r') : Prop := ∃ c : AlgebraicClosure K, c ≠ 0 ∧ ∀ x : Fin (M + 1) → AlgebraicClosure K,
  (g.w662836 ((u.1.map (algebraMap K _)).mulVec x) ↔ f.w662836 x) ∧
    (f.w662836 x → g.v089970 ((u.1.map (algebraMap K _)).mulVec x) = c • (u.1.map (algebraMap K _)).mulVec (f.v089970 x))
variable [NumberField K]
def v599583 (x : Fin (M + 1) → K) : ℝ := Filter.atTop.limUnder fun n => Height.logHeight (f.v089970^[n] x) / (δ : ℝ) ^ n
def size : ℝ := Height.logHeight fun o : Option ((Fin r ⊕ Fin (M + 1)) × (Fin (M + 1) → Fin (β + δ + 1))) =>
  o.elim 1 fun p => (Sum.elim f.G f.F p.1).coeff (Finsupp.equivFunOnFinite.symm fun j => p.2 j)
end v974137
def w795810 : Prop := ∀ M δ β r d, 1 ≤ M → 2 ≤ δ → ∃ (c : ℝ) (e : ℕ), 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (f : v974137 K M δ β r),
  f.w704041 → Module.finrank ℚ K ≤ d → ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : v974137 K M δ β r') (H : MvPolynomial (Fin (M + 1)) K), f.v089376 u g ∧
    H.IsHomogeneous e ∧ ¬ f.w929671 (map (algebraMap K _) H) ∧
      ∀ x : Fin (M + 1) → K, x ≠ 0 → f.w662836 x → eval x H ≠ 0 → c * (1 + g.size) ≤ f.v599583 x

end
end w740347.Y
