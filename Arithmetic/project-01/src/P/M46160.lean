module
public import P.M98386

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

def w792518 : Prop := w633485 → w867010 → w022056 →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → w336478 d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : w541013 p (w080701.w702044 p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (w080701.w702044 p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) → ∀ j < d,
    w199037 p (w025609 d r m) _ (w249105 (w080701.w702044 p) d r (w701306 q s l m) (w318563 d q s l m κ) h δ (j + 1)) ∈
      (Submodule.span (w080701.w702044 p)
          {(∏ i, w199037 p (w025609 d r m) (w080701.w702044 p) (X (w667447.w136368, i))) ^ w318563 d q s l m κ (j + 1)} ⊔
        w402618 p (w080701.w702044 p) d r m k (L.v064536 r (w182598 q m)) ⊔
        Submodule.span (w080701.w702044 p)
          {w199037 p (w025609 d r m) _ (w249105 (w080701.w702044 p) d r (w701306 q s l m) (w318563 d q s l m κ) h δ j)}) *
      w271546 p (w025609 d r m) _ 1 ((w336478 d q r s l m κ / 2 : ℕ) : ℝ)

def w052101 : Prop :=
  ∀ (q s l m κ d r : ℕ), 1 ≤ d → 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ), (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) →
    ∀ τ : w667447 r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
      w199037 p (w025609 d r m) K (w249105 K d r (w701306 q s l m) (w318563 d q s l m κ) h δ j) ∈
              w271546 p (w025609 d r m) K 1 (w336478 d q r s l m κ : ℝ) ∧
        w199037 p (w025609 d r m) K (w249105 K d r (w701306 q s l m) (w318563 d q s l m κ) h δ j) ∈
          w271546 p (w025609 d r m) K (fun x => τ x.1) (w911179 d q r s l m κ τ j)

end w439130.w000119.w851393
