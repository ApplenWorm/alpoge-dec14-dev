module
public import P.M43982
public import P.M98386
public import P.M67643

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

def w153624 (q r s l m κ : ℕ) : ℕ := w336478 1 q r s l m κ / 16

def w673526 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r K' : ℕ) {q : ℕ} (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) : Fin 5 → MvPolynomial (w667447 r) (WittVector p K) :=
  v748800 (WittVector p K) r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def w109747 : Prop := w434807 → w685179 → w068351 → w089098 → w378666 → w662309 →
  v124726 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → w336478 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : v129527 K (w158898 2 (m + 1))) (N₀ : ℕ),
    P ∈ w922033 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (w724118 p (w158898 2 (m + 1))) N₀ →
    ∃ w300491 : v129527 K (w049505 r m),
      w569591 p K r m w667447.w136368 ^ w701306 q s l m * ev K _ (w454515 p K r m) P -
          w569591 p K r m w667447.beta ^ w507319 r s l m * w300491 ∈
        w635708 p K r m k (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M) *
          w271546 p (w049505 r m) K 1 (w153624 q r s l m κ : ℝ) ∧
      w300491 ∈ w271546 p (w049505 r m) K 1 (w153624 q r s l m κ : ℝ) ∧
      ∀ τ : w667447 r → ℝ, (∀ x, 0 ≤ τ x) →
        w300491 ∈ w271546 p (w049505 r m) K τ
          ((w701306 q s l m + v258190 s l m) * w191924 q r τ - w507319 r s l m * τ w667447.beta)

def w456977 : Prop := w434807 → w685179 → w068351 → w089098 → w641451 → v124726 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → w336478 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : v129527 K (w158898 2 (m + 1))) (N₀ : ℕ),
    P ∈ w922033 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (w724118 p (w158898 2 (m + 1))) N₀ →
    ev K _ (w454515 p K r m) P ∈
      (Submodule.span K {w199037 p (w049505 r m) K (w314870 K r) ^ w798814 s l m} ⊔
          w635708 p K r m k (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M)) *
        w271546 p (w049505 r m) K 1 (w153624 q r s l m κ : ℝ)

def w372347 : Prop := w204510 → w109747 → w456977 → w633485 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → w336478 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    w199037 p _ K h ∈ w895243 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (w300491 A : Fin n → v129527 K (w049505 r m)),
      w569591 p K r m w667447.w136368 ^ w701306 q s l m *
            w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] h) -
          ∑ j, w569591 p K r m w667447.beta ^ w507319 r s l m * w300491 j * A j ∈
        w635708 p K r m k (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M) *
          w271546 p (w049505 r m) K 1 (2 * w153624 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ w271546 p (w049505 r m) K 1 κ ∧ w300491 j ∈ w271546 p (w049505 r m) K 1 (2 * w153624 q r s l m κ : ℝ) ∧
        (∀ τ : w667447 r → ℝ, (∀ x, 0 ≤ τ x) →
          w300491 j ∈ w271546 p (w049505 r m) K τ
            ((w701306 q s l m + v258190 s l m) * w191924 q r τ - w507319 r s l m * τ w667447.beta)) ∧
        w300491 j ∈ (Submodule.span K {w569591 p K r m w667447.lead ^ w798814 s l m} ⊔
            w635708 p K r m k (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M)) *
          w271546 p (w049505 r m) K 1 (2 * w153624 q r s l m κ : ℝ)

def w996287 : Prop := w372347 → w204510 → w109747 → w456977 → w633485 → w867010 →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → w336478 d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : w541013 p (w080701.w702044 p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (w080701.w702044 p)) (δ : Fin d → ℕ),
    (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ ∧
      w199037 p _ (w080701.w702044 p) (h i) ∈
        w895243 p (w080701.w702044 p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s (δ i)) →
    ∀ τ : w667447 r → ℝ, (∀ x, 0 ≤ τ x) →
    w199037 p (w025609 d r m) _ (w249105 (w080701.w702044 p) d r (w701306 q s l m) (w318563 d q s l m κ) h δ 0) ∈
      (w839517 p (w080701.w702044 p) d r m k (L.v064536 r (w182598 q m)) τ (w911179 d q r s l m κ τ)
          (w318563 d q s l m κ) 1 ⊔
        w402618 p (w080701.w702044 p) d r m k (L.v064536 r (w182598 q m))) *
      w271546 p (w025609 d r m) _ 1 ((w336478 d q r s l m κ / 2 : ℕ) : ℝ)

end w439130.w000119.w851393
