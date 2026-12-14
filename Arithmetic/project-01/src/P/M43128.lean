import P.M29530
import P.M06533

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888
open w439130.w000119 (w922033 w895243 w701306 w507319 w798814 w182598 v258190 w336478)
open w439130.w000119.w851393 (w434807 w685179 w378666 w204510 w724118 w153624)
open w439130.w000119 (v124726)
open w357961.w560388.w574028 (ex)

def w314870 (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (w667447 r) K := ∏ j, X (w667447.v804236 j) ^ (ex r j - 1)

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
          w271546 p (w049505 r m) K 1 (4 * w153624 q r s l m κ : ℝ)

end w439130.w906888.w042895.w851393
