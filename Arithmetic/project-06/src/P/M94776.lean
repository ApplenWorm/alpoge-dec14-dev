import P.M43128
import P.M08980

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888 w439130.w906888.w042895
open w439130.w000119 (w895243 w701306 w182598 w336478 w911179)
open w439130.w000119.w851393 (w204510)

def w763659 (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : v608917 p) (θ : Fin n → v608917 p) (s₀ n₀ M : v608917 p)
    (τ : w667447 r → ℝ) : ℕ → Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) (w049505 r m)) :=
  w793878 p (m + 1) k (w597723 r (w182598 q m) (w328949 g₀ θ) s₀ n₀ M) (w771717 r) (w752526 q s l m κ) τ
    (w911179 1 q r s l m κ (τ ∘ w599952 r))

def w143476 : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 → h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (w667447 r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X w667447.w136368 ^ δ = aeval ![X w667447.w136368, X w667447.v198511] h * Q₁ + X w667447.w136368 ^ G * Q₂ +
        (X w667447.w073645 * X w667447.w136368 + X w667447.w214677 * X w667447.v198511 - C c) * Q₃

def w996287 : Prop := w204510 → w109747 → w456977 → w633485 → w372347 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → w336478 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : v608917 p) (θ : Fin q → v608917 p) (s₀ n₀ M : v608917 p), IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (w080701.w702044 p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    w199037 p _ (w080701.w702044 p) h ∈ w895243 p (w080701.w702044 p) m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : w667447 r → ℝ, (∀ x, 0 ≤ τ x) →
    w199037 p (w049505 r m) (w080701.w702044 p) (X w667447.w136368 ^ w701306 q s l m * aeval ![X w667447.w136368, X w667447.v198511] h) ∈
      (w763659 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        w635708 p (w080701.w702044 p) r m k (w673526 p (w080701.w702044 p) r (w182598 q m) g₀ θ s₀ n₀ M)) *
      w271546 p (w049505 r m) (w080701.w702044 p) 1 ((w336478 1 q r s l m κ / 2 : ℕ) : ℝ)

def w592909 : Prop := w633485 → w143476 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → w336478 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : v608917 p) (θ : Fin q → v608917 p) (s₀ n₀ M : v608917 p), IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (w080701.w702044 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    w199037 p (w049505 r m) (w080701.w702044 p) (X w667447.w136368 ^ (w701306 q s l m + δ)) ∈
      (Submodule.span (w080701.w702044 p) {w199037 p (w049505 r m) (w080701.w702044 p) (X w667447.w136368) ^ w752526 q s l m κ 1} ⊔
        w635708 p (w080701.w702044 p) r m k (w673526 p (w080701.w702044 p) r (w182598 q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (w080701.w702044 p)
          {w199037 p (w049505 r m) (w080701.w702044 p) (X w667447.w136368 ^ w701306 q s l m * aeval ![X w667447.w136368, X w667447.v198511] h)}) *
      w271546 p (w049505 r m) (w080701.w702044 p) 1 ((w336478 1 q r s l m κ / 2 : ℕ) : ℝ)

def w409051 : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (δ : ℕ), δ ≤ κ →
    ∀ τ : w667447 r → ℝ, (∀ x, 0 ≤ τ x) →
      w199037 p (w049505 r m) K (X w667447.w136368 ^ (w701306 q s l m + δ)) ∈ w271546 p (w049505 r m) K 1 (w336478 1 q r s l m κ : ℝ) ∧
      w199037 p (w049505 r m) K (X w667447.w136368 ^ (w701306 q s l m + δ)) ∈
        w271546 p (w049505 r m) K τ (w911179 1 q r s l m κ (τ ∘ w599952 r) 1)

end w439130.w906888.w042895.w851393
