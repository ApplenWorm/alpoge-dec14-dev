import P.M09725
import P.M10167
import P.M08980
import P.M14841

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888

abbrev w667447 (r : ℕ) : Type := w966525 r

namespace w667447
variable {r : ℕ}
abbrev w136368 : w667447 r := .inl 0
abbrev v198511 : w667447 r := .inl 1
abbrev beta : w667447 r := .inl 2
abbrev v537254 : w667447 r := .inl 3
abbrev zeta : w667447 r := .inl 4
abbrev v258472 : w667447 r := .inl 5
abbrev w433116 : w667447 r := .inl 6
abbrev lead : w667447 r := .inl 7
abbrev w073645 : w667447 r := .inl 8
abbrev w214677 : w667447 r := .inl 9
abbrev v804236 (j : Fin (r ^ 2 + 1)) : w667447 r := .inr j
end w667447

abbrev w049505 (r m : ℕ) : w667447 r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def w479220 (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) :
    w300491 p (Fin 5) (v129527 K (w049505 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* v129527 K (w049505 r m))) (w317477 p (w049505 r m) K) (ρ j)

def w635708 (k : ℕ) (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) :
    Submodule K (v129527 K (w049505 r m)) :=
  w783971 p K (m + 1) k (w479220 p K r m ρ)

def w569591 (y : w667447 r) : v129527 K (w049505 r m) := w199037 p (w049505 r m) K (X y)

def w454515 : w300491 p (Fin 2) (v129527 K (w049505 r m)) :=
  ![w317477 p (w049505 r m) K w667447.w136368, w317477 p (w049505 r m) K w667447.v198511]

def w673526 (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (w667447 r) (WittVector p K) :=
  w597723 r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def w151515 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (v129527 K (w049505 r m)) :=
  eval₂ (WittVector.map (C : K →+* v129527 K (w049505 r m))) (w454515 p K r m) G

def w207692 {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (v129527 K (w049505 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (w317477 p (w049505 r m) K w667447.v198511 - WittVector.map C (θ w) * w317477 p (w049505 r m) K w667447.w136368)

end

def w191924 (q r : ℕ) (τ : w667447 r → ℝ) : ℝ :=
  max (τ w667447.w136368) (max (τ w667447.v198511) ((r * τ w667447.beta + τ w667447.v537254) / q))

end w439130.w906888.w042895.w851393

end

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888
open w439130.w000119 (w579027)
open w439130.w000119.w851393 (w293803 v224228 w724118)

def w094525 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : v129527 K (w158898 2 (m + 1))) (I : v174850 (w158898 2 (m + 1))) (y : w667447 r)
    (L U : WittVector p (v129527 K (w049505 r m)))
    (N : ℕ), P ∈ w579027 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * v957260 p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : v973332 (w049505 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : v973332 (w049505 r m)) ∉ (U.coeff j).vars) →
    ∃ R : v129527 K (w049505 r m),
      ev K (w158898 2 (m + 1)) ![L, WittVector.map C θ * L + w317477 p (w049505 r m) K y ^ e * U]
          (D p K I P) =
        w569591 p K r m y ^ N * R

def w662309 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : w667447 r) (N : ℕ)
      (Q R : v129527 K (w049505 r m))
    (ω : w667447 r → ℝ) (γ : ℝ), Q = w569591 p K r m y ^ N * R → Q ∈ w271546 p (w049505 r m) K ω γ →
    R ∈ w271546 p (w049505 r m) K ω (γ - N * ω y)

def w641451 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → w667447 r) (N : Fin n → ℕ)
    (Q : v129527 K (w049505 r m)), Function.Injective y → (∀ j, ∃ R, Q = w569591 p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, w569591 p K r m (y j) ^ N j) * R

def w453764 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ)
      (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : v129527 K (w158898 2 (m + 1)))
    (x : w300491 p (Fin 2) (v129527 K (w049505 r m)))
    (w : WittVector p (v129527 K (w049505 r m))) (D' Λ Γ : ℝ),
    P ∈ w271546 p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ w271546 p (w049505 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ w271546 p (w049505 r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w]) P -
        w293803 p K m P x ![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] ∈
      w635708 p K r m k ρ * w271546 p (w049505 r m) K 1 ((Λ + Γ) * D')

def w787366 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (v129527 K (w049505 r m))),
    WittVector.truncate (m + 1) (w207692 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          w317477 p (w049505 r m) K w667447.v198511) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p
            ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            w317477 p (w049505 r m) K w667447.w136368) +
          w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def w068351 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) (j₀ : Fin 5)
    (c' : WittVector p K)
    (Y w : WittVector p (v129527 K (w049505 r m))) (P : v129527 K (w158898 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (w207692 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p
          ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
        WittVector.map C c' * w479220 p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (w724118 p (w158898 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤
        Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        w317477 p (w049505 r m) K w667447.w136368).coeff j ∈ w271546 p (w049505 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p
        ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        w317477 p (w049505 r m) K w667447.w136368) + Y * w).coeff j ∈ w271546 p (w049505 r m) K 1
                (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ w271546 p (w049505 r m) K 1 (Γ * p ^ j / p ^ m)) →
    (w207692 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (w454515 p K r m) P -
        ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          w293803 p K m P
            ![WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                w317477 p (w049505 r m) K w667447.w136368,
              WittVector.map C (θ v) * (WittVector.teichmuller p
                  ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                w317477 p (w049505 r m) K w667447.w136368) + Y * w]
            ![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] ∈
      w635708 p K r m k ρ * w271546 p (w049505 r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def w089098 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : v129527 K (w158898 2 (m + 1))) (y : w667447 r) (L U : WittVector p (v129527 K (w049505 r m)))
    (E' : w300491 p (Fin 2) (v129527 K (w049505 r m))) (N : ℕ), P ∈ w579027 p K m θ e g → (N : ℝ) ≤
        g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : v973332 (w049505 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : v973332 (w049505 r m)) ∉ (U.coeff j).vars) →
    ∃ R, w293803 p K m P ![L, WittVector.map C θ * L + w317477 p (w049505 r m) K y ^ e * U] E' =
        w569591 p K r m y ^ N * R

def w633485 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    w199037 p (w049505 r m) K (map (v224228 p K m) (ρ j)) ∈ w635708 p K r m k ρ

end w439130.w906888.w042895.w851393

end

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888
open w439130.w000119 (w922033 w895243 w701306 w507319 w798814 w182598 v258190 w336478)
open w439130.w000119.w851393 (w434807 w685179 w378666 w204510 w724118 w153624)
open w439130.w000119 (v124726)
open w357961.w560388.w574028 (ex)

def w314870 (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (w667447 r) K :=
  ∏ j, X (w667447.v804236 j) ^ (ex r j - 1)

def w109747 : Prop := w434807 → w685179 → w068351 → w089098 → w378666 →
    w662309 →
  v124726 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → w336478 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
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

def w456977 : Prop := w434807 → w685179 → w068351 → w089098 → w641451 →
    v124726 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → w336478 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : v129527 K (w158898 2 (m + 1))) (N₀ : ℕ),
    P ∈ w922033 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (w724118 p (w158898 2 (m + 1))) N₀ →
    ev K _ (w454515 p K r m) P ∈
      (Submodule.span K {w199037 p (w049505 r m) K (w314870 K r) ^ w798814 s l m} ⊔
          w635708 p K r m k (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M)) *
        w271546 p (w049505 r m) K 1 (w153624 q r s l m κ : ℝ)

def w372347 : Prop := w204510 → w109747 → w456977 → w633485 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → w336478 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K)
      (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) →
        IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    w199037 p _ K h ∈ w895243 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (w300491 A : Fin n → v129527 K (w049505 r m)),
      w569591 p K r m w667447.w136368 ^ w701306 q s l m *
            w199037 p (w049505 r m) K (aeval ![X w667447.w136368, X w667447.v198511] h) -
          ∑ j, w569591 p K r m w667447.beta ^ w507319 r s l m * w300491 j * A j ∈
        w635708 p K r m k (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M) *
          w271546 p (w049505 r m) K 1 (2 * w153624 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ w271546 p (w049505 r m) K 1 κ ∧
          w300491 j ∈ w271546 p (w049505 r m) K 1 (2 * w153624 q r s l m κ : ℝ) ∧
        (∀ τ : w667447 r → ℝ, (∀ x, 0 ≤ τ x) →
          w300491 j ∈ w271546 p (w049505 r m) K τ
            ((w701306 q s l m + v258190 s l m) * w191924 q r τ - w507319 r s l m * τ
                w667447.beta)) ∧
        w300491 j ∈ (Submodule.span K {w569591 p K r m w667447.lead ^ w798814 s l m} ⊔
            w635708 p K r m k (w673526 p K r (w182598 q m) g₀ θ s₀ n₀ M)) *
          w271546 p (w049505 r m) K 1 (4 * w153624 q r s l m κ : ℝ)

end w439130.w906888.w042895.w851393

end

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888 w439130.w906888.w042895
open w439130.w000119 (w895243 w701306 w182598 w336478 w911179)
open w439130.w000119.w851393 (w204510)

def w763659 (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : v608917 p) (θ : Fin n → v608917 p)
    (s₀ n₀ M : v608917 p)
    (τ : w667447 r → ℝ) : ℕ → Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) (w049505 r m)) :=
  w793878 p (m + 1) k (w597723 r (w182598 q m) (w328949 g₀ θ) s₀ n₀ M) (w771717 r)
      (w752526 q s l m κ) τ
    (w911179 1 q r s l m κ (τ ∘ w599952 r))

def w143476 : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 →
      h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (w667447 r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X w667447.w136368 ^ δ = aeval ![X w667447.w136368, X w667447.v198511] h * Q₁ + X
          w667447.w136368 ^ G * Q₂ +
        (X w667447.w073645 * X w667447.w136368 + X w667447.w214677 * X w667447.v198511 - C c) * Q₃

def w996287 : Prop := w204510 → w109747 → w456977 → w633485 → w372347 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → w336478 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : v608917 p) (θ : Fin q → v608917 p) (s₀ n₀ M : v608917 p),
      IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (w080701.w702044 p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    w199037 p _ (w080701.w702044 p) h ∈ w895243 p (w080701.w702044 p) m θ (r ^ 2) l
            (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : w667447 r → ℝ, (∀ x, 0 ≤ τ x) →
    w199037 p (w049505 r m) (w080701.w702044 p) (X w667447.w136368 ^ w701306 q s l m * aeval
            ![X w667447.w136368, X w667447.v198511] h) ∈
      (w763659 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        w635708 p (w080701.w702044 p) r m k
            (w673526 p (w080701.w702044 p) r (w182598 q m) g₀ θ s₀ n₀ M)) *
      w271546 p (w049505 r m) (w080701.w702044 p) 1 ((w336478 1 q r s l m κ / 2 : ℕ) : ℝ)

def w592909 : Prop := w633485 → w143476 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → w336478 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : v608917 p) (θ : Fin q → v608917 p) (s₀ n₀ M : v608917 p),
      IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (w080701.w702044 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    w199037 p (w049505 r m) (w080701.w702044 p) (X w667447.w136368 ^ (w701306 q s l m + δ)) ∈
      (Submodule.span (w080701.w702044 p) {w199037 p (w049505 r m) (w080701.w702044 p)
          (X w667447.w136368) ^ w752526 q s l m κ 1} ⊔
        w635708 p (w080701.w702044 p) r m k
            (w673526 p (w080701.w702044 p) r (w182598 q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (w080701.w702044 p)
          {w199037 p (w049505 r m) (w080701.w702044 p)
              (X w667447.w136368 ^ w701306 q s l m * aeval ![X w667447.w136368, X w667447.v198511] h)}) *
      w271546 p (w049505 r m) (w080701.w702044 p) 1 ((w336478 1 q r s l m κ / 2 : ℕ) : ℝ)

def w409051 : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      (δ : ℕ), δ ≤ κ →
    ∀ τ : w667447 r → ℝ, (∀ x, 0 ≤ τ x) →
      w199037 p (w049505 r m) K (X w667447.w136368 ^ (w701306 q s l m + δ)) ∈ w271546 p (w049505 r m) K 1
              (w336478 1 q r s l m κ : ℝ) ∧
      w199037 p (w049505 r m) K (X w667447.w136368 ^ (w701306 q s l m + δ)) ∈
        w271546 p (w049505 r m) K τ (w911179 1 q r s l m κ (τ ∘ w599952 r) 1)

end w439130.w906888.w042895.w851393

end

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888 w439130.w906888.w042895
open w439130.w000119 (w701306 w182598 w336478 w318563 w649541 w839360 w911179)
open w439130.w000119.w851393 (w204510)

theorem w354269 (w668883 : w204510) (w705414 : w109747) (w593669 : w456977) (w395051 : w633485)
    (w313416 : w372347) (w736724 : w996287) (w884265 : w143476) (w878374 : w592909)
    (w498103 : w409051) : w399591 := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ (1 + 1) := by
    unfold w318563 w649541; positivity
  have hSB : w336478 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ
          (1 + 1)) := rfl
  have w367731 : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ w318563 1 q s l m κ (1 + 1) := by
      unfold w318563 w649541
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s
        l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, w767044, hhom, hδ, hmem⟩ := hC p (w080701.w702044 p) θ (r ^ 2) hθ w367731 hκ
  refine ⟨w701306 q s l m + δ, ?_⟩
  have w058584 : 2 * (w336478 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := w736724 w668883 w705414 w593669 w395051 w313416 q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs
      hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := w878374 w395051 w884265 q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ w767044 hhom hδ
  obtain ⟨h2, h3⟩ := w498103 q s l m κ r hq hr p (w080701.w702044 p) δ hδ τ hτ
  have key := w439130.A.w287504 (p := p) (K := w080701.w702044 p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (w317477 p (fun _ : w667447 r => m + 1) (w080701.w702044 p))
      (w597723 r (w182598 q m) (w328949 g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := w911179 1 q r s l m κ (τ ∘ w599952 r))
    (U := fun j _ => w199037 p _ _ (X (w771717 r j)) ^ w752526 q s l m κ j)
    (F := fun j => if j = 0 then
      w199037 p (w049505 r m) (w080701.w702044 p)
              (X w667447.w136368 ^ w701306 q s l m * aeval ![X w667447.w136368, X w667447.v198511] h)
      else w199037 p (w049505 r m) (w080701.w702044 p) (X w667447.w136368 ^ (w701306 q s l m + δ)))
    (d := 1) le_rfl w058584 ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨w439130.A.w285398 (by exact_mod_cast hk) h2, h3⟩

end w439130.w906888.w042895.w851393

end
