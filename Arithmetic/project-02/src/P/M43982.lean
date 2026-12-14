module
public import P.M90914

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

def w724118 (p : ℕ) {ι : Type} (dep : ι → ℕ) : v973332 dep → ℕ := fun v => p ^ v.1.2

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def w151515 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (v129527 K (w049505 r m)) :=
  eval₂ (WittVector.map (C : K →+* v129527 K (w049505 r m))) (w454515 p K r m) G

def w207692 {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (v129527 K (w049505 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (w317477 p (w049505 r m) K w667447.v198511 - WittVector.map C (θ w) * w317477 p (w049505 r m) K w667447.w136368)

end

def w293803 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : v129527 K (w158898 2 (m + 1))) (x e : w300491 p (Fin 2) S) : S :=
  ∑ I ∈ (w073250 p (w158898 2 (m + 1)) K P).support.filter (fun I => v957260 p 1 I < 1),
    ev K (w158898 2 (m + 1)) x (D p K I P) * ev K (w158898 2 (m + 1)) e (monomial I 1)

def w204510 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ) (l T s : ℝ)
    (P : v129527 K (w158898 2 (m + 1))) (N : ℕ), P ∈ w922033 p K m θ R l T s →
    weightedHomogeneousComponent (w724118 p (w158898 2 (m + 1))) N P ∈ w922033 p K m θ R l T s

def w473662 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S] [Algebra K S]
    (x : w300491 p ι S) (c : S) (N : ℕ) (P : v129527 K dep), P.IsWeightedHomogeneous (w724118 p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def w434807 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (v129527 K dep)), ∃ w : WittVector p (v129527 K dep),
    WittVector.truncate (m + 1) (y * w) = WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ w271546 p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ w271546 p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : v973332 dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def w685179 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ), (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (v129527 K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ w271546 p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ w271546 p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ w271546 p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ w271546 p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ w271546 p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : v129527 K dep) (lam : ℝ), 0 ≤ lam → c ∈ w271546 p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ w271546 p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* v129527 K dep) c).coeff j ∈ w271546 p dep K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (w317477 p dep K l).coeff j ∈ w271546 p dep K ω (ω l * p ^ j / p ^ m)

def w538738 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : w300491 p (Fin n) (v129527 K dep)) (Λ D' : ℝ) (Q : v129527 K (w158898 n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ w271546 p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ w271546 p _ K 1 D' →
    ev K (w158898 n (m + 1)) x Q ∈ w271546 p dep K ω (Λ * D')

def w094525 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : v129527 K (w158898 2 (m + 1))) (I : v174850 (w158898 2 (m + 1))) (y : w667447 r) (L U : WittVector p (v129527 K (w049505 r m)))
    (N : ℕ), P ∈ w579027 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * v957260 p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : v973332 (w049505 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : v973332 (w049505 r m)) ∉ (U.coeff j).vars) →
    ∃ R : v129527 K (w049505 r m),
      ev K (w158898 2 (m + 1)) ![L, WittVector.map C θ * L + w317477 p (w049505 r m) K y ^ e * U] (D p K I P) =
        w569591 p K r m y ^ N * R

def w662309 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : w667447 r) (N : ℕ) (Q R : v129527 K (w049505 r m))
    (ω : w667447 r → ℝ) (γ : ℝ), Q = w569591 p K r m y ^ N * R → Q ∈ w271546 p (w049505 r m) K ω γ →
    R ∈ w271546 p (w049505 r m) K ω (γ - N * ω y)

def w641451 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → w667447 r) (N : Fin n → ℕ)
    (Q : v129527 K (w049505 r m)), Function.Injective y → (∀ j, ∃ R, Q = w569591 p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, w569591 p K r m (y j) ^ N j) * R

def w453764 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : v129527 K (w158898 2 (m + 1))) (x : w300491 p (Fin 2) (v129527 K (w049505 r m)))
    (w : WittVector p (v129527 K (w049505 r m))) (D' Λ Γ : ℝ),
    P ∈ w271546 p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ w271546 p (w049505 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ w271546 p (w049505 r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w]) P -
        w293803 p K m P x ![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] ∈
      w635708 p K r m k ρ * w271546 p (w049505 r m) K 1 ((Λ + Γ) * D')

def w787366 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (v129527 K (w049505 r m))),
    WittVector.truncate (m + 1) (w207692 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          w317477 p (w049505 r m) K w667447.v198511) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            w317477 p (w049505 r m) K w667447.w136368) +
          w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def w068351 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) (j₀ : Fin 5) (c' : WittVector p K)
    (Y w : WittVector p (v129527 K (w049505 r m))) (P : v129527 K (w158898 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (w207692 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    w151515 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) = WittVector.map C c' * w479220 p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (w724118 p (w158898 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        w317477 p (w049505 r m) K w667447.w136368).coeff j ∈ w271546 p (w049505 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        w317477 p (w049505 r m) K w667447.w136368) + Y * w).coeff j ∈ w271546 p (w049505 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ w271546 p (w049505 r m) K 1 (Γ * p ^ j / p ^ m)) →
    (w207692 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (w454515 p K r m) P -
        ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          w293803 p K m P
            ![WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                w317477 p (w049505 r m) K w667447.w136368,
              WittVector.map C (θ v) * (WittVector.teichmuller p ((w207692 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                w317477 p (w049505 r m) K w667447.w136368) + Y * w]
            ![0, WittVector.map C c' * w479220 p K r m ρ j₀ * w] ∈
      w635708 p K r m k ρ * w271546 p (w049505 r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def w089098 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : v129527 K (w158898 2 (m + 1))) (y : w667447 r) (L U : WittVector p (v129527 K (w049505 r m)))
    (E' : w300491 p (Fin 2) (v129527 K (w049505 r m))) (N : ℕ), P ∈ w579027 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : v973332 (w049505 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : v973332 (w049505 r m)) ∉ (U.coeff j).vars) →
    ∃ R, w293803 p K m P ![L, WittVector.map C θ * L + w317477 p (w049505 r m) K y ^ e * U] E' = w569591 p K r m y ^ N * R

def w378666 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : v129527 K (w158898 2 (m + 1))) (x e : w300491 p (Fin 2) (v129527 K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ w271546 p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ w271546 p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ w271546 p _ K 1 D' → w293803 p K m P x e ∈ w271546 p dep K ω (Λ * D')

end w439130.w000119.w851393
