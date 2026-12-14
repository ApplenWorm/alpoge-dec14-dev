import Mathlib
import P.M29524

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848

open Metric Polynomial w099071 w099071.H

noncomputable section

def w036667 (z : ℂ) : Prop := 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖
def w492572 : Prop :=
  (∀ z : ℂ, 2 ≤ z.im → 2 * Real.pi * z.im - 10 ≤ Real.log ‖w478872 z‖) ∧
  (∀ z : ℂ, 2 ≤ z.im → ‖w478872 z‖ ≤ ‖deriv w478872 z‖) ∧
  (∀ z ∈ v017302, w478872 z ≠ 0 → w478872 z ≠ 1728 → deriv w478872 z ≠ 0) ∧
  (∀ x : ℂ, ∃ z, w036667 z ∧ w478872 z = x) ∧
  (∀ z ∈ v017302, w849597 z ≠ 0) ∧ DifferentiableOn ℂ w849597 v017302 ∧ ∀ z ∈ v017302, ∀ e : ℤ, w849597 (z + e) = w849597 z
def w799124 (G : ℂ[X][X]) (S : Finset ℂ) : Prop :=
  ∀ t, t ∉ S → (∀ l, G.coeff l ≠ 0 → (G.coeff l).eval t ≠ 0) ∧ evalEval t 0 G ≠ 0 ∧
    evalEval t 1728 G ≠ 0 ∧ ∀ y, evalEval t y G = 0 → evalEval t y (derivative G) ≠ 0
def w280127 {n : ℕ} (i k : Fin n) (G : ℂ[X][X]) : MvPolynomial (Fin n) ℂ :=
  G.eval₂ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)).toRingHom (MvPolynomial.X k)
def w352017 : Prop :=
  ∀ (n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i k : Fin n), p.IsPrime → w047238 δ p → i ≠ k →
    (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) →
      ∃ (G : ℂ[X][X]) (S : Finset ℂ), w294470 δ G ∧ w280127 i k G ∈ p ∧ S.card ≤ 5 * (δ + 1) ^ 2 ∧
        w799124 G S ∧ ∀ t : ℂ, G.map (evalRingHom t) ≠ 0
def w926680 : Prop :=
  ∀ (Ω : Set ℂ) (Z : ℂ → ℂ → Prop), IsOpen Ω → Convex ℝ Ω →
    (∀ a ∈ Ω, ∃ r > 0, ball a r ⊆ Ω ∧ ∀ u ∈ ball a r, ∀ v, Z u v →
      ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball a r) ∧ s u = v ∧ ∀ w ∈ ball a r, Z w (s w)) →
    (∀ (O : Set ℂ) (s s' : ℂ → ℂ), IsOpen O → IsPreconnected O → O ⊆ Ω →
      DifferentiableOn ℂ s O → DifferentiableOn ℂ s' O → (∀ w ∈ O, Z w (s w)) →
      (∀ w ∈ O, Z w (s' w)) → (∃ u ∈ O, s u = s' u) → ∀ w ∈ O, s w = s' w) →
    ∀ u ∈ Ω, ∀ v, Z u v → ∃ s : ℂ → ℂ, DifferentiableOn ℂ s Ω ∧ s u = v ∧ ∀ w ∈ Ω, Z w (s w)
def w694160 : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (w193074 : ℂ → ℂ) (Ω : Set ℂ) (β β' : ℂ → ℂ), w799124 G S → IsOpen Ω →
    IsPreconnected Ω → DifferentiableOn ℂ w193074 Ω → (∀ u ∈ Ω, w193074 u ∉ S) → w336047 G w193074 Ω β →
    w336047 G w193074 Ω β' →
      ((∃ u ∈ Ω, β u = β' u) → ∀ u ∈ Ω, β u = β' u) ∧
      ((∃ u ∈ Ω, w478872 (β u) = w478872 (β' u)) →
        ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ u ∈ Ω, β' u = w091073 γ (β u))
def w397818 : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (w193074 : ℂ → ℂ) (Ω : Set ℂ), w799124 G S → IsOpen Ω → Convex ℝ Ω →
    DifferentiableOn ℂ w193074 Ω → (∀ u ∈ Ω, w193074 u ∉ S) → ∀ u ∈ Ω, ∀ z ∈ v017302,
      evalEval (w193074 u) (w478872 z) G = 0 → ∃ β, w336047 G w193074 Ω β ∧ β u = z
def w632733 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i : Fin n) (G : Fin n → ℂ[X][X]) (Ω : Set ℂ)
    (x : ℂ → Fin n → ℂ) (u₀ : ℂ), p.IsPrime → (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ k, k ≠ i → w280127 i k (G k) ∈ p) → IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k, k ≠ i → ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ≠ i → evalEval (x u₀ i) (x u₀ k) (derivative (G k)) ≠ 0) → x u₀ ∈ w687955 p →
      ∀ u ∈ Ω, x u ∈ w687955 p
def w504643 : Prop :=
  (∀ (β : ℂ → ℂ) (c : ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ β (ball c R) →
    (∀ u ∈ ball c R, β u ∈ v017302) → ‖deriv β c‖ ≤ 2 * (β c).im / R ∧
      ∀ u, ‖u - c‖ ≤ R / 2 → ‖β u - β c‖ ≤ 4 * (‖u - c‖ / R) * (β c).im) ∧
  (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ), w036667 z → ‖w091073 γ z - z‖ ≤ z.im / 100 →
    ∃ e : ℤ, ∀ w ∈ v017302, w091073 (γ ^ 12) w = w + e) ∧
  ∀ (m : ℕ) (s u₀ : ℂ), 1 ≤ m → ∃ L : ℂ → ℂ,
    DifferentiableOn ℂ L (ball (s + w221971 (m * u₀)) (‖w221971 (m * u₀)‖ / 2)) ∧
    (∀ t ∈ ball (s + w221971 (m * u₀)) (‖w221971 (m * u₀)‖ / 2), s + w221971 (m * L t) = t ∧
      ‖L t - u₀‖ ≤ ‖t - (s + w221971 (m * u₀))‖ / ‖w221971 (m * u₀)‖ / (4 * m)) ∧
    ∀ u, ‖u - u₀‖ ≤ 1 / (64 * m) → L (s + w221971 (m * u)) = u ∧
      ‖w221971 (m * u) - w221971 (m * u₀)‖ ≤ ‖w221971 (m * u₀)‖ / 4
def w243362 (M : ℕ) (z : ℂ) : Prop := 1 / 2 ≤ z.im ∧ |z.re| ≤ T 3 M
def w701603 : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (c : ℂ) (ρ : ℝ) (β : ℂ → ℂ), w524132 M → w294470 M G → w799124 G S →
    0 < ρ → (∀ t ∈ ball c ρ, t ∉ S) → w336047 G id (ball c ρ) β →
    (∃ t ∈ ball c (ρ / T 3 M), w036667 (β t)) → ∀ t ∈ ball c (ρ / T 3 M), w243362 M (β t)
def w477691 (M : ℕ) (s : ℂ) (u : ℂ) : ℂ := s + w221971 (((12 * M.factorial : ℕ) : ℂ) * u)
def w020670 : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ), w524132 M → w294470 M G → w799124 G S →
    (∀ u ∈ v568754 a b, w477691 M s u ∉ S) → w336047 G (w477691 M s) (v568754 a b) β →
    (∃ u ∈ w262278 a b 100, w036667 (β u)) → ∃ e : ℤ, ∀ u ∈ v568754 a b, β (u + 1) = β u + e
def w552525 : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ) (e : ℤ), w524132 M → w294470 M G →
    w799124 G S → (∀ u ∈ v568754 a b, w477691 M s u ∉ S) → w336047 G (w477691 M s) (v568754 a b) β →
    (∀ u ∈ v568754 a b, β (u + 1) = β u + e) → (∃ u ∈ w262278 a b ((M : ℝ) ^ 4), w036667 (β u)) →
      ∀ u ∈ w262278 a b ((M : ℝ) ^ 4), w243362 M (β u)
def w447439 : Prop :=
  ∀ (M : ℕ) (S w421579 : Finset ℂ), w524132 M → S.Nonempty → S.card ≤ M → (∀ t ∈ w421579, t ∉ S) →
    ∃ (D : Finset (ℂ × ℝ)) (A : Finset (ℂ × ℝ × ℝ)), D.card ≤ M ^ 7 ∧ A.card ≤ M ^ 7 ∧
      (∀ d ∈ D, 0 < d.2 ∧ ∀ t ∈ ball d.1 d.2, t ∉ S) ∧
      (∀ a ∈ A, 0 < a.2.1 ∧ ∀ t, a.2.1 < ‖t - a.1‖ → ‖t - a.1‖ < a.2.2 → t ∉ S) ∧
      ∀ t ∈ w421579, (∃ d ∈ D, t ∈ ball d.1 (d.2 / M)) ∨
        ∃ a ∈ A, a.2.1 * Real.exp M ≤ ‖t - a.1‖ ∧ ‖t - a.1‖ * Real.exp M ≤ a.2.2
def w069274 (M : ℕ) {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  ∀ (M' : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
    (Q : ∀ a, J a → MvPolynomial S₀ ℂ) (r η : ℝ), M ≤ M' → Fintype.card ι ≤ M' →
    (∀ a, Fintype.card (J a) ≤ M') → (∀ a α s, (Q a α).degreeOf s ≤ M') → (∀ a, ∃ α, Q a α ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      w310941 (fun a u α => MvPolynomial.eval (fun s : S₀ => β u s) (Q a α)) r η U
        (T 22 M' * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)
def w702359 {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ Q : MvPolynomial S₀ ℂ, Q ≠ 0 → ∃ u ∈ Ω, MvPolynomial.eval (fun s : S₀ => β u s) Q ≠ 0
def w640330 : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (c : ℂ) (ρ : ℝ),
    w524132 M → S₀.card ≤ 4 → 0 < ρ → (∀ k ∈ S₀, w294470 M (G k)) →
    (∀ k ∈ S₀, w336047 (G k) id (ball c ρ) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ ball c ρ, w478872 (β u k) ≠ 0 ∧ w478872 (β u k) ≠ 1728) → w702359 S₀ β (ball c ρ) →
      w069274 M S₀ β (ball c (ρ / 16))
def w145899 : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (s : ℂ) (a b : ℝ)
    (e : Fin n → ℤ), w524132 M → S₀.card ≤ 4 → (∀ k ∈ S₀, w294470 M (G k)) →
    (∀ k ∈ S₀, w336047 (G k) (w477691 M s) (v568754 a b) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ v568754 a b, β (u + 1) k = β u k + e k) →
    (∀ k ∈ S₀, ∀ u ∈ v568754 a b, w478872 (β u k) ≠ 0 ∧ w478872 (β u k) ≠ 1728) → w702359 S₀ β (v568754 a b) →
      w069274 M S₀ β (w262278 a b 2)
def w759631 : Prop :=
  ∀ (n : ℕ) (C : w569116 n) (S₀ : Finset (Fin n)) (Ω : Set ℂ) (β : ℂ → Fin n → ℂ) (i : Fin n),
    (∀ P : w558414 n, Over P C → Indep P S₀) → IsOpen Ω → IsPreconnected Ω →
    (∀ k, DifferentiableOn ℂ (fun u => β u k) Ω) → (∀ u ∈ Ω, ∀ k, β u k ∈ v017302) →
    (∀ u ∈ Ω, w289926 (β u) ∈ C.V) → (∀ k, k ∉ C.S → ∃ w, ∀ u ∈ Ω, β u k = w) →
    (∃ u ∈ Ω, ∃ u' ∈ Ω, w478872 (β u i) ≠ w478872 (β u' i)) → w702359 S₀ β Ω
structure v827334 (M : ℕ) {n : ℕ} (C : w569116 n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) :
    Prop where
  mem : i ∈ C.S
  w452882 : G i = X - Polynomial.C X
  w844023 : ∀ k ∈ C.S, w294470 M (G k)
  reg : ∀ k ∈ C.S, w799124 (G k) S
  zero : ∀ k ∈ C.S, ∀ x ∈ C.V, evalEval (x i) (x k) (G k) = 0
  fib : ∀ k ∈ C.S, ∀ t : ℂ, (G k).map (evalRingHom t) ≠ 0
  ne : S.Nonempty
  card : S.card ≤ M ^ 4
  w626259 : ∀ (Ω : Set ℂ) (x : ℂ → Fin n → ℂ) (u₀ : ℂ), IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k ∈ C.S, ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ∉ C.S → ∀ u ∈ Ω, x u k = C.c k) → x u₀ i ∉ S → x u₀ ∈ C.V → ∀ u ∈ Ω, x u ∈ C.V
def w500687 : Prop :=
  ∀ (M n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (C : w569116 n) (i : Fin n), w524132 M → n ≤ M →
    δ ≤ M → p.IsPrime → w047238 δ p → C.V = w687955 p →
    (∀ k, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) → i ∈ C.S →
      ∃ G S, v827334 M C i G S
def w345395 : Prop :=
  ∀ (M n : ℕ) (C : w569116 n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (w193074 : ℂ → ℂ)
    (Ω U : Set ℂ), w524132 M → n ≤ M → v827334 M C i G S → IsOpen Ω → Convex ℝ Ω → U ⊆ Ω →
    DifferentiableOn ℂ w193074 Ω → (∀ u ∈ Ω, w193074 u ∉ S) →
      ∃ w053045 : Finset (ℂ → Fin n → ℂ), w053045.card ≤ M ^ M ∧
        (∀ β ∈ w053045, (∀ k ∈ C.S, w336047 (G k) w193074 Ω (fun u => β u k)) ∧
          (∀ k, k ∉ C.S → ∃ w, ∀ u, β u k = w) ∧ (∀ u ∈ Ω, w289926 (β u) ∈ C.V) ∧
          ∃ u ∈ U, ∀ k, w036667 (β u k)) ∧
        ∀ x ∈ C.V, ∀ u ∈ U, x i = w193074 u → ∃ β ∈ w053045, x = w289926 (β u)
def w157485 (M : ℕ) {n : ℕ} (S S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  (∀ u ∈ U, ∀ k, w243362 M (β u k)) ∧ (∀ k, k ∉ S → ∃ w, ∀ u ∈ U, β u k = w) ∧ w069274 M S₀ β U
def w858929 : Prop :=
  ∀ (M n : ℕ) (C : w569116 n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (S₀ : Finset (Fin n))
    (w421579 : Finset (Fin n → ℂ)), w524132 M → n ≤ M → v827334 M C i G S → S₀ ⊆ C.S → S₀.card ≤ 4 →
    (∀ P : w558414 n, Over P C → Indep P S₀) → (∀ x ∈ w421579, x ∈ C.V) →
      ∃ (w105420 : Finset (Fin n → ℂ)) (Ps : Finset ((ℂ → Fin n → ℂ) × Set ℂ)),
        w105420.card ≤ w731930 5 M ∧ Ps.card ≤ w731930 5 M ∧ (∀ P ∈ Ps, w157485 M C.S S₀ P.1 P.2) ∧
        ∀ x ∈ w421579, x ∈ w105420 ∨ ∃ P ∈ Ps, ∃ u ∈ P.2, x = w289926 (P.1 u)

def w757653 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (w421579 : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ w421579, τ u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (∀ u ∈ w421579, ∀ k₀, 0 < (τ u k₀).im) →
    (∀ u ∈ w421579, w626052 (w702151 0 (x u)) (τ u i) (τ u k)) →
    (∀ u ∈ w421579, w626052 (w702151 1 (x u)) (τ u i') (τ u k')) →
    (i = k → ∀ u ∈ w421579, w358128 (w702151 0 (x u))) → (i' = k' → ∀ u ∈ w421579, w358128 (w702151 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → v750023 z δ (w421579 : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (v195999 S i k i' k') ℂ,
        (∃ α ∈ w118272 J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ w421579, ∑ α ∈ w118272 J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : v195999 S i k i' k' => τ u s) (Q α) * w595827 (x u) α = 0
def w533170 : Prop :=
  ∀ (M δ' m : ℕ) (ε : ℝ), w524132 M → 1 ≤ δ' → δ' ≤ M → m ≤ M → 1 / (M : ℝ) ≤ ε →
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T₀ : ℕ) (U : Set ℂ)
      (c : (J' : w998398 (z - 1)) → ℂ → w955148 J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : w998398 (z - 1), Fintype.card (w955148 J'.1 δ') ≤ m) → w731930 4 M ≤ T₀ →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T₀ : ℝ)) → w511861 z δ' c x U →
      v943885 c ((T₀ : ℝ) ^ (-ε) / T 3 M) ((T₀ : ℝ) ^ (-(2 * (w607093 δ' ε : ℝ) + 2))) U →
        v750023 (z - 1) (w607093 δ' ε) U x
def w092627 : Prop :=
  ∀ (B X : ℝ) (z w : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ), 1 ≤ B → 1 ≤ X → 1 / 2 ≤ z.im → |z.re| ≤ B →
    1 / 2 ≤ w.im → |w.re| ≤ B → w626052 g z w → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ 100 * B ^ 2 * X ^ 2
def w389890 : Prop :=
  ∀ (M n h : ℕ) (β : ℂ → Fin n → ℂ) (U : Set ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    w524132 M → 1 ≤ h → h ≤ M → w157485 M S (v195999 S i k i' k') β U →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ X : ℝ, 1 ≤ X → ∀ w421579 : Finset ℂ, (∀ u ∈ w421579, u ∈ U ∧
      ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
        w626052 g (β u i) (β u k) ∧ w626052 g' (β u i') (β u k') ∧
        (i = k → w358128 g) ∧ (i' = k' → w358128 g')) →
      (w421579.card : ℝ) ≤ T 30 M * X ^ ((1 : ℝ) / h)
def w039817 : Prop := w500687 → w858929 → w389890 → w365742

def w558279 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (w099071.C.w297251 t) x → IsAlgebraic (w099071.C.w297251 t) y →
          (minpoly (w099071.C.w297251 t) x).natDegree ≤ m → (minpoly (w099071.C.w297251 t) y).natDegree ≤ m →
            ¬ w974330 x → w528275 N x y → (N : ℝ) ≤ (2 * A * m) ^ w927159 B) ∧
        ∀ x : ℂ, IsAlgebraic (w099071.C.w297251 t) x → (minpoly (w099071.C.w297251 t) x).natDegree ≤ m → w974330 x →
          w843272 ((2 * A * m) ^ w927159 B) x ∧
            ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ w927159 B ∧ w528275 N x x
def w915899 : Prop := w365742 → w558279 → w133879 ∧ w299777

end

end w160848
