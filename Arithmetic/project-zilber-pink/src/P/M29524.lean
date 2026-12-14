import Mathlib
import P.M34819
import P.M11339
import P.M90262
import P.M76825
import P.M61274

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848

open Metric Polynomial w099071

noncomputable section

def w524132 (M : ℕ) : Prop := 65536 ≤ M
def T (k M : ℕ) : ℝ := (w731930 k M : ℝ)

def w294470 (e : ℕ) (P : ℂ[X][X]) : Prop :=
  P ≠ 0 ∧ P.natDegree ≤ e ∧ ∀ l, (P.coeff l).natDegree ≤ e
def w851393 (e : ℕ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (ball 0 1) ∧
    ∃ P, w294470 e P ∧ ∀ t ∈ ball (0 : ℂ) 1, evalEval t (g t) P = 0
def w269619 (e : ℕ) : ℝ := 2 ^ (10 * (e + 1) ^ 3)
def w518530 (S : Finset ℂ) (d : ℝ) (t : ℂ) : Prop := ∀ s ∈ S, d ≤ ‖t - s‖

def w487929 : Prop :=
  (∀ e e' g, e ≤ e' → w851393 e g → w851393 e' g) ∧
  (∀ e g g', (∀ t ∈ ball (0 : ℂ) 1, g' t = g t) → w851393 e g → w851393 e g') ∧
  (∀ c : ℂ, w851393 1 (fun _ => c)) ∧
  (∀ e g (c : ℂ), 1 ≤ e → w851393 e g → w851393 e (fun t => c * g t)) ∧
  (∀ e g, w851393 e g → (∀ t ∈ ball (0 : ℂ) 1, g t ≠ 0) → w851393 e (fun t => (g t)⁻¹)) ∧
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (c : ℂ) (ρ : ℝ), 0 < ρ → w294470 e P →
    DifferentiableOn ℂ g (ball c ρ) → (∀ t ∈ ball c ρ, evalEval t (g t) P = 0) →
      w851393 e (fun t => g (c + ρ * t))
def w736391 : Prop :=
  ∀ e f g, 2 ≤ e → w851393 e f → w851393 e g →
    w851393 (e ^ 7) (fun t => f t + g t) ∧ w851393 (e ^ 7) (fun t => f t - g t) ∧
      w851393 (e ^ 7) (fun t => f t * g t) ∧ w851393 (e ^ 7) (deriv f)
def w873064 : Prop :=
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (t : ℂ) (d : ℝ), 0 < d → w294470 e P →
    DifferentiableOn ℂ g (ball t d) → (∀ w ∈ ball t d, evalEval w (g w) P = 0) →
    (∀ l, P.coeff l ≠ 0 → ∀ w ∈ ball t d, (P.coeff l).eval w ≠ 0) →
      ‖deriv g t‖ ≤ w269619 e / d * ‖g t‖
def w751828 : Prop :=
  ∀ e g, w851393 e g → ∃ S : Finset ℂ, S.card ≤ e * (e + 1) ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → w518530 S d t → ‖deriv g t‖ ≤ w269619 e / d * ‖g t‖

def w969949 {ι κ : Type} (U : ι → κ → ℂ → ℂ) (i : ι) (j : κ) : ι → κ → ℂ → ℂ :=
  fun a b t => U a b t * U i j t - U a j t * U i b t
def w966096 {ι κ : Type} (C : ℝ) (t : ℂ) : ℕ → (ι → κ → ℂ → ℂ) → Prop
  | 0, U => ∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖
  | k + 1, U => (∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖) ∧
      ∀ i j, w966096 C t k (w969949 U i j)
def w778720 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k : ℕ) (C : ℝ) (t : ℂ) (U : ι → κ → ℂ → ℂ) (d : ι → ℂ),
    0 ≤ C → Fintype.card ι ≤ k → Fintype.card κ ≤ n → w966096 C t k U →
      ∃ (B₁ : ι → ι → ℂ) (B₂ : κ → κ → ℂ),
        (∀ a, ∑ a', ‖B₁ a a'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        (∀ b, ∑ b', ‖B₂ b b'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        ∀ a b, d a * deriv (U a b) t =
          ∑ a', B₁ a a' * (d a' * U a' b t) + ∑ b', d a * U a b' t * B₂ b' b
def w700015 : Prop :=
  ∀ (κ : Type) [Fintype κ] (n r : ℕ) (v : ℕ → κ → ℂ → ℂ) (N : κ → κ → ℂ) (t : ℂ) (C : ℝ)
    (h : Fin r → ℂ), Fintype.card κ ≤ n → r ≤ n → 1 ≤ C → (∀ a b, ‖N a b‖ ≤ C) →
    (∀ i < r, ∀ b, v (i + 1) b t = deriv (v i b) t + ∑ a, v i a t * N a b) →
    w966096 C t r (fun i : Fin r => v i) →
    LinearIndependent ℂ (fun i : Fin r => fun b => v i b t) →
    (∀ b, v r b t = ∑ i, h i * v i b t) →
      ∀ i, ‖h i‖ ≤ (2 ^ (10 * (n + 1) ^ 2) * C) ^ n
def w805184 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k e : ℕ) (U : ι → κ → ℂ → ℂ), 2 ≤ e →
    Fintype.card ι ≤ n → Fintype.card κ ≤ n → (∀ a b, w851393 e (U a b)) →
      ∃ S : Finset ℂ, S.card ≤ (n ^ 2 + 1) ^ (k + 1) * (e ^ 49 ^ k + 1) ^ 2 ∧
        ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → w518530 S d t →
          w966096 (w269619 (e ^ 49 ^ k) / d) t k U
def w897359 {κ : Type} [Fintype κ] (N : κ → κ → ℂ → ℂ) (Y : κ → ℂ → ℂ) : Prop :=
  ∀ a, DifferentiableOn ℂ (Y a) (ball 0 1) ∧
    ∀ t ∈ ball (0 : ℂ) 1, deriv (Y a) t = ∑ b, N a b t * Y b t
def w376263 (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 3 / 4 → w518530 S d t →
    ‖iteratedDeriv r f t‖ ≤ ((M : ℝ) / d) ^ M * ∑ i ∈ Finset.range r, ‖iteratedDeriv i f t‖
def w443276 {κ : Type} [Fintype κ] (M : ℕ) (N : κ → κ → ℂ → ℂ) : Prop :=
  Fintype.card κ ≤ M ∧ (∀ a b, w851393 M (N a b)) ∧ ∃ S : Finset ℂ, S.card ≤ M ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → w518530 S d t → ∀ a b, ‖N a b t‖ ≤ M / d
def w284653 : Prop :=
  ∀ (M : ℕ) (κ : Type) [Fintype κ] (N : κ → κ → ℂ → ℂ) (a₀ : κ), w524132 M → w443276 M N →
    ∃ (r : ℕ) (S : Finset ℂ), 1 ≤ r ∧ r ≤ M ∧ S.card ≤ w731930 6 M ∧
      ∀ Y, w897359 N Y → w376263 (w731930 6 M) r S (Y a₀)
def w629898 (K q : ℝ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ) : Prop :=
  ∀ m : ℝ, (∀ t ∈ closedBall c (ρ / q), ‖f t‖ ≤ m) → ∀ t ∈ closedBall c ρ, ‖f t‖ ≤ K * m
def w276141 : Prop :=
  ∀ (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ), w524132 M → 1 ≤ r → r ≤ M → S.card ≤ M →
    DifferentiableOn ℂ f (ball 0 1) → w376263 M r S f → w629898 (T 3 M) 32 f 0 (1 / 2)
def w849597 (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)
def v461021 (a b : ℂ) : Fin 2 → Fin 2 → ℂ := ![![0, a], ![-b / 144, a / 3 - b / 2]]
def w327263 : Prop :=
  ∀ β : ℂ → ℂ, DifferentiableOn ℂ β (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, β t ∈ v017302) →
    (∀ t ∈ ball (0 : ℂ) 1, w478872 (β t) ≠ 0 ∧ w478872 (β t) ≠ 1728) →
      ∃ Y Y' : Fin 2 → ℂ → ℂ,
        w897359 (fun a b t => v461021 (deriv (fun s => w478872 (β s)) t / w478872 (β t))
          (deriv (fun s => w478872 (β s)) t / (w478872 (β t) - 1728)) a b) Y ∧
        w897359 (fun a b t => v461021 (deriv (fun s => w478872 (β s)) t / w478872 (β t))
          (deriv (fun s => w478872 (β s)) t / (w478872 (β t) - 1728)) a b) Y' ∧
        ∀ t ∈ ball (0 : ℂ) 1, Y 0 t ^ 12 = w849597 (β t) ∧ Y' 0 t = β t * Y 0 t
def w651090 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (N : ι → Fin 2 → Fin 2 → ℂ → ℂ), w524132 M →
    Fintype.card ι ≤ M → (∀ j, w443276 M (N j)) →
      ∃ N' : (ι → Fin 2) → (ι → Fin 2) → ℂ → ℂ, w443276 (w731930 3 M) N' ∧
        ∀ Y : ι → Fin 2 → ℂ → ℂ, (∀ j, w897359 (N j) (Y j)) → w897359 N' (fun a t => ∏ j, Y j (a j) t)
def w336047 (G : ℂ[X][X]) (w193074 : ℂ → ℂ) (Ω : Set ℂ) (β : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ β Ω ∧ (∀ u ∈ Ω, β u ∈ v017302) ∧ ∀ u ∈ Ω, evalEval (w193074 u) (w478872 (β u)) G = 0
def w268104 {ι : Type} [Fintype ι] (E : ℕ) (Q : MvPolynomial ι ℂ) (β : ι → ℂ → ℂ) (u : ℂ) : ℂ :=
  MvPolynomial.eval (fun k => β k u) Q * ∏ k, w849597 (β k u) ^ E
def w027281 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (G : ι → ℂ[X][X]) (β : ι → ℂ → ℂ) (c : ℂ) (ρ : ℝ)
    (Q : MvPolynomial ι ℂ), w524132 M → Fintype.card ι ≤ 4 → 0 < ρ → (∀ k, w294470 M (G k)) →
    (∀ k, w336047 (G k) id (ball c ρ) (β k)) →
    (∀ k, ∀ t ∈ ball c ρ, w478872 (β k t) ≠ 0 ∧ w478872 (β k t) ≠ 1728) → (∀ k, Q.degreeOf k ≤ M) →
      w629898 (T 14 M) 32 (w268104 M Q β) c (ρ / 2)
def w038967 : Prop :=
  ∀ (M : ℕ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ), w524132 M → 0 < ρ → DifferentiableOn ℂ f (ball c (2 * ρ)) →
    (∃ t ∈ closedBall c ρ, f t ≠ 0) → w629898 M 4 f c ρ → w099071.A.w214664 M ((M : ℝ) ^ 3) ρ f c

def w844658 : Prop :=
  ∀ (M μ : ℕ) (κ : ℝ), w524132 M → μ ≤ M → 1 ≤ κ → κ ≤ M →
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (w065344 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball w065344 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball w065344 (w099071.A.v384309 μ κ * ρ), w099071.A.w214664 μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball w065344 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      w310941 c r η (ball w065344 (w099071.A.v384309 μ κ * ρ / 2)) (T 3 M * r⁻¹ ^ 2 * Real.log (1 / η))
def w486047 : Prop :=
  (∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (P : ∀ a, J a → ℂ[X])
      (R r η : ℝ), w524132 M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
      (∀ a α, (P a α).natDegree ≤ M) → (∀ a, ∃ α, P a α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      w310941 (fun a u α => (P a α).eval u) r η (ball 0 R) (T 4 M * r⁻¹ ^ 2 * Real.log (1 / η))) ∧
  (∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), r ≤ 1 / 4 → 0 ≤ η → η ≤ 1 / 4 →
      (∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - F a u‖ ≤ η / 8 * ‖F a u‖) →
      w310941 F r (η / 2) U N → w310941 c r η U N) ∧
  ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), (∀ u ∈ U, ∀ a, ∃ l : ℂ, F a u = l • c a u) →
      w310941 F r η U N → w310941 c r η U N
def v568754 (α β : ℝ) : Set ℂ := {u | α < u.im ∧ u.im < β}
def w262278 (α β L : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ α + L ≤ u.im ∧ u.im ≤ β - L}
def w949109 (α β : ℝ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (v568754 α β) ∧ ∀ u ∈ v568754 α β, φ (u + 1) = φ u
def w249014 (φ : ℂ → ℂ) (y : ℝ) (k : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, φ (x + y * Complex.I) * w221971 (-(k : ℂ) * (x + y * Complex.I))
def w108747 : Prop :=
  ∀ (α β : ℝ) (φ : ℂ → ℂ), w949109 α β φ → ∀ y, α < y → y < β →
    (∀ y', α < y' → y' < β → ∀ k, w249014 φ y' k = w249014 φ y k) ∧
    (∀ u ∈ v568754 α β, HasSum (fun k : ℤ => w249014 φ y k * w221971 ((k : ℂ) * u)) (φ u)) ∧
    ∀ (k : ℤ) (w : ℂ) (m : ℝ), (k ≠ 0 ∨ w = 0) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖φ (x + y * Complex.I) - w‖ ≤ m) →
        ‖w249014 φ y k‖ * Real.exp (-2 * Real.pi * k * y) ≤ m
def w989620 (d : ℕ) (α β : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ φ : Fin (d + 1) → ℂ → ℂ, (∀ i, w949109 α β (φ i)) ∧ ∀ u ∈ v568754 α β, f u = ∑ i : Fin (d + 1), u ^ (i : ℕ) * φ i u
def w803878 (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, α + 1 ≤ u.im → u.im ≤ β - 1 → w629898 M 4 f u ρ
def w700252 (M : ℕ) : Finset ℤ := Finset.Icc (-((M : ℤ) ^ 3)) ((M : ℤ) ^ 3)
def w297462 (M : ℕ) (P : ℤ → ℂ[X]) (u : ℂ) : ℂ := ∑ k ∈ w700252 M, (P k).eval u * w221971 ((k : ℂ) * u)
def w790438 : Prop :=
  ∀ (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ), w524132 M → 1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → w989620 M α β f →
    w803878 M α β ρ f → ∃ P : ℤ → ℂ[X], (∀ k, (P k).natDegree ≤ M) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ u ∈ w262278 α β ((M : ℝ) ^ 5 + Real.log (1 / η)), ∀ m : ℝ,
        (∀ w ∈ closedBall u (ρ / 4), ‖f w‖ ≤ m) →
          ∀ w ∈ closedBall u (ρ / 4), ‖f w - w297462 M P w‖ ≤ η * m
def w124123 : Prop :=
  ∀ (M : ℕ) (J : Type) [Fintype J] (P : J → ℤ → ℂ[X]) (η : ℝ), w524132 M → Fintype.card J ≤ M →
    (∀ α k, (P α k).natDegree ≤ M) → (∃ α, ∃ k ∈ w700252 M, P α k ≠ 0) → 0 < η → η ≤ 1 →
      ∃ Y : Finset ℝ, Y.card ≤ M ^ 8 ∧ ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 1 →
        (∀ y ∈ Y, (M : ℝ) ^ 5 + Real.log (1 / η) ≤ |u.im - y|) →
          ∃ k ∈ w700252 M, (fun α => (P α k).eval u) ≠ 0 ∧
            (∀ α, ‖w297462 M (P α) u - (P α k).eval u * w221971 ((k : ℂ) * u)‖ ≤
              η * (‖fun α => (P α k).eval u‖ * ‖w221971 ((k : ℂ) * u)‖)) ∧
            ∀ α, ∀ w ∈ closedBall u 1, ‖w297462 M (P α) w‖ ≤
              Real.exp ((M : ℝ) ^ 4) * (‖fun α => (P α k).eval u‖ * ‖w221971 ((k : ℂ) * u)‖)
def w248617 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (Ω U : Set ℂ) (z : ℂ) (R ρ r η : ℝ), w524132 M → Fintype.card ι ≤ M →
    (∀ a, Fintype.card (J a) ≤ M) → IsOpen Ω → IsPreconnected Ω → 0 < ρ → 0 ≤ R →
    (∀ a α, DifferentiableOn ℂ (fun u => c a u α) Ω) → (∀ a, ∃ α, ∃ u ∈ Ω, c a u α ≠ 0) →
    U ⊆ closedBall z R → (∀ u ∈ U, ball u (3 * ρ) ⊆ Ω) →
    (∀ u ∈ U, ∀ ζ ∈ ball u ρ, ∀ a α, w629898 M 4 (fun w => c a w α) ζ ρ) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      w310941 c r η U ((R / ρ + 1) ^ 2 * T 5 M * r⁻¹ ^ 2 * Real.log (1 / η))
def w740591 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (α β ρ r η : ℝ), w524132 M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
    1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → (∀ a i, w989620 M α β (fun u => c a u i)) →
    (∀ a i, w803878 M α β ρ (fun u => c a u i)) → (∀ a, ∃ i, ∃ u ∈ v568754 α β, c a u i ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      w310941 c r η (w262278 α β 2) (T 7 M * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)

end

end w160848
