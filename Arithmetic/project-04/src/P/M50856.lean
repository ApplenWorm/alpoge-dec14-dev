import P.M23568

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v746865
open w772194 (v506607 w142498 w316825)

variable {X : Type} {n d : ℕ}

def v185148 (w183258 : v506607 n) (ρ : Fin n → ℝ) : Set (v506607 n) := {ζ | ∀ i, ‖ζ i - w183258 i‖ < ρ i}

def v516291 {R : Type} [CommMonoid R] (a : Fin n → ℕ) (z : Fin n → R) : R := ∏ i with 0 < a i, z i

def w938749 {R : Type} [CommRing R] (y : Fin d → R) : R := ∏ i, ∏ j ∈ Finset.univ.erase i, (y i - y j)

structure v930162 (X : Type) (n : ℕ) where
  V : w166840 X n
  J : X → ℂ
  c : v506607 n
  r : ℝ
  ι : v506607 n → X

namespace v930162
variable (T : v930162 X n)

def v202846 : Set (v506607 n) := {ζ ∈ ball T.c (2 * T.r) | MvPolynomial.eval ζ T.V.Δ ≠ 0}

def v472058 (φ : X → ℝ) (l : v506607 n → ℂ) : Prop :=
  ∃ C, ∀ ζ ∈ T.v202846, l ζ ≠ 0 ∧ |φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)| ≤ C

def v137734 (φ : X → ℝ) : Prop := ∃ l, DifferentiableOn ℂ l T.v202846 ∧ T.v472058 φ l

def w746258 (y : X → v506607 d) (a : Fin n → ℕ) : Prop := ∃ (l : Fin d) (Y : v506607 n → v506607 d) (C : ℝ),
  ContinuousOn Y (ball T.c (2 * T.r)) ∧ (∀ ζ ∈ T.v202846, y (T.ι ζ) = y (T.ι ζ) l • Y ζ) ∧ ∀ ζ ∈ ball T.c (2 * T.r),
    ‖Y ζ‖ ≤ C ∧ ‖∏ i, ζ i ^ a i‖ ≤ C * ‖w938749 (Y ζ)‖ ∧ ‖w938749 (Y ζ)‖ ≤ C * ‖∏ i, ζ i ^ a i‖

def w892331 [TopologicalSpace X] (U : w166840 X n) : Prop := U.w575226 T.V T.J ∧ 0 < T.r ∧ T.V.w166675 T.v202846 T.ι

end v930162

variable [TopologicalSpace X]

def v665085 {N : ℕ} (U : w166840 X n) (T : Fin N → v930162 X n) : Prop := (∀ γ, (T γ).w892331 U) ∧
  ∀ x ∈ U.Ω, (∀ γ, x ∈ (T γ).V.Ω) → ∃ γ, (T γ).V.p x ∈ ball (T γ).c (T γ).r ∧ (T γ).ι ((T γ).V.p x) = x

structure w731189 {N : ℕ} (U : w166840 X n) (y : X → v506607 d) (κ : X → ℝ) (T : Fin N → v930162 X n) (σ : Fin N → X → ℂ)
    (a : Fin N → Fin n → ℕ) (c : ℕ) : Prop where
  covers : v665085 U T
  free : U.w026923 (κ + (c : ℝ) • U.α)
  w499379 : ∀ γ, U.w750543 (σ γ)
  w354158 : ∀ γ, (T γ).v472058 U.α (σ γ ∘ (T γ).ι)
  monomial : ∀ γ, (T γ).w746258 y (a γ)
  canonical : ∀ γ, (T γ).v472058 κ fun ζ => (T γ).J ((T γ).ι ζ) / v516291 (a γ) ζ
  w045661 : ∀ γ, ∃ C, ∀ x ∈ (T γ).V.Ω, ‖σ γ x‖ ^ (2 * c) * (1 + w142498 ((T γ).V.p x)) ≤ C * Real.exp (c * U.α x)
  jacobian : ∀ γ γ', ∃ C, ∀ ζ ∈ (T γ').v202846, ∀ x ∈ (T γ).V.Ω, x = (T γ').ι ζ →
    ‖σ γ x‖ ^ (2 * c) * ‖(T γ').J x‖ ^ 2 ≤ C * Real.exp (c * U.α x) * ‖(T γ).J x‖ ^ 2

def w884547 : Prop := ∀ (n : ℕ) (O : Set (v506607 n)) (Δ : MvPolynomial (Fin n) ℂ), IsOpen O → Δ ≠ 0 →
  O ⊆ closure {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0} ∧ volume {ζ : v506607 n | MvPolynomial.eval ζ Δ = 0} = 0 ∧
    (Convex ℝ O → IsPreconnected {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0})

def w888825 : Prop := ∀ (n : ℕ) (w183258 : v506607 n) (ρ : Fin n → ℝ) (Δ : MvPolynomial (Fin n) ℂ) (F : v506607 n → ℂ),
  (∀ i, 0 < ρ i) → MvPolynomial.eval w183258 Δ ≠ 0 → DifferentiableOn ℂ F {ζ ∈ v185148 w183258 ρ | MvPolynomial.eval ζ Δ ≠ 0} →
    ENNReal.ofReal (‖F w183258‖ ^ 2 * ∏ i, ρ i ^ 2) ≤ ∫⁻ ζ in {ζ ∈ v185148 w183258 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2

def w677248 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (V : Fin N → w166840 X n)
  (J : Fin N → X → ℂ), U.w712291 → (∀ γ, U.w575226 (V γ) (J γ)) →
  volume (U.p '' {x ∈ U.Ω | ∃ γ, x ∉ (V γ).Ω}) = 0 ∧ (∀ γ, ∀ x ∈ (V γ).Ω, (V γ).Ω ∈ 𝓝[U.Ω] x) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.v372544 π e →
      π ⁻¹' U.Ω ⊆ closure (π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (V γ).Ω})

def w450070 : Prop := ∀ (n d e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (V : w166840 X n)
  (y : X → v506607 d) (π : X' → X) (O : Set (v506607 n)) (ι : v506607 n → X) (Y : v506607 n → v506607 d) (w183258 : v506607 n) (z₀ : X'),
  V.v372544 π e → w738314 y π → IsOpen O → Convex ℝ O → V.w166675 {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0} ι →
  ContinuousOn Y O → (∀ ζ ∈ O, Function.Injective (Y ζ) ∧ (MvPolynomial.eval ζ V.Δ ≠ 0 → Y ζ = y (ι ζ))) →
  w183258 ∈ O → MvPolynomial.eval w183258 V.Δ ≠ 0 → π z₀ = ι w183258 →
    ∃ τ, (V.pull π).w166675 {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0} τ ∧ τ w183258 = z₀ ∧
      ∀ ζ ∈ O, MvPolynomial.eval ζ V.Δ ≠ 0 → π (τ ζ) = ι ζ

def w991409 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (T : v930162 X n) (φ : X → ℝ),
  U.w712291 → T.w892331 U → ContinuousOn φ U.Ω → T.v137734 φ → ∃ C ≥ (0 : ℝ), ∀ (X' : Type) [TopologicalSpace X']
    (π : X' → X) (e : ℕ) (f : X' → ℂ) (M : ℝ≥0) (w183258 : v506607 n) (ρ : Fin n → ℝ) (τ : v506607 n → X'), U.v372544 π e →
    (U.pull π).w750543 f → (U.pull π).v296260 (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ (π z)))) ≤ M →
    (∀ i, 0 < ρ i) → w183258 ∈ T.v202846 → v185148 w183258 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull π).w166675 (v185148 w183258 ρ ∩ T.v202846) τ →
    (∀ ζ ∈ v185148 w183258 ρ ∩ T.v202846, π (τ ζ) = T.ι ζ) →
      ‖f (τ w183258)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι w183258)) * ‖T.J (T.ι w183258)‖ ^ 2

def w057414 (P : ∀ {n d N : ℕ} {X : Type} [TopologicalSpace X], w166840 X n → (X → v506607 (d + 2)) → (X → ℝ) →
    (Fin N → v930162 X n) → ℕ → Prop) : Prop :=
  ∀ (n d N c : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (y : X → v506607 (d + 2)) (κ : X → ℝ)
    (T : Fin N → v930162 X n) (σ : Fin N → X → ℂ) (a : Fin N → Fin n → ℕ), U.w712291 → U.w919787 y →
      w731189 U y κ T σ a c → P U y κ T c

def w586472 : Prop := w057414 fun U y κ T _ => ∀ v,
  U.w021741 (U.v248192 y κ v) ∧ ContinuousOn (U.v248192 y κ v) U.Ω ∧ ∀ γ, (T γ).v137734 (U.v248192 y κ v)

def w644023 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (T : Fin N → v930162 X n) (G : X → ℝ),
  U.w712291 → v665085 U T → ContinuousOn G U.Ω →
  (∀ γ, ∫⁻ ζ in (T γ).v202846, ENNReal.ofReal (G ((T γ).ι ζ) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2) < ⊤) →
    U.v296260 (fun x => ENNReal.ofReal (G x)) < ⊤

def w001859 : Prop := ∀ (n : ℕ) (a : Fin n → ℕ) (c : v506607 n) (R : ℝ), ∀ ε > (0 : ℝ),
  ∫⁻ ζ in ball c R, ENNReal.ofReal ((‖∏ i, ζ i ^ a i‖ ^ 2) ^ ε / ‖v516291 a ζ‖ ^ 2) < ⊤

def w963489 : Prop := w057414 fun U y κ _ _ =>
  ∀ ε > (0 : ℝ), U.v296260 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * v384309 y x))) < ⊤

def w723051 : Prop := w057414 fun {_ _ _ X} _ U y κ _ _ => ∀ (v : ℤ × ℤ × ℤ) (X' : Type) [TopologicalSpace X']
  (π : X' → X) (e : ℕ), U.v372544 π e → w738314 y π →
    (U.pull π).v179057 (U.v248192 y κ v ∘ π) ⊆ (U.pull π).v832321 ((κ + U.v248192 y κ v) ∘ π)

def w720325 : Prop := w057414 fun {n _ _ X} _ U y κ T c => ∀ (v : ℤ × ℤ × ℤ) (k r : ℕ) (s : Fin r → X → ℂ), 0 < k →
  (∀ i, s i ∈ U.v832321 ((k : ℝ) • U.v248192 y κ v)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω, (∀ γ, x₀ ∈ (T γ).V.Ω) → ∃ f, U.w750543 f ∧
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (U.v248192 y κ v x + (c * (n + 2) : ℕ) * U.α x)) ∧
      v728589 s x₀ ^ (k : ℝ)⁻¹ * Real.exp ((c * (n + 2) : ℕ) * U.α x₀) ≤ ‖f x₀‖ ^ 2

def w627542 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (φ G : X → ℝ) (A : Set X) (C : ℝ),
  U.w169128 → U.w021741 φ → ContinuousOn G U.Ω → A ⊆ U.Ω →
  (∀ x₀ ∈ A, ∃ f, U.w750543 f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) ∧ G x₀ ≤ ‖f x₀‖ ^ 2) →
    ∀ x₀ ∈ U.Ω ∩ closure A, ∃ f, U.w750543 f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) ∧ G x₀ ≤ ‖f x₀‖ ^ 2

def v240081 : Prop := w057414 fun U y κ _ _ => U.w487496 y κ

def w665337 : Prop := w316825 → w879523 → w884547 → w888825
def w956842 : Prop := v602443 → w677248
def w017254 : Prop := w884547 → w450070
def w788275 : Prop := v602443 → w888825 → w991409
def w487908 : Prop := v602443 → w586472
def w238579 : Prop := v602443 → w677248 → w644023
def w084093 : Prop := v602443 → w586472 → w644023 → w001859 → w963489
def w897268 : Prop := v602443 → w677248 → w450070 → w991409 → w586472 → w723051
def w934552 : Prop := v602443 → w558446 → w677248 → w991409 → w586472 → w720325
def w027061 : Prop := v602443 → w627542
def w338771 : Prop := v602443 → w677248 → w586472 → w963489 → w723051 → w720325 → w627542 → v240081

theorem w197651 (w499379 : w316825) (connected : w884547) (mean : w665337) (common : w956842)
    (lift : w017254) (bound : w788275) (comb : w487908) (cover : w238579)
    (integral : w001859) (finite : w084093) (w045661 : w897268) (w925283 : w934552) (limit : w027061)
    (canonical : w338771) (w727006 : v602443) (point : w558446) : v240081 :=
  have hc := common w727006
  have hb := bound w727006 (mean w499379 w727006.w338512 connected)
  canonical w727006 hc (comb w727006) (finite w727006 (comb w727006) (cover w727006 hc) integral)
    (w045661 w727006 hc (lift connected) hb (comb w727006)) (w925283 w727006 point hc hb (comb w727006)) (limit w727006)

end w439130.w705092.v746865
