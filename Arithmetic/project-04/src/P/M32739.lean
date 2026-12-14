import P.M01082

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace w439130.w705092.v651840
open w772194 (v506607 w142498 w292380 v809484 w117638 w984732 w553128 w737356)

def w646416 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : w310941 Y n) (φ : Y → ℝ)
  (τ : v506607 n → ℝ) (α : Y → v506607 n) (b : Y → ℂ), C.w767388 → C.v374654 φ → w670651 C.base τ → MemLp α 2 C.μ →
  MemLp b 2 C.μ → C.v556251 α → C.w609598 (fun x => Real.exp (-φ x) • α x) b →
    Integrable (fun x => w316019 τ (φ ∘ C.sec x) (C.p x) (α x) (b x)) C.μ ∧
      ∫ x, w316019 τ (φ ∘ C.sec x) (C.p x) (α x) (b x) ∂C.μ ≤ 0

def w592728 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : w310941 Y n) (ψ : Y → ℝ) (c : ℝ)
  (a v : Y → v506607 n) (b : Y → ℂ), C.w767388 → ContinuousOn ψ C.v202846 → (∀ x ∈ C.v202846, |ψ x| ≤ c) → MemLp a 2 C.μ →
  C.w609598 a b → MemLp v 2 C.μ → C.v556251 v → ∃ α : Y → v506607 n, MemLp α 2 C.μ ∧ C.v556251 α ∧
    C.w609598 (fun x => Real.exp (-ψ x) • α x) b ∧
    ∫ x, w142498 (α x) * Real.exp (-ψ x) ∂C.μ ≤ ∫ x, w142498 (a x) * Real.exp (ψ x) ∂C.μ ∧
    ∫ x, v908891 (v x) (a x) ∂C.μ = ∫ x, v908891 (v x) (Real.exp (-ψ x) • α x) ∂C.μ

def w512633 : Prop := ∀ (n : ℕ) (τ ψ : v506607 n → ℝ) (y v a : v506607 n) (b : ℂ) (F A L f t ε : ℝ), 0 < t → 0 < ε →
  0 ≤ F → 0 ≤ τ y → L ≤ w292380 ψ y a → f ≤ ψ y →
  (0 < A → 0 ≤ τ y * L - w292380 τ y a - ‖w302613 τ y a‖ ^ 2 / A →
    ‖v908891 v a‖ ^ 2 ≤ F * (τ y * L - w292380 τ y a - ‖w302613 τ y a‖ ^ 2 / A) →
      2 * ‖v908891 v (Real.exp (-ψ y) • a)‖ ≤
        t * (F * Real.exp (-f)) + t⁻¹ * (w316019 τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)))) ∧
  (w292380 τ y a ≤ τ y * L + ε ^ 2 * w142498 a → Real.exp (-ψ y) ≤ ε ^ 2 * Real.exp (-f) →
    2 * ‖v908891 v (Real.exp (-ψ y) • a)‖ ≤ t⁻¹ * w316019 τ ψ y a 0 + (t⁻¹ * ε ^ 2 + ε) * (w142498 a * Real.exp (-ψ y)) +
      ε * (w142498 v * Real.exp (-f)))

def w136209 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : w310941 Y n) (φ F : Y → ℝ)
  (τ A : v506607 n → ℝ) (v : Y → v506607 n), C.w767388 → w737356 C.base → C.w969028 φ → ContDiffOn ℝ ∞ τ C.base →
  ContinuousOn A C.base → (∀ y ∈ C.base, 0 < τ y ∧ 0 < A y) → C.v307400 v →
  Integrable (fun x => F x * Real.exp (-φ x)) C.μ → (∀ x ∈ C.v202846, 0 ≤ F x ∧ ∀ a,
    0 ≤ τ (C.p x) * C.w499190 φ x a - w292380 τ (C.p x) a - ‖w302613 τ (C.p x) a‖ ^ 2 / A (C.p x) ∧ ‖v908891 (v x) a‖ ^ 2 ≤
      F x * (τ (C.p x) * C.w499190 φ x a - w292380 τ (C.p x) a - ‖w302613 τ (C.p x) a‖ ^ 2 / A (C.p x))) →
  ∀ a K, C.v374654 a → C.w109665 K a → ‖∫ x, v908891 (v x) (a x) ∂C.μ‖ ^ 2 ≤ (∫ x, F x * Real.exp (-φ x) ∂C.μ) *
    ∫ x, ‖C.w269440 a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) ∂C.μ

def w023942 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : w310941 Y n) (w : Y → ℝ)
  (v : Y → v506607 n) (M : ℝ), C.w767388 → ContinuousOn w C.v202846 → (∀ x ∈ C.v202846, 0 < w x) → C.v374654 v → 0 ≤ M →
  (∀ a K, C.v374654 a → C.w109665 K a → ‖∫ x, v908891 (v x) (a x) ∂C.μ‖ ^ 2 ≤ M * ∫ x, ‖C.w269440 a x‖ ^ 2 * w x ∂C.μ) →
    ∃ u : Y → ℂ, ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / w x) ∂C.μ ≤ ENNReal.ofReal M ∧
      ∀ O σ, C.w166675 O σ → w306520 O (u ∘ σ) (v ∘ σ)

def v703907 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : w310941 Y n) (u : Y → ℂ)
  (v : Y → v506607 n), C.w767388 → C.v307400 v → (∀ O σ, C.w166675 O σ → w306520 O (u ∘ σ) (v ∘ σ)) →
    ∃ u', C.w869807 u' v ∧ u' =ᵐ[C.μ] u

def w036484 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : w310941 Y n) (φ F : Y → ℝ)
  (s : v506607 n → ℝ) (v : Y → v506607 n), C.w767388 → w737356 C.base → C.w969028 φ → ContDiffOn ℝ ∞ s C.base →
  (∀ y ∈ C.base, s y ≤ 0) → C.v307400 v → Integrable (fun x => F x * Real.exp (-φ x)) C.μ →
  (∀ x ∈ C.v202846, 0 ≤ F x ∧ ∀ a, 0 ≤ C.w499190 φ x a + w292380 s (C.p x) a ∧
    ‖v908891 (v x) a‖ ^ 2 ≤ F x * (C.w499190 φ x a + w292380 s (C.p x) a)) → ∃ u, C.w869807 u v ∧
      ∫⁻ x, wt u (fun x => φ x - s (C.p x)) x ∂C.μ ≤ ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ x) ∂C.μ)

def w442664 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : w310941 Y (n + 1))
  (a : v506607 (n + 1)) (φ : Y → ℝ) (f : Y → ℂ), C.w767388 → ContinuousOn φ C.v202846 → C.w658539 a f →
  ∃ (N : Set (v506607 (n + 1))) (g : Y → ℂ), IsOpen N ∧ N ⊆ C.base ∧ (∀ z ∈ C.base, w282760 a z = 0 → z ∈ N) ∧
    (C.v243971 N).w750543 g ∧ (∀ x ∈ C.v202846, w282760 a (C.p x) = 0 → g x = f x) ∧ ∀ z ∈ N,
      ∑' x : C.p ⁻¹' {z}, wt g φ x ≤ 3 * ∑' x : C.p ⁻¹' {v602423 a (Fin.tail z)}, wt f φ x

def v010282 : Prop := ∃ c : ℝ, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : w310941 Y (n + 1))
  (a : v506607 (n + 1)) (g : Y → ℂ) (ε : ℝ), C.w767388 → 0 < ε → (C.v243971 (C.base ∩ {z | ‖w282760 a z‖ < ε})).w750543 g →
  ∃ (G : Y → ℂ) (v : Y → v506607 (n + 1)), C.v307400 v ∧ (∀ u, C.w869807 u v → C.w750543 fun x => G x - w282760 a (C.p x) * u x) ∧
    ∀ x ∈ C.v202846, ‖G x‖ ≤ ‖g x‖ ∧ (w282760 a (C.p x) = 0 → G x = g x) ∧ (ε ≤ ‖w282760 a (C.p x)‖ → G x = 0 ∧ v x = 0) ∧
      ∀ w, ‖v908891 (v x) w‖ ^ 2 ≤
        c / ε ^ 2 * ‖g x‖ ^ 2 * w292380 (fun z => Real.log (ε ^ 2 + ‖w282760 a z‖ ^ 2)) (C.p x) w

def w764363 : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : w310941 Y (n + 1)) (a : v506607 (n + 1)) (φ : Y → ℝ) (g : Y → ℂ) (ε : ℝ) (M : ℝ≥0), C.w767388 → w737356 C.base →
  C.w969028 φ → 0 < ε → ε ≤ 1 → (C.v243971 (C.base ∩ {z | ‖w282760 a z‖ < ε})).w750543 g →
  ∫⁻ x in C.p ⁻¹' (C.base ∩ {z | ‖w282760 a z‖ < ε}), wt g (φ + C.α) x ∂C.μ ≤ ENNReal.ofReal (ε ^ 2) * M →
    ∃ F, C.w750543 F ∧ (∀ x ∈ C.v202846, w282760 a (C.p x) = 0 → F x = g x) ∧
      ∫⁻ x, wt F (φ + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + w142498 a) * M

def w878793 : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : w310941 Y (n + 1)) (a : v506607 (n + 1)) (B : Set (v506607 (n + 1))) (φ : Y → ℝ) (f : Y → ℂ) (M : ℝ≥0), C.w767388 →
  w737356 B → IsCompact (closure B) → closure B ⊆ C.base → C.w969028 φ → C.w658539 a f →
  C.w632355 a (wt f (φ + C.α)) ≤ M → ∃ F, (C.v243971 B).w750543 F ∧ (∀ x, C.p x ∈ B → w282760 a (C.p x) = 0 → F x = f x) ∧
    ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + w142498 a) * M

def v929928 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : w310941 Y n) (F : ℕ → Y → ℂ),
  C.w767388 → (∀ x ∈ C.v202846, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) s) ∧
    ∀ z ∈ ball (C.p x) s, ‖F k (C.sec x z)‖ ≤ b) →
  ∃ (G : Y → ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ C.w750543 G ∧ ∀ x ∈ C.v202846, Tendsto (fun k => F (ν k) x) atTop (𝓝 (G x))

def v786994 : Prop := ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : w310941 Y n)
  (B : ℕ → Set (v506607 n)) (φ : ℕ → Y → ℝ) (F : ℕ → Y → ℂ) (M : ℝ≥0∞), C.w767388 → Monotone B → (∀ k, IsOpen (B k)) →
  ⋃ k, B k = C.base → (∀ k, ContinuousOn (φ k) C.v202846) → Antitone φ → M < ⊤ →
  (∀ k, (C.v243971 (B k)).w750543 (F k) ∧ ∫⁻ x in C.p ⁻¹' B k, wt (F k) (φ k) x ∂C.μ ≤ M) →
  ∃ (G : Y → ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ C.w750543 G ∧ (∀ x ∈ C.v202846, Tendsto (fun k => F (ν k) x) atTop (𝓝 (G x))) ∧
    ∫⁻ x, ⨆ k, wt G (φ k) x ∂C.μ ≤ M

def w613342 : Prop := ∃ c : ℝ≥0, ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y]
  (C : w310941 Y (n + 1)) (a : v506607 (n + 1)) (Δ : MvPolynomial (Fin (n + 1)) ℂ) (φ : ℕ → Y → ℝ) (f : Y → ℂ) (M : ℝ≥0),
  C.w767388 → C.base = {ξ | MvPolynomial.eval ξ Δ ≠ 0} → (∀ k, C.w969028 (φ k)) → Antitone φ → C.w658539 a f →
  (∀ k, C.w632355 a (wt f (φ k + C.α)) ≤ M) → ∃ F, C.w750543 F ∧ (∀ x ∈ C.v202846, w282760 a (C.p x) = 0 → F x = f x) ∧
    ∫⁻ x, ⨆ k, wt F (φ k + 2 • C.α) x ∂C.μ ≤ c * ENNReal.ofReal (1 + w142498 a) * M

def w052580 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) [MeasurableSpace U.Ω] [BorelSpace U.Ω],
  U.w169128 → ∃ C : w310941 U.Ω n, C.w767388 ∧ (∀ x, C.p x = U.p x) ∧ C.base = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} ∧
    (∀ f : X → ℂ, U.w750543 f ↔ C.w750543 fun x => f x) ∧
    ∀ g : X → ℝ≥0∞, (Measurable fun x : U.Ω => g x) → U.v296260 g = ∫⁻ x, g x ∂C.μ

def w937507 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) [MeasurableSpace U.Ω]
  (C : w310941 U.Ω (n + 1)) (a : v506607 (n + 1)), (∀ x, C.p x = U.p x) →
    (∀ f : X → ℂ, (U.slice a).w750543 f → C.w658539 a fun x => f x) ∧
    ∀ (g : U.Ω → ℝ≥0∞) (g' : X → ℝ≥0∞), (∀ x : U.Ω, g x ≤ g' x) → C.w632355 a g ≤ (U.slice a).v296260 g'

end w439130.w705092.v651840
