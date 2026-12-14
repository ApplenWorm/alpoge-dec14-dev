import P.M83139

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092
open w772194 (v506607 w142498)

def w166840.w789529 {X : Type} {n : ℕ} (U : w166840 X (n + 1)) (φ : X → ℝ) : ℝ :=
  sSup {b | ∀ᶠ L in v094498 n, (U.v532100 L).v838020 φ = b}

def w166840.w138053 {X : Type} {n : ℕ} (U : w166840 X n) (f : X → ℂ) (ξ : v506607 n) (μ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.v288850 ζ, ‖f x‖ ≤ C * ‖ζ - ξ‖ ^ μ

def w166840.w098372 {X : Type} [TopologicalSpace X] {n : ℕ} (U V : w166840 X n) (φ : X → ℝ) : Prop :=
  (∃ J, U.w575226 V J) ∧ ∃ h ∈ V.v832321 (φ - V.α), h ≠ 0

namespace v262492

def w703683 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (χ : X → ℝ), U.w169128 → U.w021741 χ →
  ∃ c : ℕ, ∀ φ, U.w021741 φ → ∀ t ∈ Icc (-1 : ℝ) 1, dim (U.v179057 (φ + t • χ)) ≤ dim (U.v179057 (φ + (c : ℝ) • U.α)) ∧
    dim (U.v832321 (φ + t • χ)) ≤ dim (U.v832321 (φ + (c : ℝ) • U.α))

def w048809 : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : w166840 X n)
  (π : X' → X) (d : ℕ) (φ β : X → ℝ) (h : X → ℂ) (k : ℕ), U.w712291 → U.v372544 π d → U.w021741 φ → U.w021741 β →
  h ∈ U.v832321 β → h ≠ 0 → dim (U.v179057 φ) ≤ dim (U.v179057 (φ + (k : ℝ) • β)) ∧
    dim ((U.pull π).v179057 (φ ∘ π)) ≤ dim ((U.pull π).v179057 ((φ + (k : ℝ) • β) ∘ π))

def w474839 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (φ : X → ℝ) (c : ℝ), U.w169128 →
  U.w021741 φ → (∀ χ, U.w021741 χ → (∃ᶠ s : ℝ in atTop, c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.v179057 (s • φ + χ))) →
    c ≤ U.w907786 φ) ∧
  (c < U.w907786 φ → ∀ ε > (0 : ℝ), ∃ᶠ k : ℕ in atTop,
    c * k ^ (n + 1) ≤ (n + 1).factorial * dim (U.v832321 ((k : ℝ) • (φ + ε • U.α))))

def w302928 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (φ : X → ℝ), U.w712291 →
  U.w021741 φ → 0 ≤ U.w907786 φ ∧ (∀ c > (0 : ℝ), U.w907786 (c • φ) = c ^ (n + 1) * U.w907786 φ) ∧
  Tendsto (fun ε : ℝ => U.w907786 (φ + ε • U.α)) (𝓝[>] 0) (𝓝 (U.w907786 φ)) ∧
  (∀ β, U.w021741 β → U.w618655 β → ∀ t ≥ (0 : ℝ), U.w907786 φ ≤ U.w907786 (φ + t • β)) ∧ (∀ B, U.w026923 B → U.w618655 B) ∧
  (U.Le 0 φ → U.w618655 φ) ∧ (0 < U.w907786 φ → ∀ ε > (0 : ℝ), U.w618655 (φ + ε • U.α)) ∧
  (∀ c > (0 : ℝ), U.w618655 φ → ∀ ε > (0 : ℝ), U.w618655 (c • φ + ε • U.α)) ∧ ∃ c : ℕ, U.w618655 ((c : ℝ) • U.α - φ)

def w817057 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : w166840 X (n + 1)) (J : X → ℂ) (φ : X → ℝ),
  U.w712291 → U.w575226 V J → U.w021741 φ → V.w907786 φ = U.w907786 φ ∧ (V.w618655 φ ↔ U.w618655 φ)

def v232118 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V V' : w166840 X n) (J J' : X → ℂ), U.w712291 →
  U.w575226 V J → U.w575226 V' J' → ∃ (T : w166840 X n) (I I' : X → ℂ), T.p = U.p ∧ V.w575226 T I ∧ V'.w575226 T I'

def w612382 : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : w166840 X (n + 1))
  (π : X' → X) (e : ℕ) (φ : X → ℝ), U.w712291 → U.v372544 π e → U.w021741 φ → (U.pull π).w907786 (φ ∘ π) ≤ e * U.w907786 φ

def w385263 : Prop := ∀ (n : ℕ) (R : ℕ → ℝ),
  (∀ a b : ℝ, (∀ m : ℕ, 1 ≤ m → (fwdDiff 1)^[n] R m = m * a + b) →
    Tendsto (fun m : ℕ => (n + 1).factorial * R m / m ^ (n + 1)) atTop (𝓝 a) ∧
      (a = 0 → Tendsto (fun m : ℕ => n.factorial * R m / m ^ n) atTop (𝓝 b))) ∧
  ∀ (h γ A : ℝ) (M : ℕ), (∀ m : ℕ, 1 ≤ m → m * h + (n * h + γ) / 2 ≤ (fwdDiff 1)^[n] R m) →
    (∀ m ∈ Icc 1 n, |R m - m ^ (n + 1) * h / (n + 1).factorial| ≤ A) →
      M.choose n * (γ / 2) - 2 ^ n * A * ∑ k ∈ Finset.range n, (M.choose k : ℝ) ≤
        R (M + 1) - (M + 1) ^ (n + 1) * h / (n + 1).factorial

def w696459 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)), U.w169128 →
  (∀ φ, U.w021741 φ → (∀ᶠ L in v094498 n, (U.v532100 L).v838020 φ = U.w789529 φ) ∧ (∀ c : ℝ, U.w789529 (c • φ) = c * U.w789529 φ) ∧
    ∀ ψ, U.w021741 ψ → U.w789529 (φ + ψ) = U.w789529 φ + U.w789529 ψ) ∧ ∀ B, U.w026923 B → 0 ≤ U.w789529 B ∧
  Tendsto (fun m : ℕ => ((n + 1).factorial * dim (U.v179057 (B + (m : ℝ) • U.α)) : ℝ) / m ^ (n + 1)) atTop (𝓝 U.v957260) ∧
  Tendsto (fun m : ℕ => (n.factorial * (dim (U.v179057 (B + (m : ℝ) • U.α)) - dim (U.v179057 ((m : ℝ) • U.α))) : ℝ) / m ^ n)
    atTop (𝓝 (U.w789529 B))

def w106387 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)), U.w712291 →
  0 < U.v957260 ∧ U.w907786 U.α = U.v957260 ∧ ∀ B, U.w026923 B → ∀ t : ℝ, U.v957260 + t * ((n + 1) * U.w789529 B) ≤ U.w907786 (U.α + t • B)

def w310786 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : w166840 X (n + 1)) (φ B : X → ℝ) (s t : ℝ),
  U.w712291 → U.w021741 φ → U.w026923 B → 0 < s → U.w098372 V (s • φ) →
    V.v957260 / s ^ (n + 1) + t * ((n + 1) * V.w789529 B / s ^ n) ≤ U.w907786 (φ + t • B)

def v719383 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (φ : X → ℝ), U.w169128 →
  U.w021741 φ → (∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.v179057 φ) ∧ ∀ f ∈ U.v179057 φ, ∀ x ∈ U.Ω,
    ‖f x‖ ^ 2 ≤ (U.v296260 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))).toReal * v728589 W x) ∧
  ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.v832321 φ) ∧ ∀ (f : X → ℂ) (C : ℝ), U.w750543 f →
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) → ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * v728589 W x

def w345138 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (φ : X → ℝ) (W : Fin r → X → ℂ),
  U.w712291 → U.w021741 φ → (∀ i, W i ∈ U.v832321 φ) → W ≠ 0 → ∃ (V : w166840 X n) (h : X → ℂ) (C : ℝ),
    U.w098372 V (φ + U.α) ∧ U.w418478 h ∧ ∀ x ∈ V.Ω, h x ≠ 0 ∧
      v728589 W x * (1 + w142498 (U.p x)) ≤ C * (‖h x‖ ^ 2 * (1 + w142498 (V.p x)))

def v899157 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (φ : X → ℝ), U.w169128 →
  U.w021741 φ → ∃ E c : ℕ, ∀ s : ℝ, ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.v832321 (s • φ + (c : ℝ) • U.α)) ∧
    ∀ k > (0 : ℝ), ∀ σ ∈ U.v832321 (k • s • φ), ∃ C : ℝ, ∀ x ∈ U.Ω,
      ‖σ x‖ ^ (2 / k) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) ≤ C * v728589 W x

def w397753 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (φ : X → ℝ), U.w712291 →
  U.w021741 φ → 0 < U.w907786 φ → ∀ ε > (0 : ℝ), ∃ (V : w166840 X (n + 1)) (l : ℕ), 0 < l ∧
    U.w098372 V ((l : ℝ) • (φ + ε • U.α)) ∧ l ^ (n + 1) * U.w907786 φ ≤ V.v957260

def w534390 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i₀ : ι) (v : (ι → ℝ) → ℝ) (D : Set (ι → ℝ)),
  (∀ x, 0 ≤ v x) → Monotone v → (∀ x, Tendsto (fun ε : ℝ => v (x + Pi.single i₀ ε)) (𝓝[>] 0) (𝓝 (v x))) →
  (∀ x, 0 < v x → ∀ ε > (0 : ℝ), ∃ b ∈ D, ∀ i t, v x + t * b i ≤ v (x + Pi.single i₀ ε + Pi.single i t)) →
    LocallyLipschitz v ∧ ∀ x, 0 < v x → DifferentiableAt ℝ v x → (fun i => fderiv ℝ v x (Pi.single i 1)) ∈ closure D

def w389357 : Prop := ∀ (ι : Type) [Fintype ι] (v : (ι → ℝ) → ℝ) (β : ι → ℝ), LocallyLipschitz v → (∀ x, 0 ≤ v x) →
  (∀ x, 0 < v x → DifferentiableAt ℝ v x → 0 ≤ fderiv ℝ v x β) → ∀ x, ∀ t ≥ (0 : ℝ), v x ≤ v (x + t • β)

def w599836 : Prop := ∀ (n : ℕ) (X ι : Type) [TopologicalSpace X] [Fintype ι] (U : w166840 X (n + 1))
  (B : ι → X → ℝ), U.w712291 → (∀ i, U.w021741 (B i)) → LocallyLipschitz (fun x : ι → ℝ => U.w907786 (∑ i, x i • B i)) ∧
    ∀ φ β, U.w021741 φ → U.w021741 β → (∀ V J, U.w575226 V J → 0 ≤ V.w789529 β) → U.w907786 φ ≤ U.w907786 (φ + β)

def Dual : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (β : X → ℝ), U.w712291 →
  U.w021741 β → ((∀ t > (0 : ℝ), 0 < U.w907786 (U.α + t • β)) ∨ ∀ V J, U.w575226 V J → 0 ≤ V.w789529 β) →
    ∀ ε > (0 : ℝ), U.w618655 (β + ε • U.α)

def w560578 : Prop := ∀ (n k r d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : w166840 X n)
  (π : X' → X) (W : Fin r → X → ℂ), U.w169128 → U.v372544 π d → 0 < k → (∀ i, U.w750543 (W i)) →
  LinearIndependent ℂ (fun i => U.Ω.indicator (W i)) → ∃ (s : ℕ) (F : Fin s → X' → ℂ), d * r ≤ k ^ n * s ∧
    LinearIndependent ℂ F ∧ ∀ j, F j ∈ (U.pull π).v124024 ((U.pull π).v434556 (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * n + 1))

def v741303 : Prop := ∀ (n d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : w166840 X (n + 1))
  (π : X' → X) (φ : X → ℝ), U.w169128 → U.v372544 π d → U.w021741 φ →
    d * U.w907786 (φ - (2 * n + 4 : ℝ) • U.α) ≤ (n + 1).factorial * dim ((U.pull π).v179057 (φ ∘ π))

def w847142 : Prop := ∀ (n μ r : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (Λ : X → ℝ)
  (ξ : Fin r → v506607 (n + 1)), U.w712291 → U.w021741 Λ → (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧
    ∃ σ ∈ U.v832321 ((k : ℝ) • Λ), (∀ x ∈ U.v288850 (ξ i), σ x ≠ 0) ∧ ∀ j < i, U.w138053 σ (ξ j) (k * μ)) →
    r * U.v957260 * μ ^ (n + 1) ≤ U.w907786 (Λ + (μ : ℝ) • U.α)

def w703804 : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (Λ : X → ℝ), U.w712291 →
  U.w021741 Λ → 0 < μ → ∃ (r : ℕ) (ξ : Fin r → v506607 (n + 1)), Function.Injective ξ ∧
    (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) ∧ r * U.v957260 * μ ^ (n + 1) ≤ U.w907786 (Λ + (μ : ℝ) • U.α) ∧
      ∀ k : ℕ, 0 < k → ∀ σ ∈ U.v832321 ((k : ℝ) • Λ), (∀ i, U.w138053 σ (ξ i) (k * μ)) → σ = 0

def w433251 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (ξ : Fin r → v506607 (n + 1)),
  U.w712291 → Function.Injective ξ → (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) → ∃ (V : w166840 X (n + 1)) (χ : X → ℝ),
    U.w575226 V 1 ∧ V.p = U.p ∧ V.v414791 χ ∧
    (∀ (Λ : X → ℝ) (μ : ℕ), U.w021741 Λ → ∀ f ∈ V.v832321 (Λ + (μ : ℝ) • χ),
      ∃ g ∈ U.v832321 Λ, EqOn g f V.Ω ∧ ∀ i, U.w138053 g (ξ i) μ) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ), U.v372544 π d → U.w021741 L →
      dim ((U.pull π).v832321 (L ∘ π)) ≤
        dim ((V.pull π).v832321 ((L + (μ : ℝ) • χ) ∘ π)) + r * (d * U.v957260 * (μ + n).choose (n + 1))

def w840507 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (y : X → v506607 (d + 2)),
  U.w169128 → U.w919787 y → U.w026923 (v034202 y) ∧ U.v414791 (v384309 y) ∧ U.Le 0 (v384309 y) ∧
  (∀ V J, U.w575226 V J → V.w919787 y) ∧
  (∀ E : w179078 (d + 2), Continuous (E.proj y) ∧ U.v372544 (E.proj y) E.deg) ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.v372544 π e → Continuous π → (U.pull π).w919787 (y ∘ π) ∧
    ∀ E : w179078 (d + 2), w738314 y π → w738314 y (π ∘ E.proj (y ∘ π))

def v895175 : Prop := ∀ (n d μ : ℕ) (E : ℕ → w179078 (d + 2)) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1))
  (y : X → v506607 (d + 2)) (L : X → ℝ), w184553 E → U.w712291 → U.w919787 y → U.v414791 L → 0 < μ → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, (dim ((U.pull ((E j).proj y)).v832321 (L ∘ (E j).proj y)) : ℝ) ≤ (E j).deg *
      ((μ + n).choose (n + 1) / μ ^ (n + 1) * U.w907786 (L - (1 / 2 : ℝ) • v034202 y + (μ + 1 : ℝ) • U.α) + η)

def w152567 {X : Type} [TopologicalSpace X] {n d : ℕ} (U : w166840 X n) (y : X → v506607 d) (m : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∃ r, U.w418478 r ∧ ∀ x ∈ U.Ω, r x ^ m = y x i - y x j

def w107924 : Prop := ∀ (n d m : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (y : X → v506607 (d + 2)),
  U.w712291 → IsOpen U.Ω → U.w919787 y → 0 < m → ∃ (X' : Type) (_ : TopologicalSpace X') (π : X' → X) (e : ℕ), 0 < e ∧
    U.v372544 π e ∧ Continuous π ∧ (U.pull π).w712291 ∧ w738314 y π ∧ w152567 (U.pull π) (y ∘ π) m

def w463244 : Prop := ∀ (n d μ m : ℕ) (E : ℕ → w179078 (d + 2)) (X : Type) [TopologicalSpace X]
  (U : w166840 X (n + 1)) (y : X → v506607 (d + 2)) (b : Fin (n + 1) → Fin (d + 2)) (L : X → ℝ), w184553 E → U.w712291 →
  U.w919787 y → U.Indep (fun i x => y x (b i)) 1 → U.v414791 L → 0 < μ → 0 < m → w152567 U y m → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, (dim ((U.pull ((E j).proj y)).v832321 (L ∘ (E j).proj y)) : ℝ) ≤ (E j).deg *
      ((μ + n).choose (n + 1) / μ ^ (n + 1) * U.w907786 (L - (1 / 2 - (μ + 1) / m : ℝ) • v034202 y) + η)

def w262278 : Prop := ∀ (n d m₀ : ℕ) (X ι : Type) [TopologicalSpace X] [Finite ι] (U : w166840 X (n + 1))
  (y : X → v506607 (d + 2)) (b : Fin (n + 1) → Fin (d + 2)) (L : ι → X → ℝ), U.w712291 → IsOpen U.Ω → U.w919787 y →
  U.Indep (fun i x => y x (b i)) 1 → (∀ i, U.v414791 (L i)) → ∀ η > (0 : ℝ),
    ∃ (X' : Type) (_ : TopologicalSpace X') (π : X' → X) (e m : ℕ), 0 < e ∧ m₀ < m ∧ U.v372544 π e ∧ w738314 y π ∧
      w152567 (U.pull π) (y ∘ π) m ∧ ∀ i, ((n + 1).factorial * dim ((U.pull π).v832321 (L i ∘ π)) : ℝ) ≤
        e * (U.w907786 (L i - (1 / 2 : ℝ) • v034202 y) + η)

def w283680 : Prop := ∀ (n d m e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X']
  (U V : w166840 X (n + 1)) (J : X → ℂ) (y : X → v506607 (d + 2)) (κ : X → ℝ) (π : X' → X), U.w712291 → U.w919787 y →
  U.v414791 κ → (∀ ε > (0 : ℝ), U.v296260 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * v384309 y x))) < ⊤) →
  U.w575226 V J → U.v372544 π e → 0 < m → w152567 (U.pull π) (y ∘ π) m → ∀ᶠ L in v094498 n,
    e * (n * V.v957260 + (V.w789529 κ - 2 * V.w789529 (v384309 y) / m)) ≤ 2 * ((V.pull π).v532100 L).w236986

def w736986 {X : Type} [TopologicalSpace X] {n d : ℕ} (U : w166840 X (n + 1)) (y : X → v506607 (d + 2)) (κ : X → ℝ) : Prop :=
  U.w712291 ∧ IsOpen U.Ω ∧ U.w919787 y ∧ (∃ b : Fin (n + 1) → Fin (d + 2), U.Indep (fun i x => y x (b i)) 1) ∧
    U.w487496 y κ

def Core : Prop := ∀ (n d M : ℕ) (X : Type) [TopologicalSpace X] (U V : w166840 X (n + 1)) (y : X → v506607 (d + 2))
  (κ : X → ℝ) (v : ℤ × ℤ × ℤ), w736986 U y κ → U.w098372 V (U.v248192 y κ v) → ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
    (∀ m : ℕ, 1 ≤ m → m * V.v957260 + (n * V.v957260 + (V.w789529 κ - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * V.v957260 - (2 * n + 4) * m ^ n * ((n + 1) * V.w789529 U.α) ≤ (n + 1).factorial * R m) ∧
    ∀ m ≤ M, (n + 1).factorial * R m ≤ U.w907786 (κ + (m : ℝ) • U.v248192 y κ v - (1 / 2 : ℝ) • v034202 y) + η

def w184280 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (y : X → v506607 (d + 2))
  (κ : X → ℝ), w736986 U y κ → ∃ c : ℕ, ∀ (v : ℤ × ℤ × ℤ) (V' : w166840 X (n + 1)) (l : ℕ), 0 < l →
    U.w098372 V' ((l : ℝ) • U.v248192 y κ v) → ∃ V, U.w098372 V (U.v248192 y κ (v + ((c : ℤ), 0, 0))) ∧
      V'.v957260 / l ^ (n + 1) + c * ((n + 1) * V'.w789529 U.α / l ^ n) ≤ V.v957260

def v786994 : Prop := ∀ (n c : ℕ) (v : (Fin 3 → ℝ) → ℝ) (x k q : Fin 3 → ℝ) (A : ℝ), Continuous v → 0 < v x →
  DifferentiableAt ℝ v x → (∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z) →
  (∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) → ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
    v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
    h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
    ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
      (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
      ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η) →
  0 ≤ fderiv ℝ v x (k - (2 : ℝ) • q)

def w072174 : Prop := v602443 → w703683

def w975597 : Prop := v602443 → w048809

def w046569 : Prop := v602443 → w703683 → w474839

def w251328 : Prop := v602443 → w703683 → w048809 → w474839 → w302928

def w043976 : Prop := v602443 → w703683 → w048809 → w474839 → w302928 → w817057

def w876451 : Prop := v602443 → v232118

def w926571 : Prop := v602443 → w624524 → w474839 → w302928 → w612382

def w123428 : Prop := v602443 → w624524 → w385263 → w696459

def w500875 : Prop := v602443 → w624524 → w703683 → w474839 → w696459 → w106387

def w155334 : Prop := v602443 → w302928 → w817057 → w106387 → w310786

def w673684 : Prop := v602443 → v719383

def w640339 : Prop := v602443 → w345138

def w818742 : Prop := v602443 → w558446 → v719383 → v899157

def w965453 : Prop := v602443 → w703683 → w474839 → w302928 → w106387 → w345138 → v899157 → w397753

def w373635 : Prop := v602443 → w302928 → w696459 → w310786 → w397753 → w534390 → w389357 → w599836

def w069302 : Prop := v602443 → w302928 → w696459 → w106387 → w599836 → Dual

def w775438 : Prop := v602443 → w624524 → v938478 → w560578

def w437526 : Prop := v602443 → w474839 → w560578 → v741303

def w275284 : Prop := v602443 → w624524 → w474839 → w847142

def w933543 : Prop := v602443 → w302928 → w847142 → w703804

def w263455 : Prop := v602443 → w433251

def w584042 : Prop := v602443 → w840507

def w750806 : Prop := v602443 → w696459 → Dual → w703804 → w433251 → w840507 → v895175

def w001948 : Prop := v602443 → w840507 → w107924

def w042704 : Prop := v602443 → w302928 → w817057 → w840507 → v895175 → w463244

def w895605 : Prop := v602443 → w828372 → w302928 → w612382 → w599836 → w840507 → w107924 → w463244 → w262278

def w316606 : Prop := v602443 → w624524 → w696459 → w840507 → w283680

def w228006 : Prop := v602443 → w624524 → v232118 → w048809 → w302928 → w817057 → w106387 → v741303 → w840507
    → w262278 → w283680 → Core

def w832137 : Prop := v602443 → v232118 → w302928 → w817057 → w106387 → w310786 → v719383 → w345138 →
    w840507 → w184280

def w650021 : Prop := w385263 → v786994

def w571622 : Prop := v602443 → w302928 → w696459 → w106387 → w310786 → w397753 → w389357 → w599836 →
    Dual → w840507 → Core → w184280 → v786994 → v204334

structure w836271 : Prop where
  w622009 : w385263
  w252730 : w534390
  w498291 : w389357
  w228978 : w072174
  w421679 : w975597
  w668541 : w046569
  w118515 : w251328
  w562060 : w043976
  common : w876451
  w872865 : w926571
  w772576 : w123428
  w966067 : w500875
  w718213 : w155334
  evaluation : w673684
  w868101 : w640339
  w354250 : w818742
  w895571 : w965453
  w346223 : w373635
  dual : w069302
  diamond : w775438
  lowerBound : w437526
  w864057 : w275284
  w378514 : w933543
  w082196 : w263455
  w114024 : w584042
  star : w750806
  w337406 : w001948
  w184032 : w042704
  deep : w895605
  w144795 : w316606
  core : w228006
  w693347 : w832137
  limit : w650021
  positivity : w571622

theorem w836271.top (s : w836271) (l : v602443) (c : w624524) (x : v938478) (p : w558446) (w : w828372) :
    v204334 := by
  have w228978 := s.w228978 l
  have w421679 := s.w421679 l
  have w668541 := s.w668541 l w228978
  have w118515 := s.w118515 l w228978 w421679 w668541
  have w562060 := s.w562060 l w228978 w421679 w668541 w118515
  have common := s.common l
  have w872865 := s.w872865 l c w668541 w118515
  have w772576 := s.w772576 l c s.w622009
  have w966067 := s.w966067 l c w228978 w668541 w772576
  have w718213 := s.w718213 l w118515 w562060 w966067
  have evaluation := s.evaluation l
  have w868101 := s.w868101 l
  have w354250 := s.w354250 l p evaluation
  have w895571 := s.w895571 l w228978 w668541 w118515 w966067 w868101 w354250
  have w346223 := s.w346223 l w118515 w772576 w718213 w895571 s.w252730 s.w498291
  have dual := s.dual l w118515 w772576 w966067 w346223
  have diamond := s.diamond l c x
  have lowerBound := s.lowerBound l w668541 diamond
  have w864057 := s.w864057 l c w668541
  have w378514 := s.w378514 l w118515 w864057
  have w082196 := s.w082196 l
  have w114024 := s.w114024 l
  have star := s.star l w772576 dual w378514 w082196 w114024
  have w337406 := s.w337406 l w114024
  have w184032 := s.w184032 l w118515 w562060 w114024 star
  have deep := s.deep l w w118515 w872865 w346223 w114024 w337406 w184032
  have w144795 := s.w144795 l c w772576 w114024
  have core := s.core l c common w421679 w118515 w562060 w966067 lowerBound w114024 deep w144795
  have w693347 := s.w693347 l common w118515 w562060 w966067 w718213 evaluation w868101 w114024
  have limit := s.limit s.w622009
  have positivity := s.positivity l w118515 w772576 w966067 w718213 w895571 s.w498291 w346223 dual
    w114024 core w693347 limit
  exact positivity

end v262492
end w439130.w705092
