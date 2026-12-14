import P.M75164

set_option autoImplicit false
noncomputable section
namespace w581521.W
open Matrix Complex
open w810138 (w478944)

def w134706 (B : ℝ) (d : ℂ) : Prop := IsIntegral ℤ d ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ d‖ ≤ Real.exp B
def v441415 {A κ : Type} [Fintype κ] (X : Set A) (B : ℝ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k) ∧ ∀ μ, IsIntegral ℤ ((P.coeff m).coeff μ)) ∧
    (∀ y ∈ X, P.eval₂ (MvPolynomial.eval (b y)) (a y) = 0) ∧ ∀ (σ : ℂ ≃+* ℂ) x t,
      P.eval₂ (MvPolynomial.eval₂Hom σ.toRingHom x) t = 0 → ‖t‖ ≤ Real.exp B * ‖x‖ ^ k
def w039537 {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) (y : w295602 n ℝ) : w295602 m ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def w921278 {m n : ℕ} (N : ℕ) (α : Matrix (Fin m) (Fin n) ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (α i j).den ∣ q
def w748115 (D₀ D : w063846) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (N X : ℕ) : Prop := w921278 N ι ∧ ι.rank = D₀.n ∧
  (∀ x, ι * ad D₀.L ℚ x = ad D.L ℚ (ι *ᵥ x) * ι) ∧ (∀ y ∈ D₀.X, w039537 ι y ∈ D.X) ∧ |(w825663 D.L ℤ).det| ≤ X ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : w427199 D.n ℚ) (x : w295602 D₀.n ℚ), (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ v = ω *ᵥ ι *ᵥ x}
def w093127 {m : ℕ} (A : w427199 m ℚ) : w427199 m ℝ := A.map (Rat.cast : ℚ → ℝ)
def w137743 (D : w063846) : Set (w427199 D.n ℚ) := {ω | ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω}
structure Pair (D : w063846) (m : ℕ) (ρ : Fin D.n → w427199 m ℚ) (ψ a : w427199 m ℚ) (z : w427199 m ℝ) (t : Fin 2 → w427199 D.n ℚ)
    (e : Fin 2 → w427199 m ℚ) : Prop where
  lie : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, (D.L.c i k j : ℚ) • ρ k ∧ (ρ i)ᵀ * ψ + ψ * ρ i = 0 ∧ a * ρ i = ρ i * a
  cm : ψᵀ = -ψ ∧ ψ.det ≠ 0 ∧ aᵀ * ψ + ψ * a = 0 ∧ Irreducible (minpoly ℚ a) ∧ zᵀ * w093127 ψ + w093127 ψ * z = 0 ∧
    z ∈ Algebra.adjoin ℝ {w093127 a} ∧ ∃ ω ∈ w137743 D, (∀ i, ∑ k, ω k i • ρ k = a * a * ρ i) ∧ w137743 D ⊆ Algebra.adjoin ℚ {ω}
  inv : ∀ i, D.v463352 D (t i) ∧ t i * t i = 1 ∧ (∀ ω ∈ w137743 D, ω * t i = t i * ω) ∧ e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧
    a * e i = e i * a ∧ ∀ x, t i *ᵥ x = x ↔ (∑ k, x k • ρ k) * e i = e i * ∑ k, x k • ρ k
  two : ∀ i, ∀ y ∈ D.X, w039537 (t i) y = y → ((2 : ℝ) • ∑ k, y k • w093127 (ρ k) + z) ^ 2 * w093127 (e i) = -w093127 (e i) ∧
    ∀ v, w093127 (e i) *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (w093127 ψ * ((2 : ℝ) • ∑ k, y k • w093127 (ρ k) + z)) *ᵥ v
  prop : ∃ q : ℝ, 0 < q ∧ ∀ i, ∀ y ∈ D.X, w039537 (t i) y = y → ∀ v ∈ D.pp y, w039537 (t i) v = v →
    ((∑ k, v k • w093127 (ρ k)) ^ 2 * w093127 (e i)).trace = q * (v ⬝ᵥ w825663 D.L ℝ *ᵥ v)
  cross : (e 0).rank = (e 1).rank ∧ (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree ∧ ∃ y ∈ D.X,
    (∀ i, w039537 (t i) y = y) ∧ ∀ v ∈ D.pp y, (∀ i, w039537 (t i) v = -v) → v = 0
def v782114 (D : w063846) : Prop := ∃ m ρ ψ a z t e, Pair D m ρ ψ a z t e
def v699051 (D : w063846) : Prop := D.y₀ ≠ 0 ∧ ∀ U : w508236 D.n, (∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤
def w356848 : Prop := ∀ D : w063846, v699051 D → ∃ D₀ ι X, v699051 D₀ ∧ w748115 D D₀ ι 1 X ∧ v782114 D₀
def w739545 (D : w063846) (Z : ℕ) (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ a, a ≠ 0 → 1 ≤ Z * (w729349 (w684624 a) ⬝ᵥ D.w569409 y *ᵥ w729349 (w684624 a))
def w076074 (D₀ : w063846) : Prop := ∀ n, ∃ c : ℕ, ∀ D ι X, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → ∀ Z y, w739545 D Z y →
  ∃ α N, D.v463352 D α ∧ w921278 N α ∧ N ≤ (X + Z + 2) ^ c ∧
    Z * ((w039537 α (w039537 ι D₀.y₀) - y) ⬝ᵥ D.w569409 y *ᵥ (w039537 α (w039537 ι D₀.y₀) - y)) ≤ 1
def w289150 (D : w063846) {κ : Type} [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) (Ξ : Finset (w295602 D.n ℝ)) (B : ℝ)
    (s : w295602 D.n ℝ → Fin (w293545 D.L D.y₀ + 1) → ℂ) (𝔇 : MvPolynomial (Fin (w293545 D.L D.y₀ + 1)) ℂ) : Prop :=
  (∃ A : Matrix _ κ ℤ, (∀ i j, |(A i j : ℝ)| ≤ Real.exp B) ∧ ∀ y, s y = A.map (Int.cast : ℤ → ℂ) *ᵥ θ y) ∧
  (∃ d, d ≠ 0 ∧ w134706 B d ∧ ∀ i, v441415 D.X B 1 (fun y => d * θ y i) s) ∧ (𝔇.totalDegree : ℝ) ≤ B ∧
  𝔇.IsHomogeneous 𝔇.totalDegree ∧ (∀ μ, w134706 B (𝔇.coeff μ)) ∧ (∀ y ∈ Ξ, MvPolynomial.eval (s y) 𝔇 ≠ 0) ∧
  IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) {x | MvPolynomial.eval x 𝔇 ≠ 0}
def v033979 {A κ κ' : Type} [Fintype κ] [Fintype κ'] (X : Set A) (B : ℝ) (d : ℂ) (w w' : ℕ) (a : A → κ → ℂ) (b : A → κ' → ℂ) :
    Prop := (∀ i, v441415 X B w' (fun y => d * a y i ^ w) b) ∧ ∀ i, v441415 X B w (fun y => d * b y i ^ w') a
def w381933 (D : w063846) (M w : ℕ) {κ κ' : Type} (θ : w295602 D.n ℝ → κ → ℂ) (z : w295602 D.n ℝ → κ' → ℂ) : Prop := 0 < w ∧
  (∀ f, D.w387038 M w f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X) ∧
  ∃ (e : ℕ) (P : κ' → MvPolynomial κ ℂ), (∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ)) ∧
    (∃ y ∈ D.X, ∃ i, MvPolynomial.eval (θ y) (P i) ≠ 0) ∧
    ∀ y ∈ D.X, ∃ s : ℂ, (fun i => MvPolynomial.eval (θ y) (P i)) = s • z y
def w926431 (S : w911996) : Prop := ∀ D₀, v699051 D₀ → v782114 D₀ → w076074 D₀ → ∀ n, ∃ (c : ℕ) (r : w063846 → ℕ → ℕ)
  (z : ∀ D M, w295602 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, w + r D M ≤ (X + 2) ^ c ∧ w381933 D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, w289150 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', v699051 D' → w748115 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ w134706 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, w748115 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.w750543 j ∧ v033979 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (w039537 α y)) (z D' M')
abbrev v327689 (e κ : ℕ) := {ν : Fin e → Fin κ // ∑ i, (ν i : ℕ) < κ}
def w822722 : Prop := ∀ e, ∃ c : ℕ, ∀ κ, 2 ≤ κ → ∃ a : v327689 e κ → Fin e → ℂ, (∀ j i, ‖a j i‖ = 1) ∧ ∀ a' : v327689 e κ → Fin e → ℂ,
  (κ : ℝ) ^ c * ‖a' - a‖ ≤ 1 → ∀ p : v327689 e κ → ℂ, ‖p‖ ≤ κ ^ c * ‖fun j => ∑ ν, p ν * ∏ i, a' j i ^ (ν.1 i : ℕ)‖
def w823593 {A B ι : Type} [Fintype A] [Fintype B] (ρ : ℝ) (α : ι → (B → ℂ) → A → ℂ) (f : ι → (B → ℂ) → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (α i) (Metric.ball 0 100) ∧ DifferentiableOn ℂ (f i) (Metric.ball 0 100) ∧
    ∀ x ∈ Metric.ball 0 100, ‖α i x - α i 0‖ ≤ ρ ∧ ‖f i x‖ ≤ 1) ∧ ∀ a : A → ℂ, ‖a‖ ≤ 10 → ∃ i, ‖α i 0 - a‖ ≤ ρ
def w025473 : Prop := ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C], ∃ c : ℕ, ∀ (κ : ℕ) (ρ : ℝ) (ι ι' : Type)
  (α : ι → (B ⊕ C → ℂ) → A → ℂ) f (β : ι' → (A ⊕ C → ℂ) → B → ℂ) f', c ≤ κ → 0 < ρ → (κ : ℝ) ^ c * ρ ≤ 1 →
  w823593 ρ α f → w823593 ρ β f' → (∀ i j, ‖α i 0‖ ≤ 11 → ‖β j 0‖ ≤ 11 → ∀ z : C → ℂ, ‖z‖ ≤ 1 → ∃ a b z', ‖z' - z‖ ≤ ρ ∧
    ‖a‖ ≤ 12 ∧ ‖b‖ ≤ 12 ∧ α i (Sum.elim b z') = a ∧ β j (Sum.elim a z') = b ∧ f i (Sum.elim b z') = f' j (Sum.elim a z')) →
  ∃ Φ : (A → ℂ) × (B → ℂ) × (C → ℂ) → ℂ, DifferentiableOn ℂ Φ (Metric.ball 0 1) ∧ (∀ p ∈ Metric.ball 0 1, ‖Φ p‖ ≤ κ ^ c) ∧
    ∀ a b z, ‖(a, b, z)‖ ≤ 1 / 8 → (∀ i, α i (Sum.elim b z) = a → ‖Φ (a, b, z) - f i (Sum.elim b z)‖ ≤ κ ^ c / 8 ^ κ) ∧
      ∀ j, β j (Sum.elim a z) = b → ‖Φ (a, b, z) - f' j (Sum.elim a z)‖ ≤ κ ^ c / 8 ^ κ
def w200049 : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  (O : ValuationSubring L) [IsDiscreteValuationRing O] (δ : Derivation ℤ L L),
  (∀ a : K, δ (algebraMap K L a) / algebraMap K L a ∈ O) → ∀ f : L, Module.finrank K L * (δ f / f) ∈ O
def w250165 : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (P : Fin 3 → H →L[ℂ] H)
  (Q : Fin 3 → Fin 3 → H →L[ℂ] H), (∀ i, IsStarProjection (P i)) → (∀ i j, i ≠ j → IsStarProjection (Q i j) ∧
    P i * Q i j = Q i j ∧ P j * Q i j = Q i j ∧ ‖P i * P j - Q i j‖ ≤ 1 / 4) → (∀ v, (∀ i, P i v = v) → v = 0) →
      ‖P 0 + P 1 + P 2‖ ≤ 5 / 2

end w581521.W
