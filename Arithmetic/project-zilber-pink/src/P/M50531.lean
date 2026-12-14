import P.M35830
import P.M13596
import P.M83427
import P.M38144

set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open MeasureTheory Filter Topology RealInnerProductSpace

structure v208099 (G : Type) [Group G] where
  H : Type
  [nm : NormedAddCommGroup H]
  [w530770 : InnerProductSpace ℝ H]
  [cp : CompleteSpace H]
  π : G →* (H ≃ₗᵢ[ℝ] H)
attribute [instance] v208099.nm v208099.w530770 v208099.cp
def v208099.v050344 {G : Type} [Group G] (R : v208099 G) (A : Set G) (v : R.H) : Prop := ∀ g ∈ A, R.π g v = v
def w714109 (P : ∀ (𝒢 : Type) [Group 𝒢] [TopologicalSpace 𝒢] [MeasurableSpace 𝒢], Measure 𝒢 → Subgroup 𝒢 → Prop) : Prop :=
  ∀ (𝒢 : Type) [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [T2Space 𝒢] [LocallyCompactSpace 𝒢]
    [SecondCountableTopology 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢] (ν : Measure 𝒢) [ν.IsHaarMeasure] (Γ : Subgroup 𝒢)
    [DiscreteTopology Γ], P 𝒢 ν Γ
def w135490 : Prop := w714109 fun 𝒢 _ _ _ ν Γ => ∃ F, IsFundamentalDomain Γ F ν ∧ ∀ (B B' : ℕ → Set 𝒢) (m : ℕ → ℕ),
  (∀ i, MeasurableSet (B' i)) → (∀ g, ∃ γ ∈ Γ, ∃ i, 0 < m i ∧ γ * g ∈ B i) → (∀ i, ∀ g ∈ B i, m i ≤ {γ ∈ Γ | γ * g ∈ B' i}.encard) →
    ν F ≤ ∑' i, ν (B' i) / m i
def w007165 : Prop := w714109 fun 𝒢 _ _ _ ν Γ => ∀ (Δ : Subgroup 𝒢) (Λ : ℕ → Subgroup 𝒢) F (κ : 𝒢 → ℝ), Γ ≤ Δ → Λ 0 = Γ → Antitone Λ →
  (∀ j, (Λ j).relIndex Γ ≠ 0 ∧ ∀ α ∈ Δ, ∃ i, ∀ γ ∈ Λ i, α⁻¹ * γ * α ∈ Λ j) → IsFundamentalDomain Γ F ν → ν F < ⊤ → Continuous κ →
  HasCompactSupport κ → (∀ g, 0 ≤ κ g ∧ κ g ≤ 1) → ∃ (R : v208099 Δ) (k : 𝒢 → R.H) (e : R.H),
    Dense {v | ∃ j, R.v050344 {α | α.1 ∈ Λ j} v} ∧ R.v050344 Set.univ e ∧ ‖e‖ = 1 ∧ ∀ g, R.v050344 {α | α.1 ∈ Γ} (k g) ∧
      ⟪k g, e⟫ * ν.real F = ∫ x, κ x ∂ν ∧ ((∀ γ ∈ Γ, ∀ x, κ x ≠ 0 → κ (g⁻¹ * γ * g * x) ≠ 0 → γ = 1) → ‖k g‖ ^ 2 ≤ ⟪k g, e⟫) ∧
      ∀ g', (∀ α, ⟪R.π α (k g), k g'⟫ ≠ 0 → ∃ γ ∈ Γ, ∃ γ' ∈ Γ, ∃ x, κ x ≠ 0 ∧ κ (g'⁻¹ * (γ' * α * γ) * g * x) ≠ 0) ∧
        ∀ v j, R.v050344 {α | α.1 ∈ Λ j} v → Dense (Subtype.val '' {α | R.π α v = v}) → ⟪v, k g⟫ = ⟪v, k g'⟫
def w214240 : Prop := ∀ (Δ G : Type) [Group Δ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (p : Δ →* G) (R : v208099 Δ),
  DenseRange p → Dense {v | ∃ O ∈ 𝓝 (1 : G), R.v050344 (p ⁻¹' O) v} → ∃ π : G →* (R.H ≃ₗᵢ[ℝ] R.H), (∀ α, π (p α) = R.π α) ∧
    ∀ v, Continuous (π · v) ∧ ∀ O, IsOpen O → R.v050344 (p ⁻¹' O) v → ∀ g ∈ O, π g v = v
def w250492 : Prop := ∀ (G : Type) [Group G] (R : v208099 G) (x z : Fin 3 → G) (r j : ℕ) (u v u₀ : R.H), r.Prime → 16 ≤ r →
  (∀ i, x i * x (i + 1) = x (i + 1) * x i * z i ∧ Commute (z i) (x i) ∧ Commute (z i) (x (i + 1)) ∧
    Dense {w | ∃ m, R.π (z i ^ r ^ m) w = w}) → R.v050344 (Set.range x) u₀ → (∀ w, R.v050344 (Set.range x) w → ⟪u - u₀, w⟫ = 0) →
  ‖u‖ * ‖v‖ < 2 ^ j * |⟪u₀, v⟫| → ∃ s : List (G × G), s.length = j + 1 ∧
    (∀ p ∈ s, p.1 ∈ Subgroup.zpowers (x 2) ∧ p.2 ∈ Subgroup.closure {x 0, x 1}) ∧ ⟪R.π (s.map fun p => p.1 * p.2).prod u, v⟫ ≠ 0
def w802107 : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (r : ℕ) [Fact r.Prime],
  (∀ (x : Fin 3 → Fin 3 → ℚ_[r] → G) (S : Subgroup G), IsClosed (S : Set G) → (∀ i j, i ≠ j → Continuous (x i j) ∧ ∀ a b,
    x i j (a + b) = x i j a * x i j b ∧ ∀ k, k ≠ i → k ≠ j → x i j a * x j k b * (x i j a)⁻¹ * (x j k b)⁻¹ = x i k (a * b)) → x 0 1 1 ∈ S → x 1 2 1 ∈ S →
    x 2 0 (r : ℚ_[r])⁻¹ ∈ S → ∀ i j a, i ≠ j → x i j a ∈ S) ∧ ∀ (R : v208099 G) v a g, Continuous (R.π · v) → R.π a v = v →
      Tendsto (fun m : ℕ => a ^ m * g * (a ^ m)⁻¹) atTop (𝓝 1) → R.π g v = v
def w507658 : Prop := ∀ (K : Type) [Field K] [CharZero K] n (E F H : w427199 n K), IsNilpotent E → IsNilpotent F → E * F - F * E = H →
  let x := fun A : w427199 n K => IsNilpotent.exp A
  (Commute H E → Commute H F → IsNilpotent H ∧ x E * x F = x F * x E * x H) ∧ (H * E - E * H = (2 : K) • E →
    H * F - F * H = -((2 : K) • F) → ⨆ m : ℤ, Module.End.eigenspace H.mulVecLin m = ⊤ ∧ ∀ (t : K) (m : ℤ) v, t ≠ 0 →
      H *ᵥ v = (m : K) • v → (x (t • E) * x (-t⁻¹ • F) * x (t • E) * (x (-E) * x F * x (-E))) *ᵥ v = t ^ m • v)
section
variable (D : w063846) {r : ℕ} [Fact r.Prime]
def w959722 (Z : w295602 D.n ℚ_[r]) : w427199 D.n ℚ_[r] := IsNilpotent.exp (ad D.L ℚ_[r] Z)
structure w831177 (Z : Fin 3 → Fin 3 → w295602 D.n ℚ_[r]) (a : w295602 D.n ℚ_[r]) : Prop where
  rel : ∀ i j, i ≠ j → ad D.L _ (Z i j) ^ 3 = 0 ∧ ad D.L _ (Z i j) ^ 2 *ᵥ Z j i = -((2 : ℚ_[r]) • Z i j) ∧ ∀ k, k ≠ i → k ≠ j →
    ad D.L _ (Z i j) *ᵥ Z j k = Z i k ∧ ad D.L _ (Z i j) *ᵥ Z i k = 0 ∧ ad D.L _ (Z i j) *ᵥ Z k j = 0
  all : ∀ W : Submodule ℚ_[r] (w295602 D.n ℚ_[r]), Z 0 1 ∈ W → (∀ b, ∀ w ∈ W, ad D.L _ b *ᵥ w ∈ W) → W = ⊤
  w133764 : (minpoly ℚ_[r] (ad D.L _ a)).Separable ∧ ad D.L _ a *ᵥ ad D.L _ (Z 0 1) *ᵥ Z 1 0 = 0 ∧
    ∀ b b', ad D.L _ a *ᵥ b = 0 → ad D.L _ a *ᵥ b' = 0 → ad D.L _ b *ᵥ b' = 0
end
def w897891 : Prop := ∀ D₀, v699051 D₀ → w472791 D₀ → ∃ (r : ℕ) (_ : Fact r.Prime), 16 ≤ r ∧ ∀ n, ∃ c : ℕ, ∀ D ι X, v699051 D → D.n ≤ n →
  w748115 D₀ D ι X X → ∃ Z a, w831177 D (r := r) Z a ∧ ∀ g ∈ Algebra.adjoin ℤ_[r] (Set.range fun p : Fin 3 × Fin 3 => ad D.L ℚ_[r] (Z p.1 p.2)),
    ∀ i j, ‖g i j‖ ≤ (X + 2) ^ c
def w971083 : Prop := ∀ (D : w063846) (r : ℕ) [Fact r.Prime] (S : Submonoid (w427199 D.n ℚ_[r])) (N : Set (w295602 D.n ℚ_[r])),
  (∀ Z ∈ N, IsNilpotent (ad D.L _ Z) ∧ ∀ t : ℚ_[r], w959722 D (t • Z) ∈ S) → (∀ W, Lie.Sub D.L W → (∀ Z ∈ N, Z ∈ W) → W = ⊤) →
    ∃ ε > 0, ∀ g, Lie.v298013 D.L g → E.w625294 ε g 1 → g ∈ closure (S : Set (w427199 D.n ℚ_[r]))
def v692238 : Prop := ∀ (D : w063846) (M : ℕ) (τ : w427199 D.n ℚ), v699051 D → 0 < M → D.v463352 D τ → (∃ x ∈ D.X, w039537 τ x = x) → ¬ IsOfFinOrder τ →
  w997872 D ⊆ closure (w093127 '' Submonoid.closure (insert τ (w277309 '' D.w499190 M)))
def w734377 : Prop := v508713 → w476069.w856916 → v692238
def w565871 : Prop := ∀ (D : w063846) (r : ℕ) [Fact r.Prime] Z a (S : Subgroup (GL (Fin D.n) ℚ_[r])), v699051 D → 3 < r → w831177 D Z a →
  IsClosed (S : Set (GL (Fin D.n) ℚ_[r])) → (∀ i j (t : ℚ_[r]) g, i ≠ j → g.1 = w959722 D (t • Z i j) → g ∈ S) →
  (∀ s ∈ S, ∀ Y g, IsNilpotent (ad D.L _ Y) → g.1 = w959722 D Y → Tendsto (fun m : ℕ => s ^ m * g * (s ^ m)⁻¹) atTop (𝓝 1) → g ∈ S) →
    (∃ j, ∀ γ ∈ D.w499190 (3 * r ^ j), ∃ g ∈ S, g.1 = E.v734540 (w277309 γ)) ∧
      w997872 D ⊆ closure (w093127 '' {α ∈ E.w265173 D r 3 | ∃ g ∈ S, g.1 = E.v734540 α})
def w978277 : Prop := w507658 → w971083 → E.w589770 → v692238 → w565871
def w329354 : Prop := w139441 fun c D X => ∃ (p : ℕ → w295602 D.n ℝ) (m : ℕ → ℕ), (∀ y ∈ D.X, ∃ γ ∈ D.w499190 3, ∃ i, 0 < m i ∧ w056596 D 1 (v089970 γ y) (p i)) ∧
  (∀ i, p i ∈ D.X ∧ ∀ y, w056596 D 1 y (p i) → m i ≤ {γ ∈ D.w499190 3 | w056596 D c (v089970 γ y) (p i)}.encard) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ (X + 2) ^ c
def w207478 : Prop := w738794 → v508713 → w181703 → w879153 → w264673 → w260610 → w135490 → w007165 → w214240 → w250492 → w802107 → w507658 → w897891 → E.w416950 → w565871 → w329354 → w158966

structure w892023 (D : w063846) (J : w295602 D.n ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (e f : ι → w295602 D.n ℂ) : Prop where
  det : A.det ≠ 0 ∧ J ∈ D.X
  rel : ∀ i j, ad D.L ℂ (ad D.L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ ad D.L ℂ (ad D.L ℂ (e j) *ᵥ f j) *ᵥ f i = -(A i j • f i) ∧
    (i ≠ j → ad D.L ℂ (e i) *ᵥ f j = 0)
  w115587 : ∀ i, e i ≠ 0 ∧ ∃ c : ℂ, (N.w456816 D J).map ofReal *ᵥ star (e i) = c • f i
  gen : ∀ W, Lie.Sub D.L W → (∀ i, e i ∈ W ∧ f i ∈ W) → W = ⊤
def w686675 : Prop := ∀ D J m (A : w427199 m ℤ) e f, w892023 D J A e f → ∃ e' f', w892023 D J A e' f' ∧
  ∀ i, ad D.L ℂ (v337716 J) *ᵥ e' i = 0 ∨ ad D.L ℂ (v337716 J) *ᵥ e' i = I • e' i
def w559070 (D : w063846) (g : w427199 D.n ℝ) : Prop := ∀ (m : ℕ) (W : Submodule ℂ ((Fin m → Fin D.n) → ℂ)),
  (∀ h ∈ w997872 D, ∀ w ∈ W, w964983.G.w687699 (Fin m) (h.map ofReal) *ᵥ w ∈ W) → ∀ w ∈ W, w964983.G.w687699 (Fin m) (g.map ofReal) *ᵥ w ∈ W
def w355281 : Prop := ∀ (D : w063846) (α : w427199 D.n ℚ) (q : ℕ), D.v463352 D α → q.Coprime 3 → IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → w559070 D (w093127 α)
def w538605 : Prop := ∀ D J m (A : w427199 m ℤ) e f, w892023 D J A e f → ∀ g, w379299 D g → w559070 D g → g ∈ w997872 D
def w444986 : Prop := v508713 → w355281
def w178750 : Prop := v508713 → w686675 → w538605

end w581521.w926680
