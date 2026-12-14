module
public import P.M74610
public import P.M91876
public import P.M07498
public import P.M49581
public import P.M75980
public import P.M70893

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w346046 (sc : w816080) (g : w566519) : ℕ := w280600 (g.β * sc.T ^ 2) sc.T

namespace w646399
variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)]
  (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002)

def R₀ : ℕ := ⌈2 * w696289.w056814 * sc.T ^ 4⌉₊ + 4

def w237649 : ℝ := w808611 sc.n w696289.b

def D₁ : ℝ := w217650 sc.n (w696289.b (none, w696289.τ)) (w696289.b (some (.inr w696289.j), w696289.τ))

def w915440 (t : ℝ) (A₀ : Finset (σ₀ ⊕ σ₁)) : ℝ :=
  t * ∑ τ', w604244 sc.n (w696289.b (some (.inr w696289.j), τ')) +
    ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((w696289.b (none, w696289.τ) m μ : ℝ) - w696289.b (some (.inr w696289.j), w696289.τ) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ', w604244 sc.n (w696289.b (some γ, τ'))

end w646399

structure w124944 {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
    {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)]
    (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) (F : Finset (𝓞 L)) where
  k : ℕ
  hk : k = ⌈sc.T ^ 60⌉₊
  cN : Fin k → ℤ
  w390399 : Function.Injective cN
  w802241 : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  w937919 : ∀ v, ((cN v : 𝓞 L)) ∉ F
  D : w904492.v999155 w.W.M k
  hg : ∀ v, D.g v = toF (w025540 ((cN v : 𝓞 L)))
  hR : ∀ v, D.R v = w696289.R₀
  err : ℝ
  w354834 : 0 ≤ err
  w595755 : err ≤ g.β ^ 2 * sc.T ^ 30
  w258738 : ∀ v, (k : ℝ) ^ 2 * w225675 (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * w696289.w237649 + err
  w973299 : (k : ℝ) ^ 2 * w696289.w237649 - 2 * k * w696289.D₁ - err ≤ w225675 (D.v565840.v892529 (0, 1)) ^ 2
  w350803 : D.v565840.v201174 ≤ k * w696289.D₁ + err
  w658930 : 3 * w225675 (D.v565840.v892529 (0, 1)) ≤ err
  w442460 : Real.sqrt w696289.w237649 ≤ g.β * sc.T ^ 3
  neg : ∀ w760178 : w036615, w225675 (w760178.top w.W) ^ 2 ≤ 3 * sc.T →
    -(k * w501510 sc.n w696289.b) - err / (g.β * sc.T ^ 2) ≤ ∑ v, w530770 (D.z v) (w760178.v480196 w.W)
  w685399 : ∀ u : 𝓞 L, (∀ v, w696289.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : w131897 → Θ), w369767 Z → ∀ κ : Θ → 𝓞 L,
      v780494 (fun o => κ (Z o) ≠ w696289.V none o + u * w696289.V (some (.inr w696289.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr w696289.j ∉ A₀ → (∀ γ ∈ A₀, w704569 (w696289.U γ) Z) →
      ∃ y : w.W.M.F, w327685 y (w346046 sc g) ∧ dist y (t.toNNReal • w851296 w.W Z) ≤ 3 ∧
        k * w696289.w915440 t A₀ - 2 * err ≤ D.v565840.w625229 (toF (w025540 (w696289.τ • u))) y (w346046 sc g)
  w899619 : ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : w131897 → Θ), w369767 Z → ∀ κ : Θ → 𝓞 L,
      v780494 (fun o => κ (Z o) ≠ w696289.V (some (.inr w696289.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr w696289.j ∉ A₀ → (∀ γ ∈ A₀, w704569 (w696289.U γ) Z) →
      ∃ y : w.W.M.F, w327685 y (w346046 sc g) ∧ dist y (t.toNNReal • w851296 w.W Z) ≤ 3 ∧
        k * w696289.w915440 t A₀ - 2 * err ≤ D.v565840.w625229 (w004295 (OnePoint.infty : OnePoint L)) y (w346046 sc g)
  w414014 : ∀ u : 𝓞 L, (∀ v, w696289.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : w131897 → 𝓞 L, Loc V₀ → v780494 (fun o => V₀ o ≠ w696289.V none o + u * w696289.V (some (.inr w696289.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.w937997 sc w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (w696289.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.v565840.v892529 ((((w696289.τ • u : 𝓞 L)) : L), 1)).w219048) (w696289.w056814.toNNReal • x) ≤
        g.β / sc.T ^ 9
  w937522 : ∀ x : w.W.M.F,
    w.w937997 sc (w696289.a ∘ @Equiv.swap _ (Classical.decEq _) (none, w696289.τ) (some (.inr w696289.j), w696289.τ)) w696289.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.v565840.v892529 (1, 0)).w219048) (w696289.w056814.toNNReal • x) ≤ g.β / sc.T ^ 9
  mean : ∀ q : L × L, q ≠ 0 → |(D.v565840.v892529 q).v463997| ≤ k * g.β / sc.T ^ 100

end w883580.Field.v690086
