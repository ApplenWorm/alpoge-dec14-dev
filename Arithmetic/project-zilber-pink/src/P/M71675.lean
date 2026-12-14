module
public import P.M09036
public import P.M19182
public import P.M52273
public import P.M29208
public import P.M45971
public import P.M66326
public import P.M60849

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

def w354439 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : w178017 L) (sc : w816080) (g : w566519), w.w451918 c sc g → ∀ (w501155 : L ≃ₐ[ℚ] L),
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → v088177 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).w098372 (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.w514595 sc w501155 (q α) (S α).w321324) (R D ε : ℝ), w.w839363 J R D ε → 1 ≤ R → R ≤ sc.G →
      D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset (v921748 L)), (∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T) →
    ∀ (π : v921748 L → 𝓞 L) (𝔫 : v921748 L → Ideal (𝓞 L)), (∀ p ∈ Ps, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ sc.T ∧ NumberField.house ((π p : L)⁻¹) ≤ sc.T ∧ 𝔫 p ≠ ⊥ ∧
      𝔫 p ≤ Ideal.span {π p} ∧
      ∀ α, sc.T ^ c * ((Ideal.absNorm (𝔫 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → v921748 L → ℝ) (w282358 : v921748 L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ w282358 p) →
      (∀ p, 0 ≤ w282358 p) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (w052507 : σ → Type) [∀ α, Fintype (w052507 α)] [∀ α, Nonempty (w052507 α)] [∀ α, DecidableEq (w052507 α)],
      (∀ α, Real.log (Fintype.card (w052507 α)) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, w131897 → w778835 w.D (q k.1)) (Rx : ∀ k : σ × Fin N, w131897 → w052507 k.1),
      w369767 (fun o k => (X k o, Rx k o)) →
    ∀ ν : w.v001272, ν.supp = Ps →
      (∀ p ∈ Ps, ν.n p = (w.v485645 p).v885041 (w381257 Finset.univ fun k : σ × Fin N =>
        (s k.1 p).toNNReal • w851296 w.W
          (fun o => (Ideal.Quotient.mk (𝔫 p) (w.w623945 w501155 (X k) o), w847494 (Ω k.1) (X k o), Rx k o)))) →
    ∃ y : w.W.M.F, w.IsRat y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.v377735 (fun k : σ × Fin N => J k.1) X) ≤
        4 * w.w809109 * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.w664959 ν y ≤ N * (D - ∑ p ∈ Ps, w.w866283 p * ∑ α, ((S α).w464261 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
          400 * w.w809109 * ε * w282358 p * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def w327258 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : w178017 L) (sc : w816080) (g : w566519), w.w451918 c sc g →
    ∀ (p : v921748 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (S : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → v088177 g), (∀ α i, (S α).φ i = 1) →
      (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (S (none, τ)).f i = (S (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (S (none, τ)).f i = (S (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (S (none, τ')).f i = (S (some (.inr j), τ')).f i) →
    ∀ (N : ℕ) [NeZero N] (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
      (X : w131897 → w778835 w.D N) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772),
      (Fintype.card w743383 : ℝ) ≤ Real.exp sc.T → (Fintype.card w700772 : ℝ) ≤ Real.exp sc.T →
      w369767 (fun o => (X o, T₀ o, T₁ o)) →
    ∀ (w340002 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (w340002 γ)] (U : ∀ γ, w131897 → w778835 w.D (w340002 γ)),
      (∀ γ, w369767 (U γ)) → (∀ a, w704569 (U (.inl a)) T₀) → (∀ b, w704569 (U (.inr b)) T₁) →
      (∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ w340002 γ ∧ (Fintype.card w.D : ℝ) * Real.log (w340002 γ) ≤ sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
        w.w356504 P sc.n (sc.τ / 4) E (fun γ => w.w623945 1 (U γ))) →
      (w340002 (.inr j) : ℝ) * sc.T ^ c ≤ N → (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T →
    ∀ (u u' : 𝓞 L), p.1.ι (τ • u) = 0 → p.1.ι (τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : w131897 → 𝓞 L), Loc V₀ → Loc V₀' →
      v780494 (fun o => V₀ o ≠ w.w623945 1 X o + u * w.w623945 1 (U (.inr j)) o) ≤ sc.τ / 4 →
      v780494 (fun o => V₀' o ≠ w.w623945 1 X o + u' * w.w623945 1 (U (.inr j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.w937997 sc (fun i => (S i).w321324) (fun α => α.elim V₀ fun γ => w.w623945 1 (U γ)) x →
      w.w937997 sc (fun i => (S i).w321324) (fun α => α.elim V₀' fun γ => w.w623945 1 (U γ)) x' →
      dist ((w.v485645 p).v885041 (g.β.toNNReal • x)) ((w.v485645 p).v885041 (g.β.toNNReal • x')) ≤ g.β / sc.T

def w782170 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : w178017 L) (sc : w816080) (g : w566519), w.w451918 c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (iA w563421 : κ → ℕ), (∀ α, iA α ≤ w563421 α ∧ w563421 α ≤ g.K) →
    ∀ (S : κ → v088177 g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
      (∀ α i, iA α ≤ i → (S α).f i = 0) →
    ∀ (q : κ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α) →
    ∀ (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324)),
    ∀ (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)],
      (∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T) →
    ∀ (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α), w369767 (fun o α => (X α o, V α o)) →
    ∀ (Ps : Finset (v921748 L)), (∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
      w.w809109 < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
      ∀ α, 16 * Real.exp ((w563421 α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)) →
    ∀ (s : κ → v921748 L → ℝ), (∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T) →
    ∃ (w223361 : Type) (_ : Fintype w223361) (_ : DecidableEq w223361) (Z : w131897 → w223361) (w421579 : w.W.M.F),
      w369767 (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ w521195 w421579 ∧ v050344 Z w421579 ∧ w225675 w421579 ≤ sc.T ^ 4 ∧
      w.v090508 w421579 (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹ ∧
      ∀ p ∈ Ps, (w.v485645 p).b ((w.w551967 J X ⊞₂ w421579) ⊞₂ w851296 w.W (fun o α => V α o))
          ((w.v485645 p).v885041 (w392675 w.W (fun α o => (p.1.ι (w.w623945 1 (X α) o), V α o))
            (fun α => (s α p).toNNReal))) ≤
        ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
          200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def w937835 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  w135404 L → w416668 L → w796216 L → w354439 L → w327258 L → w782170 L →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → w536640 (w761053 L) (w844987 L) δ

end w883580.Field.v690086
