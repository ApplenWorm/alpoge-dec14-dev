module
public import P.M97387
public import P.M74610
public import P.M71675

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w740655 (c : ℕ) (w : w178017 L) {cp : v916385 w.toExt} {p : v921748 L} (S : w379801 w.tov166225 cp p) : Prop :=
  ∀ (sc : w816080) (g : w566519), w.w451918 c sc g → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
      (N : ℕ) [NeZero N] (w340002 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (w340002 γ)] (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002),
    ∀ (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → hi / lo ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      w696289.w875043 lo hi →
    ∀ (u u' : 𝓞 L), p.1.ι (w696289.τ • u) = 0 → p.1.ι (w696289.τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : w131897 → 𝓞 L), Loc V₀ → Loc V₀' →
      v780494 (fun o => V₀ o ≠ w.w623945 1 w696289.X o + u * w.w623945 1 (w696289.U (.inr w696289.j)) o) ≤ sc.τ / 4 →
      v780494 (fun o => V₀' o ≠ w.w623945 1 w696289.X o + u' * w.w623945 1 (w696289.U (.inr w696289.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.w937997 sc w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (w696289.U γ)) x →
      w.w937997 sc w696289.a (fun α => α.elim V₀' fun γ => w.w623945 1 (w696289.U γ)) x' →
      dist (S.v885041 (w696289.w056814.toNNReal • x)) (S.v885041 (w696289.w056814.toNNReal • x')) ≤ g.β / sc.T

def w810210 (c : ℕ) (w : w178017 L) {cp : v916385 w.toExt} {p : v921748 L} (S : w379801 w.tov166225 cp p) : Prop :=
  ∀ (sc : w816080) (g : w566519), w.w451918 c sc g → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (w681938 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → v088177 g), (∀ α i, (w681938 α).φ i = 1) →
      (∀ α i, (w681938 α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (w681938 (none, τ)).f i = (w681938 (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (w681938 (none, τ)).f i = (w681938 (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (w681938 (none, τ')).f i = (w681938 (some (.inr j), τ')).f i) →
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
      w.w937997 sc (fun i => (w681938 i).w321324) (fun α => α.elim V₀ fun γ => w.w623945 1 (U γ)) x →
      w.w937997 sc (fun i => (w681938 i).w321324) (fun α => α.elim V₀' fun γ => w.w623945 1 (U γ)) x' →
      dist (S.v885041 (g.β.toNNReal • x)) (S.v885041 (g.β.toNNReal • x')) ≤ g.β / sc.T

end w920300.v705012
