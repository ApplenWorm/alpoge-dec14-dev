module

public import P.M09698
public import P.M67785
public import P.M41428
public import P.M20235

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

variable {w : w883580.w178017}

theorem w960670 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (u v : w889322 w Γ)
    (v₁ : w889322 w Δ) (K : ℝ≥0) {δ₁ δ₂ δ₃ w009972 : ℝ} (h₁ : Le act u (w889322.w780036 K) δ₁)
    (h₂ : Le act v v₁ δ₂) (h₃ : v477383.w117493 (v477383.w145985 1 v) ≤ δ₃)
    (h₄ : ∀ X : w131897 → Γ, w369767 X → w530770 (u.Y X) (w851296 w.A.tow058570 X) - w009972 ≤ w530770 (u.Y X) (v.Y X)) :
    Le act u (w889322.smul K v₁)
      (δ₁ + K * δ₂ + 2 * √(2 * K * w009972 + 2 * K * δ₃ * v477383.w117493 u + (K : ℝ) ^ 2 * δ₃ ^ 2)) := by
  have hA := v477383.v637389 (v477383.w196144 h₂ K) h₁
  have hC := v477383.w920738 hA K
  have hR := v477383.w958393 hC (w241133.w317564 v₁ K)
  have hL := v477383.w257263 hR (w241133.w729195 u v K h₃ h₄)
  exact v477383.w879698 hL (le_of_eq (by ring))

end w920300.Filter
