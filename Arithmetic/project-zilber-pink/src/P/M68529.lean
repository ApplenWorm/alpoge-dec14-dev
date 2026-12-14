module
public import P.M44901
public import P.M63565

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w178017

theorem w451918.mono (w : w178017 L) {c c' : ℕ} (hcc : c ≤ c') {sc : w816080} {g : w566519} (h : w.w451918 c' sc g) :
    w.w451918 c sc g := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  exact ⟨w883580.w111917.mono hcc h.1, w819806.w635123 w h.2 w857782 hcc⟩

theorem w451918.w235050 (w : w178017 L) {c : ℕ} {sc sc₁ : w816080} {g : w566519} (h : w.w451918 c sc g)
    (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) : w.w451918 c sc₁ g := by
  unfold w178017.w451918 w178017.w819806 w111917 w386538 at *
  rw [hω, hT, he, hτ, hlo, hY]
  exact h

theorem w514595.w763895 (w : w178017 L) {sc : w816080} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc β q a) (h : a = b) : ∃ J' : w.w514595 sc β q b, J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

end w178017

theorem w839363.v479103 (w : w178017 L) {sc : w816080} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.w514595 sc β (q α) (a α)} {R D ε : ℝ}
    (h : w.w839363 J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := w945056 (∀ α, w778835 w.D (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω => E ω α) hE
  exact le_trans (Ext.w488754 _ hy.fin) hy.ht

theorem w839363.w991359 (w : w178017 L) {sc sc' : w816080} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.w514595 sc β (q α) (a α)}
    {J' : ∀ α, w.w514595 sc' β (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.w839363 J R D ε) :
    w.w839363 J' R D ε := by
  intro X hX
  have e : w.v377735 J' X = w.v377735 J X := by
    simp only [w178017.v377735, h]
  rw [e]
  exact hP X hX

end w883580.Field.v690086
