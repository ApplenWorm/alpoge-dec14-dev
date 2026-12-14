module
public import P.M24752

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

theorem w111917.mono {c c' : ℕ} (hcc : c ≤ c') {sc : w816080} {g : w566519} (h : w111917 c' sc g) : w111917 c sc g := by
  obtain ⟨⟨he, hτ⟩, hK, w491383, w874779, w691213, w613119, hlo, w223238, hY⟩ := h
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w462571 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ w857782 hcc
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) w874779
    nlinarith
  have w420389 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ w320978 hcc
  have hpos : 0 < sc.T ^ c := pow_pos (by linarith) c
  refine ⟨⟨le_trans he (inv_anti₀ hpos w462571), hτ⟩, hK, w491383, le_trans w462571 w874779, le_trans w420389 w691213,
    le_trans w420389 w613119, hlo, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := w223238 P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  have : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ hpos w462571
  nlinarith

theorem w111917.w235050 {c : ℕ} {sc sc₁ : w816080} {g : w566519} (h : w111917 c sc g) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y) :
    w111917 c sc₁ g := by
  unfold w111917 w386538 at *
  rw [hω, hT, he, hτ, hlo, hY]
  exact h

theorem w839363.v479103 (w : w178017) {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.w514595 sc (q α) (a α)} {R D ε : ℝ}
    (h : w.w839363 J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := w945056 (∀ α, ZMod (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω => E ω α) hE
  exact le_trans (v622112.w285291 w.d hy.fin) hy.ht

theorem w178017.w514595.w763895 (w : w178017) {sc : w816080} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a)
    (h : a = b) : ∃ J' : w.w514595 sc q b, J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

theorem w839363.w991359 (w : w178017) {sc sc' : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.w514595 sc (q α) (a α)}
    {J' : ∀ α, w.w514595 sc' (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.w839363 J R D ε) :
    w.w839363 J' R D ε := by
  intro X hX
  have e : w.v377735 J' X = w.v377735 J X := by
    simp only [w178017.v377735, h]
  rw [e]
  exact hP X hX

end w883580
