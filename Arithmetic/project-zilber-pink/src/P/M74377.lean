module
public import P.M83297
public import P.M52545
public import P.M48199
public import P.M33830

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {sc : w816080} {g : w566519} {w501155 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → v088177 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.w514595 sc w501155 (q α) (S α).w321324}
  {p : v921748 L} {s : σ → ℝ} {cS : ℕ}

theorem w025047 (ST : w621322 w sc g w501155 S hi q J p s cS)
    (w473158 : ∀ α, (S α).w098372 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (w994217 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, w131897 → w778835 w.D (ST.w166199 α)) (hU : w369767 fun ω α => U α ω)
    (Y : ∀ α, w131897 → w778835 w.D (ST.D α * ST.h ^ 2)) (hY : w369767 fun ω α => Y α ω)
    (Z : w131897 → ∀ α, w778835 w.D (q α)) (w512847 : w369767 Z) :
    w225675 ((w.w664843 ST.w173335 (fun α => (s α).toNNReal) U ⊞₂ w.w664843 ST.w121925 (fun α => (s α).toNNReal) Y) ⊞₂
            w392675 w.W (fun α ω => Z ω α) (fun α => (s α).toNNReal)) ≤
      10 * s₀ * √(Fintype.card σ * z) := by
  obtain ⟨h1, h2⟩ := w848227 ST w473158 hf hP hσ hs hs₀ w994217 hq hz U hU Y hY
  set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with w852056
  have hs' : ∀ α, (s' α : ℝ) ≤ s₀ := fun α => by
    exact_mod_cast Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hZ' : w369767 fun ω α => (fun α ω => Z ω α) α ω := w512847
  obtain ⟨w072843, hI⟩ := w834876.mp hZ'
  have hL : ∀ α, Loc (fun ω => Z ω α) := fun α => (w072843 α).1
  have hK : ∃ a : L, a ≠ 0 ∧ a ≠ 1 := ⟨2, two_ne_zero, by
    intro h
    have h2 : ((2 : ℕ) : L) = ((1 : ℕ) : L) := by exact_mod_cast h
    exact absurd (Nat.cast_injective h2) (by norm_num)⟩
  have w304552 : w225675 (w392675 w.W (fun α ω => Z ω α) s') ^ 2 ≤ (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
    rw [← w206583, w366109 w.W hK hI hL s' s']
    calc ∑ α, (s' α : ℝ) * s' α * H (fun ω => Z ω α) ≤ ∑ _α : σ, (s₀ : ℝ) * s₀ * z := by
          refine Finset.sum_le_sum fun α _ => ?_
          have hH : H (fun ω => Z ω α) = (Fintype.card w.D : ℝ) * Real.log (q α) := by
            rw [(w072843 α).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
          have w152520 : 0 ≤ H (fun ω => Z ω α) := by
            rw [hH]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
          have hss : (s' α : ℝ) * s' α ≤ s₀ * s₀ :=
            mul_le_mul (hs' α) (hs' α) (s' α).2 s₀.2
          exact mul_le_mul hss (hH ▸ hq α) w152520 (mul_nonneg s₀.2 s₀.2)
      _ = (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hm : w225675 (w392675 w.W (fun α ω => Z ω α) s') ≤ s₀ * √(Fintype.card σ * z) := by
    calc w225675 (w392675 w.W (fun α ω => Z ω α) s')
        = √(w225675 (w392675 w.W (fun α ω => Z ω α) s') ^ 2) := (Real.sqrt_sq (w603083 _)).symm
      _ ≤ √((s₀ : ℝ) ^ 2 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt w304552
      _ = s₀ * √(Fintype.card σ * z) := by
          rw [Real.sqrt_mul (sq_nonneg _)]
          congr 1
          exact Real.sqrt_sq s₀.2
  have w886000 : √(2 * Fintype.card σ * z) ≤ 2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hR : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg s₀.2 (Real.sqrt_nonneg _)
  have w722182 : (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ 2 * (s₀ * √(Fintype.card σ * z)) := by
    calc (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
          mul_le_mul_of_nonneg_left w886000 s₀.2
      _ = 2 * (s₀ * √(Fintype.card σ * z)) := by ring
  calc _ ≤ w225675 (w.w664843 ST.w173335 s' U ⊞₂ w.w664843 ST.w121925 s' Y) + w225675 (w392675 w.W (fun α ω => Z ω α) s') :=
        w357961.w080701.v645675.w342624 _ _
    _ ≤ (w225675 (w.w664843 ST.w173335 s' U) + w225675 (w.w664843 ST.w121925 s' Y)) + w225675 (w392675 w.W (fun α ω => Z ω α) s') := by
        gcongr; exact w357961.w080701.v645675.w342624 _ _
    _ ≤ 10 * s₀ * √(Fintype.card σ * z) := by linarith

end w883580.Field.v690086
