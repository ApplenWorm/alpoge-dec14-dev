module
public import P.M83297
public import P.M02106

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

theorem w512405 (ST : w621322 w sc g w501155 S hi q J p s cS)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) {z : ℝ} (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (Y' : ∀ α, w131897 → w778835 w.D (ST.D α * ST.h ^ 2)) (hY' : ∀ α, w369767 (Y' α))
    (W : w131897 → ∀ α, w778835 w.D (ST.h * ST.D α)) (B : w036615) (hB : B.Is W) :
    -(∑ α, s α * w604244 sc.n (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.w454187.e * sc.T ^ 2)) ≤
      w530770 (w.w664843 ST.w121925 (fun α => (s α).toNNReal) Y') (B.v480196 w.W) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hs0 : ∀ α, 0 ≤ s α := fun α => (hs α).elim (fun h => h.ge)
    (fun h => le_trans (div_nonneg g.w751549.le (by linarith)) h.1)
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hc : w.w809109 ≤ ST.w454187.T := by
    have w754179 : w.w809109 ^ 10 ≤ sc.T ^ 3 := ST.w800205.2.2.2.2 ▸ ST.w812146.2.2.2
    rw [ST.w491744.2.2.2.2]
    by_contra hlt
    push_neg at hlt
    have w791868 : (0 : ℝ) ≤ 2 * sc.T := by linarith
    have hlt' : (2 * sc.T) ^ 10 < w.w809109 ^ 10 := pow_lt_pow_left₀ hlt w791868 (by norm_num)
    have h1 : sc.T ^ 3 ≤ sc.T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : sc.T ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
    linarith
  have hk : Setoid.ker W = B.v910903 := hB
  have htop : B.top w.W = w851296 w.W W := by
    rw [w036615.top, w851296, hk]
  have w857782 : (1 : ℝ) ≤ sc.T ^ 3 * sc.T ^ 41 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have hfac : ∀ α, (Fintype.card w.D : ℝ) * Real.log ((ST.h : ℝ) * ST.D α) ≤ sc.T := by
    intro α
    have hpos : (0 : ℝ) < (ST.h : ℝ) * ST.D α := by
      have h1 : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ST.h)
      have h2 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.D α))
      positivity
    have hle : (ST.h : ℝ) * ST.D α ≤ q α :=
      calc (ST.h : ℝ) * ST.D α = (ST.h * ST.D α) * 1 := by ring
        _ ≤ (ST.h * ST.D α) * (sc.T ^ 3 * sc.T ^ 41) := by gcongr
        _ = sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.w261954 α
    have w463900 := Real.log_le_log hpos hle
    have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left w463900 hd).trans ((hq α).trans hz)
  have hcard : Real.log (Fintype.card (∀ α, w778835 w.D (ST.h * ST.D α))) ≤ Fintype.card σ * sc.T := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_prod, Nat.cast_pow, Nat.cast_mul]
    rw [Real.log_prod]
    · calc ∑ α, Real.log (((ST.h : ℝ) * ST.D α) ^ Fintype.card w.D)
            = ∑ α, (Fintype.card w.D : ℝ) * Real.log ((ST.h : ℝ) * ST.D α) := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Real.log_pow]
        _ ≤ ∑ _α : σ, sc.T := Finset.sum_le_sum fun α _ => hfac α
        _ = Fintype.card σ * sc.T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro α _
      exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast NeZero.ne ST.h) (by exact_mod_cast NeZero.ne (ST.D α)))
  have w229375 : w225675 (B.top w.W) ^ 2 ≤ ST.w454187.T ^ 2 := by
    rw [htop, w761826 hB.v807956, ST.w491744.2.2.2.2]
    calc _ ≤ Real.log (Fintype.card (∀ α, w778835 w.D (ST.h * ST.D α))) := w340130 hB.v807956
      _ ≤ Fintype.card σ * sc.T := hcard
      _ ≤ sc.T * sc.T := by gcongr
      _ ≤ (2 * sc.T) ^ 2 := by nlinarith
  have key := w.w425618 ST.w121925 hc hs' Y' hY' B w229375
  have hsum : ∑ α, (((s α).toNNReal : ℝ≥0) : ℝ) * w604244 ST.w454187.n
        (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) =
      ∑ α, s α * w604244 sc.n (w775606 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hs0 α), ST.w491744.2.1]
  have w033666 : (Fintype.card σ : ℝ) * s₀ * (100 * ST.w454187.e * ST.w454187.T ^ 2) =
      Fintype.card σ * s₀ * (400 * ST.w454187.e * sc.T ^ 2) := by
    rw [ST.w491744.2.2.2.2]; ring
  rw [hsum, w033666] at key
  linarith

end w883580.Field.v690086
