module

public import P.M91343
public import P.M48861
public import P.M03106

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w903466 w357961.w080701 w731463

variable {w : w178017} {sc : w816080} {g : w566519} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → v088177 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.w514595 sc (q α) (S α).w321324} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

theorem w512405 (ST : w621322 w sc g S hi q J P s cS)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (Y' : ∀ α, w131897 → ZMod (ST.D α * ST.h ^ 2)) (hY' : ∀ α, w369767 (Y' α))
    (W : w131897 → ∀ α, ZMod (ST.h * ST.D α)) (B : w036615) (hB : B.Is W) :
    -(∑ α, s α * w604244 sc.n (w775606 g (S α) (hi α) (s α) P (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.w454187.e * sc.T ^ 2)) ≤
      w530770 (w.w664843 ST.w121925 (fun α => (s α).toNNReal) Y') (B.v480196 w.A.tow058570) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have hs0 : ∀ α, 0 ≤ s α := fun α => (hs α).elim (fun h => h.ge)
    (fun h => le_trans (div_nonneg g.w751549.le (by linarith)) h.1)
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hk : Setoid.ker W = B.v910903 := hB
  have htop : B.top w.A.tow058570 = w851296 w.A.tow058570 W := by
    rw [w036615.top, w851296, hk]
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.2.one_lt.le
  have w790002 : (1 : ℝ) ≤ (P : ℝ) * sc.T ^ 41 := one_le_mul_of_one_le_of_one_le hP1 (one_le_pow₀ (by linarith))
  have hfac : ∀ α, Real.log ((ST.h : ℝ) * ST.D α) ≤ sc.T := by
    intro α
    have hpos : (0 : ℝ) < (ST.h : ℝ) * ST.D α := by
      have h1 : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ST.h)
      have h2 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.D α))
      positivity
    have hle : (ST.h : ℝ) * ST.D α ≤ q α :=
      calc (ST.h : ℝ) * ST.D α = (ST.h * ST.D α) * 1 := by ring
        _ ≤ (ST.h * ST.D α) * ((P : ℝ) * sc.T ^ 41) := by gcongr
        _ = (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.w261954 α
    exact (Real.log_le_log hpos hle).trans ((hq α).trans hz)
  have hcard : Real.log (Fintype.card (∀ α, ZMod (ST.h * ST.D α))) ≤ Fintype.card σ * sc.T := by
    rw [Fintype.card_pi]
    simp only [ZMod.card, Nat.cast_prod, Nat.cast_mul]
    rw [Real.log_prod]
    · calc ∑ α, Real.log ((ST.h : ℝ) * ST.D α) ≤ ∑ _α : σ, sc.T := Finset.sum_le_sum fun α _ => hfac α
        _ = Fintype.card σ * sc.T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro α _
      exact mul_ne_zero (by exact_mod_cast NeZero.ne ST.h) (by exact_mod_cast NeZero.ne (ST.D α))
  have w229375 : w225675 (B.top w.A.tow058570) ^ 2 ≤ ST.w454187.T ^ 2 := by
    rw [htop, w761826 hB.v807956, ST.w491744.2.2.2.2]
    calc _ ≤ Real.log (Fintype.card (∀ α, ZMod (ST.h * ST.D α))) := w340130 hB.v807956
      _ ≤ Fintype.card σ * sc.T := hcard
      _ ≤ sc.T * sc.T := by gcongr
      _ ≤ (2 * sc.T) ^ 2 := by nlinarith
  have key := w.w425618 ST.w121925 hs' Y' hY' B w229375
  have hsum : ∑ α, (((s α).toNNReal : ℝ≥0) : ℝ) * w604244 ST.w454187.n (w775606 g (S α) (hi α) (s α) P (s α) 1) =
      ∑ α, s α * w604244 sc.n (w775606 g (S α) (hi α) (s α) P (s α) 1) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hs0 α), ST.w491744.2.1]
  have w033666 : (Fintype.card σ : ℝ) * s₀ * (100 * ST.w454187.e * ST.w454187.T ^ 2) =
      Fintype.card σ * s₀ * (400 * ST.w454187.e * sc.T ^ 2) := by
    rw [ST.w491744.2.2.2.2]; ring
  rw [hsum, w033666] at key
  linarith

end w883580
