module
public import P.M51577
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import P.M58996

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w423174 {τ : ℝ} (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) : Real.binEntropy τ ≤ 3 * τ ^ ((3 : ℝ) / 4) := by
  rcases h₀.eq_or_lt with rfl | hτ
  · simp
  have w341115 : τ ^ ((3 : ℝ) / 4) = τ * τ ^ (-(1 : ℝ) / 4) := by
    rw [show (3 : ℝ) / 4 = 1 + (-(1 : ℝ) / 4) by norm_num, Real.rpow_add hτ, Real.rpow_one]
  have hneg : 0 < τ ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hτ _
  have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have w463900 : -Real.log τ ≤ 2 * τ ^ (-(1 : ℝ) / 4) := by
    have h := Real.log_le_sub_one_of_pos (x := τ ^ (-(1 : ℝ) / 4) / Real.exp 1) (by positivity)
    rw [Real.log_div hneg.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow hτ] at h
    have hd : τ ^ (-(1 : ℝ) / 4) / Real.exp 1 ≤ τ ^ (-(1 : ℝ) / 4) / 2 :=
      div_le_div_of_nonneg_left hneg.le (by norm_num) he
    nlinarith
  have hA : -(τ * Real.log τ) ≤ 2 * τ ^ ((3 : ℝ) / 4) := by
    rw [w341115]; nlinarith
  have hB : -((1 - τ) * Real.log (1 - τ)) ≤ τ := by
    rcases h₁.eq_or_lt with rfl | hlt
    · simp
    have h1 : 0 < 1 - τ := by linarith
    have h2 := Real.one_sub_inv_le_log_of_pos h1
    have h3 : (1 - τ) * (1 - (1 - τ)⁻¹) = -τ := by field_simp; ring
    nlinarith
  have hC : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    have := Real.rpow_le_rpow_of_exponent_ge hτ h₁ (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    simpa using this
  have w799057 : Real.binEntropy τ = -(τ * Real.log τ) + -((1 - τ) * Real.log (1 - τ)) := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog]; ring
  rw [w799057]; linarith

theorem w265178 {S τ' h : ℝ} (hS : 100 ≤ S) (w242663 : 0 ≤ τ') (hτ : τ' ≤ 5 * v918804 S) (hh₀ : 0 ≤ h)
    (hh : h ≤ S) : 4 * S * S * w001460 τ' h ≤ S⁻¹ ^ 4 := by
  have hSp : 0 < S := by linarith
  set u := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hSp
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have w240064 : S = u⁻¹ := by rw [hu, inv_inv]
  have w210116 : τ' ≤ 5 * u ^ 20 := by simpa [v918804, hu] using hτ
  have hr : τ' ^ ((3 : ℝ) / 4) ≤ 5 * u ^ 15 := by
    calc τ' ^ ((3 : ℝ) / 4) ≤ (5 * u ^ 20) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow w242663 w210116 (by norm_num)
      _ = 5 ^ ((3 : ℝ) / 4) * u ^ 15 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast u 20, ← Real.rpow_mul hu0.le]
        norm_num
      _ ≤ 5 * u ^ 15 := by
        gcongr
        calc (5 : ℝ) ^ ((3 : ℝ) / 4) ≤ 5 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 5 := Real.rpow_one 5
  have w125360 : τ' * h ≤ 5 * u ^ 19 := by
    calc τ' * h ≤ 5 * u ^ 20 * S := mul_le_mul w210116 hh hh₀ (by positivity)
      _ = 5 * u ^ 19 := by rw [w240064]; field_simp
  have w265392 : u ^ 19 ≤ u ^ 15 / 5 := by
    have : u ^ 4 ≤ 1 / 5 := by
      calc u ^ 4 ≤ (1 / 100) ^ 4 := by gcongr
        _ ≤ 1 / 5 := by norm_num
    have w147580 : 0 < u ^ 15 := by positivity
    calc u ^ 19 = u ^ 15 * u ^ 4 := by ring
      _ ≤ u ^ 15 * (1 / 5) := by gcongr
      _ = u ^ 15 / 5 := by ring
  have hx : 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h ≤ 16 * u ^ 15 := by nlinarith
  have hx0 : 0 ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h := by positivity
  have hk : w001460 τ' h ≤ u ^ 6 / 4 := by
    rw [w001460, Real.sqrt_le_left]
    · have h3 : u ^ 3 ≤ 1 / 256 := by
        calc u ^ 3 ≤ (1 / 100) ^ 3 := by gcongr
          _ ≤ 1 / 256 := by norm_num
      calc 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h ≤ 16 * u ^ 15 := hx
        _ = 16 * u ^ 3 * u ^ 12 := by ring
        _ ≤ 16 * (1 / 256) * u ^ 12 := by gcongr
        _ = (u ^ 6 / 4) ^ 2 := by ring
    · positivity
  calc 4 * S * S * w001460 τ' h ≤ 4 * S * S * (u ^ 6 / 4) := by gcongr
    _ = u ^ 4 := by rw [w240064]; field_simp

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w178017.w016761 (w : w178017) (P : Nat.Primes) {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, w849085 n (a α))
    {ϱ : ℝ} (w041845 : ∀ α m μ, (a α m μ : ℝ) ≤ ϱ) {E E' : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o)
    (w745764 : w369767 fun o α => E' α o) {τ' : ℝ} (w242663 : 0 ≤ τ') (hτ₁ : τ' ≤ 1) (hτ : ∀ α, v780494 (fun o => E α o ≠ E' α o) ≤ τ') :
    dist (w.v896483 P n a E) (w.v896483 P n a E') ≤ 4 * ϱ * Fintype.card σ * w001460 τ' (n * Real.log P) := by
  have hu := (w834876.1 hE).1
  have hu' := (w834876.1 w745764).1
  have w220495 : ∀ α, dist (w.v439092 P n (a α) (E α)) (w.v439092 P n (a α) (E' α)) ≤
      4 * ϱ * w001460 τ' (n * Real.log P) := by
    intro α
    have w729198 : 0 ≤ ϱ := le_trans (a α 0 0).2 (w041845 α 0 0)
    have w532320 : 0 ≤ w001460 τ' (n * Real.log P) := Real.sqrt_nonneg _
    unfold w178017.v439092
    split_ifs with h7
    · rw [(Core.w188693 _).dist_eq]
      have hm := w883580.Cone.w575372 (S := w.sys P h7) (ha α) (ϱ := ϱ.toNNReal)
        (fun μ _ => (Real.le_toNNReal_iff_coe_le w729198).2 (w041845 α 0 μ)) (hu α) (hu' α)
      rw [Real.coe_toNNReal _ w729198] at hm
      refine hm.trans ?_
      gcongr
      have hloc : Loc fun o => E α o - E' α o :=
        ((hu α).1.v908891 (hu' α).1).comp fun x : ZMod ((P : ℕ) ^ n) × ZMod ((P : ℕ) ^ n) => x.1 - x.2
      have hF := w304879 hloc 0
      have hpr : (v780494 fun o => E α o - E' α o ≠ 0) = v780494 fun o => E α o ≠ E' α o :=
        w063112.w262259 fun o => sub_ne_zero
      rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hF
      have h0 := w063112.w814336 (fun o => E α o ≠ E' α o)
      have h1 := w063112.w019106 (fun o => E α o ≠ E' α o)
      have hb := w423174 h0 h1
      have hr : (v780494 fun o => E α o ≠ E' α o) ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow h0 (hτ α) (by norm_num)
      have hl : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg _)
      rw [w001460]
      apply Real.sqrt_le_sqrt
      nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
    · rw [dist_self]; positivity
  calc dist (w.v896483 P n a E) (w.v896483 P n a E')
      ≤ ∑ α ∈ Finset.univ, dist (w.v439092 P n (a α) (E α)) (w.v439092 P n (a α) (E' α)) := w121177 _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * w001460 τ' (n * Real.log P) := Finset.sum_le_sum fun α _ => w220495 α
    _ = 4 * ϱ * Fintype.card σ * w001460 τ' (n * Real.log P) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Family

theorem w301022 {K : Type} [Field K] (W : w058570 K) {Γ : Type} {Z Z' : w131897 → Γ} (w512847 : Loc Z)
    (hZ' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) {τ' : ℝ} (w242663 : 0 ≤ τ')
    (hτ₁ : τ' ≤ 1) (hτ : v780494 (fun o => Z o ≠ Z' o) ≤ τ') :
    dist (w851296 W Z) (w851296 W Z') ≤ 2 * w001460 τ' (Real.log N) := by
  have hq : ∀ {A B : w131897 → Γ}, Loc A → Loc B → (Set.range A).ncard ≤ N → v780494 (fun o => A o ≠ B o) ≤ τ' →
      H (v908891 A B) - H B ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N := by
    intro A B hA hB w631487 hAB
    have hf := w956931 hA hB w631487
    have h0 := w063112.w814336 (fun o => A o ≠ B o)
    have h1 := w063112.w019106 (fun o => A o ≠ B o)
    have hb := w423174 h0 h1
    have hr : (v780494 fun o => A o ≠ B o) ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hAB (by norm_num)
    have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    nlinarith [mul_le_mul_of_nonneg_right hAB hl]
  have hswap : H (v908891 Z' Z) = H (v908891 Z Z') := by
    apply le_antisymm
    · exact w899499 (w512847.v908891 hZ') fun ω ω' h => by
        simp only [v908891, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
    · exact w899499 (hZ'.v908891 w512847) fun ω ω' h => by
        simp only [v908891, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have h1 := hq w512847 hZ' hN hτ
  have hτ' : v780494 (fun o => Z' o ≠ Z o) ≤ τ' := by
    rw [w063112.w262259 fun o => ne_comm]; exact hτ
  have h2 := hq hZ' w512847 hN' hτ'
  rw [hswap] at h2
  calc dist (w851296 W Z) (w851296 W Z') ≤ √(H (v908891 Z Z') - H Z') + √(H (v908891 Z Z') - H Z) := w626059 w512847 hZ'
    _ ≤ √(3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N) + √(3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N) :=
        add_le_add (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
    _ = 2 * w001460 τ' (Real.log N) := by rw [w001460]; ring

end w883580
