module

public import P.M64137

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w585881
variable {ρ κ α : Type} [Fintype ρ] [Fintype κ]

structure w183432 (v : Matrix ρ κ ℤ) (π : ρ → κ → ℝ) : Prop where
  nonneg : ∀ r i, 0 ≤ π r i
  supp : ∀ r i, v r i = 0 → π r i = 0
  total : ∑ r, ∑ i, π r i = 1

def w046113 (π : ρ → κ → ℝ) : ℝ := ∑ r, Real.negMulLog (∑ i, π r i)

variable {v : Matrix ρ κ ℤ} {π : ρ → κ → ℝ}

theorem w183432.w404640 (h : w183432 v π) (r : ρ) : 0 ≤ ∑ i, π r i :=
  sum_nonneg fun i _ => h.nonneg r i

theorem w183432.w807770 (h : w183432 v π) (r : ρ) : ∑ i, π r i ≤ 1 :=
  (single_le_sum (f := fun r => ∑ i, π r i) (fun r _ => h.w404640 r) (mem_univ r)).trans
    h.total.le

theorem w183432.v815630 (h : w183432 v π) (r : ρ) (i : κ) : π r i ≤ 1 :=
  (single_le_sum (fun i _ => h.nonneg r i) (mem_univ i)).trans (h.w807770 r)

theorem w183432.w654563 (h : w183432 v π) (β : κ → ℝ) :
    ∑ i, (∑ r, π r i) * β i ≤ ∑ i, |β i| := by
  refine sum_le_sum fun i _ => ?_
  have h0 : 0 ≤ ∑ r, π r i := sum_nonneg fun r _ => h.nonneg r i
  have h1 : ∑ r, π r i ≤ 1 :=
    (sum_le_sum fun r _ => single_le_sum (fun i _ => h.nonneg r i) (mem_univ i)).trans h.total.le
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (β i)) h0,
    mul_le_of_le_one_left (abs_nonneg (β i)) h1]

theorem w183432.w949211 (h : w183432 v π) :
    w082968 v π - w046113 π ≤ ∑ r, ∑ i, (abs (Real.log |(v r i : ℝ)|) + 1) := by
  unfold w082968 w046113
  rw [← sum_sub_distrib]
  refine sum_le_sum fun r _ => ?_
  have := Real.negMulLog_nonneg (h.w404640 r) (h.w807770 r)
  have key : ∀ i (x : ℝ), π r i * x + Real.negMulLog (π r i) ≤ |x| + 1 := fun i x => by
    have := Real.negMulLog_le_one_sub_self (h.nonneg r i)
    have := mul_le_mul_of_nonneg_left (le_abs_self x) (h.nonneg r i)
    have := mul_le_of_le_one_left (abs_nonneg x) (h.v815630 r i)
    linarith [h.nonneg r i]
  linarith [sum_le_sum fun i (_ : i ∈ univ) => key i (Real.log |(v r i : ℝ)|)]

theorem w530714 {ν : ρ → ℝ} (h0 : ∀ r, 0 ≤ ν r) (h1 : ∑ r, ν r = 1)
    (h : Real.log (Fintype.card ρ) ≤ ∑ r, Real.negMulLog (ν r)) (r : ρ) :
    Fintype.card ρ * ν r = 1 := by
  by_contra w713276
  have hb : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨r⟩)
  have e : Real.negMulLog (Fintype.card ρ) = -Fintype.card ρ * Real.log (Fintype.card ρ) := rfl
  have hlt := sum_lt_sum
    (fun r _ => Real.negMulLog_le_one_sub_self (mul_nonneg hb.le (h0 r)))
    ⟨r, mem_univ r, Real.negMulLog_lt_one_sub_self (mul_nonneg hb.le (h0 r)) w713276⟩
  simp only [Real.negMulLog_mul, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h1,
    sum_const, card_univ, nsmul_eq_mul] at hlt
  linarith [mul_le_mul_of_nonneg_left h hb.le]

theorem w654589 (h : w183432 v π) (b : ℝ) :
    w082968 v (fun r i => b * π r i) = b * (w082968 v π - Real.log b) := by
  simp only [w082968, Real.negMulLog_mul]
  simp only [Real.negMulLog, mul_assoc, sum_add_distrib, ← sum_mul, ← mul_sum, h.total]
  ring

theorem w452846 (u : Ultrafilter α) {π : α → ρ → κ → ℝ}
    (h : ∀ᶠ p in u, w183432 v (π p)) : ∃ π₀, w183432 v π₀ ∧ Tendsto π u (𝓝 π₀) := by
  have hI : ∀ᶠ p in u, π p ∈ Set.Icc 0 1 :=
    h.mono fun p hp => ⟨fun r i => hp.nonneg r i, fun r i => hp.v815630 r i⟩
  obtain ⟨x, hx, ht⟩ :=
    (isCompact_Icc (a := (0 : ρ → κ → ℝ)) (b := 1)).ultrafilter_le_nhds' (u.map π) hI
  have hc : ∀ r i, Tendsto (fun p => π p r i) u (𝓝 (x r i)) := fun r i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ht r) i
  refine ⟨x, ⟨hx.1, fun r i w573381 => tendsto_nhds_unique (hc r i)
    (tendsto_const_nhds.congr' (h.mono fun p hp => (hp.supp r i w573381).symm)), tendsto_nhds_unique
    (tendsto_finsetSum univ fun r _ => tendsto_finsetSum univ fun i _ => hc r i)
    (tendsto_const_nhds.congr' (h.mono fun p hp => hp.total.symm))⟩, ht⟩

theorem w063460 (u : Ultrafilter α) {π : α → ρ → κ → ℝ} {L : α → ℝ}
    (hL : Tendsto L u atTop) {K : ℝ}
    (h : ∀ᶠ p in u, w183432 v (π p) ∧ L p * (Real.log (Fintype.card ρ) - w046113 (π p)) ≤ K) :
    ∃ w : Matrix ρ κ ℝ, w492976 v (fun i => ∑ r, w r i) w ∧
      (∀ i, Tendsto (fun p => (Fintype.card ρ : ℝ) * ∑ r, π p r i) u (𝓝 (∑ r, w r i))) ∧
      Tendsto (fun p => Fintype.card ρ * (w082968 v (π p) - w046113 (π p))) u
        (𝓝 (w082968 v w)) := by
  obtain ⟨π₀, hj, ht⟩ := w452846 u (h.mono fun p hp => hp.1)
  have hb : (0 : ℝ) ≤ Fintype.card ρ := Nat.cast_nonneg _
  have hle : Real.log (Fintype.card ρ) ≤ w046113 π₀ := by
    have := le_of_tendsto_of_tendsto (((by unfold w046113; fun_prop : Continuous
      fun f : ρ → κ → ℝ => Real.log (Fintype.card ρ) - w046113 f).tendsto π₀).comp ht)
      ((tendsto_const_nhds (x := K)).div_atTop hL)
      ((h.and (hL.eventually_gt_atTop 0)).mono fun p hp => (le_div_iff₀' hp.2).2 hp.1.2)
    exact sub_nonpos.1 this
  have w908846 := w530714 hj.w404640 hj.total hle
  generalize hbc : (Fintype.card ρ : ℝ) = b at hb hle w908846 ⊢
  have w023342 : b * w046113 π₀ = b * Real.log b := by
    rw [w046113, mul_sum]
    calc _ = ∑ r : ρ, Real.log b := sum_congr rfl fun r _ => by
          have := Real.negMulLog_mul b (∑ i, π₀ r i)
          have e : Real.negMulLog b = -b * Real.log b := rfl
          rw [w908846 r, Real.negMulLog_one] at this
          linear_combination -this - (∑ i, π₀ r i) * e + Real.log b * w908846 r
      _ = _ := by simp [hbc]
  refine ⟨fun r i => b * π₀ r i, ⟨fun r i => mul_nonneg hb (hj.nonneg r i),
    fun r i w573381 => by simp [hj.supp r i w573381], fun r => by simp only [← mul_sum]; exact w908846 r,
    fun i => rfl⟩,
    fun i => ?_, ?_⟩
  · simp only [← mul_sum]
    exact ((by fun_prop : Continuous fun f : ρ → κ → ℝ => b * ∑ r, f r i).tendsto π₀).comp ht
  · rw [w654589 hj, mul_sub, ← w023342, ← mul_sub]
    exact ((by unfold w082968 w046113; fun_prop : Continuous
      fun f : ρ → κ → ℝ => b * (w082968 v f - w046113 f)).tendsto π₀).comp ht

end w357961.v174784.w585881
