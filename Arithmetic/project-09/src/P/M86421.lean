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

theorem w183432.w404640 (h : w183432 v π) (r : ρ) : 0 ≤ ∑ i, π r i := sum_nonneg fun i _ => h.nonneg r i

theorem w183432.w807770 (h : w183432 v π) (r : ρ) : ∑ i, π r i ≤ 1 :=
  h.total ▸ single_le_sum (f := fun r => ∑ i, π r i) (fun r _ => h.w404640 r) (mem_univ r)

theorem w183432.v815630 (h : w183432 v π) (r : ρ) (i : κ) : π r i ≤ 1 :=
  (single_le_sum (fun i _ => h.nonneg r i) (mem_univ i)).trans (h.w807770 r)

theorem w183432.w654563 (h : w183432 v π) (β : κ → ℝ) : ∑ i, (∑ r, π r i) * β i ≤ ∑ i, |β i| := by
  refine sum_le_sum fun i _ => ?_
  have h0 (i : κ) : 0 ≤ ∑ r, π r i := sum_nonneg fun r _ => h.nonneg r i
  have h1 : ∑ r, π r i ≤ 1 := by
    rw [← h.total, sum_comm]
    exact single_le_sum (f := fun i => ∑ r, π r i) (fun i _ => h0 i) (mem_univ i)
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (h0 i)).trans (mul_le_of_le_one_left (abs_nonneg _) h1)

theorem w183432.w949211 (h : w183432 v π) :
    w082968 v π - w046113 π ≤ ∑ r, ∑ i, (abs (Real.log |(v r i : ℝ)|) + 1) := by
  have h1 : 0 ≤ w046113 π := sum_nonneg fun r _ => Real.negMulLog_nonneg (h.w404640 r) (h.w807770 r)
  refine (sub_le_self _ h1).trans (sum_le_sum fun r _ => sum_le_sum fun i _ => add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (h.nonneg r i)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (h.v815630 r i))
  · linarith [Real.negMulLog_le_one_sub_self (h.nonneg r i), h.nonneg r i]

theorem w530714 {ν : ρ → ℝ} (h0 : ∀ r, 0 ≤ ν r) (h1 : ∑ r, ν r = 1)
    (h : Real.log (Fintype.card ρ) ≤ ∑ r, Real.negMulLog (ν r)) (r : ρ) : Fintype.card ρ * ν r = 1 := by
  have hb : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast Fintype.card_pos_iff.2 ⟨r⟩
  set b : ℝ := (Fintype.card ρ : ℝ) with w860044
  by_contra hr
  have hlt : ∑ r, Real.negMulLog (b * ν r) < ∑ r, (1 - b * ν r) :=
    sum_lt_sum (fun r _ => Real.negMulLog_le_one_sub_self (mul_nonneg hb.le (h0 r)))
      ⟨r, mem_univ r, Real.negMulLog_lt_one_sub_self (mul_nonneg hb.le (h0 r)) hr⟩
  simp only [Real.negMulLog_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, h1, sum_const, card_univ,
    nsmul_eq_mul, ← w860044] at hlt
  rw [Real.negMulLog] at hlt
  nlinarith [mul_le_mul_of_nonneg_left h hb.le]

theorem w654589 (h : w183432 v π) (b : ℝ) :
    w082968 v (fun r i => b * π r i) = b * (w082968 v π - Real.log b) := by
  have h1 : ∑ r, ∑ i, π r i * Real.negMulLog b = Real.negMulLog b := by
    simp only [← sum_mul, h.total, one_mul]
  simp only [w082968, Real.negMulLog_mul, sum_add_distrib, h1, mul_assoc, ← mul_sum]
  rw [Real.negMulLog]
  ring

theorem w064435 : Continuous (w046113 : (ρ → κ → ℝ) → ℝ) := by
  unfold w046113
  fun_prop

theorem w694808 (v : Matrix ρ κ ℤ) : Continuous fun π : ρ → κ → ℝ => w082968 v π := by
  unfold w082968
  fun_prop

theorem w452846 (u : Ultrafilter α) {π : α → ρ → κ → ℝ} (h : ∀ᶠ p in u, w183432 v (π p)) :
    ∃ π₀, w183432 v π₀ ∧ Tendsto π u (𝓝 π₀) := by
  obtain ⟨π₀, -, hπ⟩ := (isCompact_Icc (a := (0 : ρ → κ → ℝ)) (b := 1)).ultrafilter_le_nhds (u.map π)
    (le_principal_iff.2 (h.mono fun p hp => ⟨fun r i => hp.nonneg r i, fun r i => hp.v815630 r i⟩))
  have hπ' : Tendsto π u (𝓝 π₀) := hπ
  have he (r : ρ) (i : κ) : Tendsto (fun p => π p r i) u (𝓝 (π₀ r i)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hπ' r) i
  refine ⟨π₀, ⟨fun r i => ge_of_tendsto (he r i) (h.mono fun p hp => hp.nonneg r i), fun r i w573381 => ?_, ?_⟩, hπ'⟩
  · exact tendsto_nhds_unique (he r i) (tendsto_const_nhds.congr' (h.mono fun p hp => (hp.supp r i w573381).symm))
  · exact tendsto_nhds_unique (tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun i _ => he r i)
      (tendsto_const_nhds.congr' (h.mono fun p hp => hp.total.symm))

theorem w063460 (u : Ultrafilter α) {π : α → ρ → κ → ℝ} {L : α → ℝ} (hL : Tendsto L u atTop) {K : ℝ}
    (h : ∀ᶠ p in u, w183432 v (π p) ∧ L p * (Real.log (Fintype.card ρ) - w046113 (π p)) ≤ K) :
    ∃ w : Matrix ρ κ ℝ, w492976 v (fun i => ∑ r, w r i) w ∧
      (∀ i, Tendsto (fun p => (Fintype.card ρ : ℝ) * ∑ r, π p r i) u (𝓝 (∑ r, w r i))) ∧
      Tendsto (fun p => Fintype.card ρ * (w082968 v (π p) - w046113 (π p))) u (𝓝 (w082968 v w)) := by
  obtain ⟨π₀, h₀, hπ⟩ := w452846 u (h.mono fun p hp => hp.1)
  have hH : Tendsto (fun p => w046113 (π p)) u (𝓝 (w046113 π₀)) := (w064435.tendsto π₀).comp hπ
  have w463900 : Real.log (Fintype.card ρ) ≤ w046113 π₀ := by
    have hK : Tendsto (fun p => K / L p) u (𝓝 0) := tendsto_const_nhds.div_atTop hL
    refine sub_nonpos.1 (le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hH) hK ?_)
    filter_upwards [h, hL.eventually_gt_atTop 0] with p hp hp0
    exact (le_div_iff₀' hp0).2 hp.2
  have hu := w530714 h₀.w404640 h₀.total w463900
  have w004413 : w046113 π₀ = Real.log (Fintype.card ρ) := by
    have (r : ρ) : Real.negMulLog (∑ i, π₀ r i) = (∑ i, π₀ r i) * Real.log (Fintype.card ρ) := by
      rw [Real.negMulLog, eq_inv_of_mul_eq_one_right (hu r), Real.log_inv]
      ring
    simp only [w046113, this, ← sum_mul, h₀.total, one_mul]
  refine ⟨fun r i => Fintype.card ρ * π₀ r i, ⟨fun r i => mul_nonneg (Nat.cast_nonneg _) (h₀.nonneg r i),
    fun r i w573381 => by rw [h₀.supp r i w573381, mul_zero], fun r => by rw [← mul_sum, hu r], fun _ => rfl⟩, fun i => ?_, ?_⟩
  · rw [← mul_sum]
    exact (tendsto_finsetSum _ fun r _ => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hπ r) i).const_mul _
  · rw [w654589 h₀, ← w004413]
    exact ((((w694808 v).tendsto π₀).comp hπ).sub hH).const_mul _

end w357961.v174784.w585881
