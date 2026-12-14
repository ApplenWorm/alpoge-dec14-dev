module

public import P.M45845
public import P.M16688
public import P.M10533

@[expose] public section

namespace w883580

open Real MeasureTheory Filter

theorem w812585.w950998 {𝒬 : Set ℕ} (h : w812585 𝒬) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in atTop, ∃ q ∈ 𝒬, x ^ A ≤ q ∧ (q : ℝ) ≤ x ^ B := by
  classical
  obtain ⟨B, c, hc, w000881⟩ := h A hA
  refine ⟨B, ?_⟩
  filter_upwards [w000881, eventually_ge_atTop 0] with x hx hx0
  by_contra w713276
  push Not at w713276
  rw [Finset.sum_eq_zero fun q hq => ?_] at hx
  · linarith
  obtain ⟨hq, w445647⟩ := Finset.mem_filter.1 hq
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hq
  exact ((w713276 q w445647 (Nat.ceil_le.1 h1)).not_ge
    ((Nat.le_floor_iff (rpow_nonneg hx0 B)).1 h2)).elim

theorem w442058 {x δ : ℝ} (hx : 1 ≤ x) (hδ : δ ≤ 1 / 2) :
    (25 / 12 + Real.log x) / x ≤ 49 / 12 * x ^ (-δ) := by
  have hx0 : 0 < x := by linarith
  have w463900 : Real.log x ≤ x ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div hx0.le (by norm_num)
  have w313712 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hnum : 25 / 12 + Real.log x ≤ 49 / 12 * x ^ (1 / 2 : ℝ) := by
    rw [div_div_eq_mul_div, div_one] at w463900
    linarith
  have hsub : x ^ (1 / 2 : ℝ) / x = x ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_sub_one hx0.ne']
    norm_num
  have hmono : x ^ (-(1 / 2) : ℝ) ≤ x ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc (25 / 12 + Real.log x) / x ≤ 49 / 12 * x ^ (1 / 2 : ℝ) / x :=
        div_le_div_of_nonneg_right hnum hx0.le
    _ = 49 / 12 * (x ^ (1 / 2 : ℝ) / x) := by ring
    _ ≤ 49 / 12 * x ^ (-δ) := by rw [hsub]; gcongr

theorem w475451 {x x' p : ℝ} (hp : 1 ≤ p) (hpx : p ≤ x) (hxx : x ≤ x') :
    w873176 (x / p) / x - w873176 (x' / p) / x' ≤
      (25 / 12 + Real.log x) / x := by
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : 1 ≤ x / p := (one_le_div hp0).2 hpx
  have h2 : 1 ≤ x' / p := (one_le_div hp0).2 (hpx.trans hxx)
  rw [w274622 h1, w274622 h2]
  have w502370 : Real.log (x / p) ≤ Real.log x := by
    rw [Real.log_div hx0.ne' hp0.ne']
    linarith [Real.log_nonneg hp]
  have hnn : 0 ≤ (25 / 12 + Real.log (x' / p)) / x' :=
    div_nonneg (by linarith [Real.log_nonneg h2]) (by linarith)
  have : (25 / 12 + Real.log (x / p)) / x ≤ (25 / 12 + Real.log x) / x :=
    div_le_div_of_nonneg_right (by linarith) hx0.le
  linarith

theorem w372340 {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (w800729 : w909312 sh) {𝒬 : Set ℕ} (w384668 : w812585 𝒬) {δ : ℝ} (hδ : 0 < δ) (w472162 : δ ≤ 1 / 2)
    (h : w238839 sh 𝒬 δ) : w598519 δ := by
  classical
  obtain ⟨A, hA1, hCB⟩ := h
  obtain ⟨B, hB⟩ := w384668.w950998 (by linarith : (0 : ℝ) < A)
  obtain ⟨C, hC⟩ := hCB B
  set F := w800729.2.2.toFinset with hF
  set M := ∑ p ∈ F, Real.log p with hM
  have w646646 : 0 ≤ M := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨Fintype.card Γ * C + M * (49 / 12), ?_⟩
  filter_upwards [hB, hC, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop ((F.sup id : ℕ) : ℝ)]
    with x hxB hxC hx2 hxF
  obtain ⟨q, w445647, w004919, w713750⟩ := hxB
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hxA : x ≤ x ^ A := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 hA1
  have hxq : x ≤ (q : ℝ) := hxA.trans w004919
  have w423175 : (2 : ℝ) ≤ q := hx2.trans hxq
  have hxx : x ≤ q * x := by nlinarith
  refine ⟨q * x, by nlinarith, fun S hS => ?_⟩
  have w142431 : Real.log (q * x / x) = Real.log q := by
    rw [mul_div_assoc, div_self hx0.ne', mul_one]
  rw [w142431]
  set b : ℕ → ℝ := fun p =>
    w873176 (x / p) / x - w873176 (q * x / p) / (q * x) with hb
  have w736360 : ∀ p ∈ S, 0 ≤ b p := fun p hp =>
    w033480 hx1 hxx (Nat.cast_pos.2 (hS p hp).pos)
  have hsplit : ∑ p ∈ S, Real.log p * b p =
      ∑ c, ∑ p ∈ S, sh c p * Real.log p * b p +
        ∑ p ∈ S, (1 - ∑ c, sh c p) * (Real.log p * b p) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have w205491 : ∑ c, ∑ p ∈ S, sh c p * Real.log p * b p ≤
      4 * Real.log q + Fintype.card Γ * C * x ^ (-δ) := by
    refine (Finset.sum_le_sum fun c _ => hxC q w445647 w004919 w713750 c S hS).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hcompl : ∑ p ∈ S, (1 - ∑ c, sh c p) * (Real.log p * b p) ≤ M * (49 / 12 * x ^ (-δ)) := by
    have w167635 : ∀ p ∈ S, (1 - ∑ c, sh c p) * (Real.log p * b p) ≤
        if p ∈ F then Real.log p * ((25 / 12 + Real.log x) / x) else 0 := by
      intro p hp
      have hpr := hS p hp
      have hlb : 0 ≤ Real.log p * b p := mul_nonneg (Real.log_natCast_nonneg p) (w736360 p hp)
      have hc := w800729.v528200 p
      simp only [hpr, ite_true] at hc
      split_ifs with w675870
      · have hpx : (p : ℝ) ≤ x := le_trans (by exact_mod_cast Finset.le_sup (f := id) w675870) hxF
        have hb' : b p ≤ (25 / 12 + Real.log x) / x :=
          w475451 (by exact_mod_cast hpr.one_lt.le) hpx hxx
        calc (1 - ∑ c, sh c p) * (Real.log p * b p) ≤ 1 * (Real.log p * b p) :=
              mul_le_mul_of_nonneg_right hc.2 hlb
          _ ≤ Real.log p * ((25 / 12 + Real.log x) / x) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left hb' (Real.log_natCast_nonneg p)
      · have h1 : ∑ c, sh c p = 1 := by
          by_contra w713276
          exact w675870 (w800729.2.2.mem_toFinset.2 ⟨hpr, w713276⟩)
        rw [h1, sub_self, zero_mul]
    refine (Finset.sum_le_sum w167635).trans ?_
    rw [Finset.sum_ite_mem]
    refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ =>
      mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (by linarith [Real.log_nonneg hx1]) hx0.le)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (w442058 hx1 w472162) w646646
  have hgoal : ∑ p ∈ S, Real.log p * b p ≤
      4 * Real.log q + (Fintype.card Γ * C + M * (49 / 12)) * x ^ (-δ) := by
    rw [hsplit]
    nlinarith [w205491, hcompl]
  exact hgoal

end w883580
