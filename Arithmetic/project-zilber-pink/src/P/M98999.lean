module

public import P.M29208
public import P.M17011

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology NumberField

theorem w979540 {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ} (w800729 : w909312 sh)
    {𝒬 : Set ℕ} {δ : ℝ} (hδ : 0 < δ) (w472162 : δ ≤ 1 / 2) (h : w536640 sh 𝒬 δ) :
    w238839 sh 𝒬 δ := by
  obtain ⟨h0, h1, -⟩ := w800729
  have w430599 : ∀ c p, sh c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c' _ => h0 c' p) (Finset.mem_univ c)).trans (h1 p)
  have w040100 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨A, hA, hB⟩ := h
  refine ⟨A, hA, fun B => ?_⟩
  obtain ⟨C, hC⟩ := hB B
  refine ⟨C + 36 * Real.log 4, ?_⟩
  have hε : ∀ᶠ x : ℝ in atTop, x ^ (-δ) ≤ 1 / 2 :=
    (tendsto_rpow_neg_atTop hδ).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hC, hε, eventually_ge_atTop (2 : ℝ)] with x w660189 w470214 hx2 q hq w004919 w713750 c S hS
  obtain ⟨Z, w512847, x', w769502, w205954, w974735⟩ := w660189 q hq w004919 w713750 c
  set ε := x ^ (-δ) with w262948
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hx0.le _
  have hxq : x ≤ (q : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 hA
    rw [Real.rpow_one] at this
    linarith
  set X := (q : ℝ) * x with hX
  have hX1 : x ≤ X := by nlinarith
  have w094685 : 1 ≤ (q : ℝ) * (1 - ε) := by nlinarith
  have w734974 : x ≤ x' := by
    calc x ≤ x * ((q : ℝ) * (1 - ε)) := le_mul_of_one_le_right hx0.le w094685
      _ = X * (1 - ε) := by rw [hX]; ring
      _ ≤ x' := w769502
  have w066557 : 1 ≤ x' := hx1.trans w734974
  have w235660 : 0 < x' := by linarith
  have w966046 : 0 < X := by linarith
  have w081952 : 1 ≤ Z := by nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊Z⌋₊)]
  set S₁ := S.filter (fun p => p ≤ ⌊Z⌋₊) with w311350
  set S₂ := S.filter (fun p => ¬ p ≤ ⌊Z⌋₊) with w976455
  have hS₁ : ∀ p ∈ S₁, p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
  have hS₂ : ∀ p ∈ S₂, p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
  have w671254 : ∑ p ∈ S₂, sh c p * Real.log p *
      (w873176 (x / p) / x - w873176 (X / p) / X) ≤
      12 * Real.log 4 * X / Z := by
    calc ∑ p ∈ S₂, sh c p * Real.log p *
          (w873176 (x / p) / x - w873176 (X / p) / X)
        ≤ ∑ p ∈ S₂, Real.log p *
          (w873176 (x / p) / x - w873176 (X / p) / X) :=
          Finset.sum_le_sum fun p hp => by
            have hd := w033480 hx1 hX1
              (p := (p : ℝ)) (by exact_mod_cast (hS₂ p hp).pos)
            rw [mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg (Real.log_natCast_nonneg p) hd) (w430599 c p)
      _ = ∫ v in Set.Ioi (Real.log x),
          (w300364 (Real.log x) v - w300364 (Real.log X) v) * w511291 S₂ v :=
          w723619 (fun p hp => (hS₂ p hp).pos) hx1 hX1
      _ ≤ 12 * Real.log 4 * X / Z :=
          w848142 hx1 hX1 w081952 (w466054 S₂)
            (fun v => (w310534 hS₂ v).trans (w114907 v)) fun v w573381 => by
              unfold w511291
              refine Finset.sum_eq_zero fun p hp => ?_
              have w903077 : Z < p := Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2)
              have hlt : Real.log Z < Real.log p := Real.log_lt_log (by linarith) w903077
              rw [max_eq_right (by linarith), mul_zero]
  have hsplit : ∀ p ∈ S₁, sh c p * Real.log p *
      (w873176 (x / p) / x - w873176 (X / p) / X) =
      sh c p * Real.log p *
        (w873176 (x / p) / x - w873176 (x' / p) / x') +
      sh c p * Real.log p *
        (w873176 (x' / p) / x' - w873176 (X / p) / X) :=
    fun _ _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have w938360 : ∑ p ∈ S₁, sh c p * Real.log p *
      (w873176 (x / p) / x - w873176 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh c p * Real.log p *
        (w873176 (x / p) / x - w873176 (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨(Finset.mem_filter.1 hp).2, hS₁ p hp⟩
    · have hp := (Finset.mem_filter.1 hp).2
      exact mul_nonneg (mul_nonneg (h0 c p) (Real.log_natCast_nonneg p))
        (w033480 hx1 w734974 (by exact_mod_cast hp.pos))
  have w774344 : ∑ p ∈ S₁, sh c p * Real.log p *
      (w873176 (x' / p) / x' - w873176 (X / p) / X) ≤
      12 * Real.log 4 * (X - x') / x' := by
    calc ∑ p ∈ S₁, sh c p * Real.log p *
          (w873176 (x' / p) / x' - w873176 (X / p) / X)
        ≤ ∑ p ∈ S₁, Real.log p *
          (w873176 (x' / p) / x' - w873176 (X / p) / X) :=
          Finset.sum_le_sum fun p hp => by
            have hd := w033480 w066557 w205954
              (p := (p : ℝ)) (by exact_mod_cast (hS₁ p hp).pos)
            rw [mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg (Real.log_natCast_nonneg p) hd) (w430599 c p)
      _ = ∫ v in Set.Ioi (Real.log x'),
          (w300364 (Real.log x') v - w300364 (Real.log X) v) * w511291 S₁ v :=
          w723619 (fun p hp => (hS₁ p hp).pos) w066557 w205954
      _ ≤ 12 * Real.log 4 * (X - x') / x' :=
          w075831 w066557 w205954 (w466054 S₁)
            fun v => (w310534 hS₁ v).trans (w114907 v)
  have w470214 : x⁻¹ ≤ ε := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have w138878 : 12 * Real.log 4 * X / Z ≤ 12 * Real.log 4 * ε := by
    have hXZ : X ≤ ε * Z := by
      calc X = x⁻¹ * (X * x) := by field_simp
        _ ≤ x⁻¹ * X ^ 2 := by
            gcongr
            nlinarith
        _ ≤ ε * Z := mul_le_mul w470214 w512847 (sq_nonneg _) hε0
    rw [mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by linarith)]
    exact hXZ
  have w037412 : 12 * Real.log 4 * (X - x') / x' ≤ 24 * Real.log 4 * ε := by
    rw [div_le_iff₀ w235660]
    have h2 : X - x' ≤ 2 * ε * x' := by nlinarith
    nlinarith
  have w633072 : (C + 36 * Real.log 4) * ε = C * ε + 36 * Real.log 4 * ε := by ring
  linarith

end w883580
