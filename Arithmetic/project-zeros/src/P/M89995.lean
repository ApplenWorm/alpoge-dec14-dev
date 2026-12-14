module

public import P.M26907
public import P.M39691
public import P.M29616
public import P.M90058
public import P.M08245

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w092518

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w581659

theorem w052783 (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (w697876 η ψ s) := by
  unfold w697876
  refine Measurable.ite (measurableSet_le measurable_const measurable_id) ?_ measurable_const
  exact measurable_from_nat.comp (Nat.measurable_floor.comp ((measurable_id.sub_const _).div_const _))

theorem w376384 {f : ℝ → ℝ} (hf : Measurable f) {n : ℝ} (h0 : ∀ u, 0 ≤ f u)
    (hn : ∀ u, f u ≤ n) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun u => f u ^ k * Real.exp (-u)) MeasureTheory.volume a b := by
  have hc : IntervalIntegrable (fun u => n ^ k * Real.exp (-u)) MeasureTheory.volume a b :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable a b
  refine hc.mono_fun' ((hf.pow_const k).mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  show ‖f u ^ k * Real.exp (-u)‖ ≤ n ^ k * Real.exp (-u)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (h0 u) k) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 u) (hn u) k) (Real.exp_pos _).le

theorem w536768 {f : ℝ → ℝ} (hf : Measurable f) {n : ℝ} (h0 : ∀ u, 0 ≤ f u) (hn : ∀ u, f u ≤ n)
    (a₀ r l : ℝ) :
    a₀ * ∫ u in (0 : ℝ)..l, (r * f u - f u ^ 2 / 2) * Real.exp (-u) =
      r * a₀ * (∫ u in (0 : ℝ)..l, f u * Real.exp (-u)) - a₀ / 2 * ∫ u in (0 : ℝ)..l, f u ^ 2 * Real.exp (-u) := by
  have w674330 := w376384 hf h0 hn 1 0 l
  have w399631 := w376384 hf h0 hn 2 0 l
  simp only [pow_one] at w674330
  have e1 : (fun u => (r * f u - f u ^ 2 / 2) * Real.exp (-u)) =
      fun u => r * (f u * Real.exp (-u)) - (1 / 2) * (f u ^ 2 * Real.exp (-u)) := by
    funext u; ring
  rw [e1, intervalIntegral.integral_sub (w674330.const_mul _) (w399631.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

end w581659

theorem w304182 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ p ∈ R.w002556, ∀ ν : Fin w231743.N,
      (R.r' * w231743.a₀ * w917169 (Real.log w231743.x) (R.S (.inl ν)) -
          w231743.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log w231743.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) - w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) / (4 * (Fintype.card R.w558414 : ℝ)) ≤
        ∑ τ, ∑ j ∈ Finset.range (R.L' p).w646443, (R.L' p).w348346 * (R.L' p).w368455 j *
          ((R.r' : ℝ) * ((R.L' p).flat w231743.a₀ (R.S (.inl ν)) τ j : ℝ) - ((R.L' p).flat w231743.a₀ (R.S (.inl ν)) τ j : ℝ) * (((R.L' p).flat w231743.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hF⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hS⟩ := w020015.w443571 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, hN⟩ := w441653.v764192 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ c₃), fun w402844 w380836 w908345 w066321 c B => ?_⟩
  have h1 : c₁ ≤ w402844 := le_of_max_le_left w380836
  have h2 : c₂ ≤ w402844 := le_of_max_le_left (le_of_max_le_right w380836)
  have h3 : c₃ ≤ w402844 := le_of_max_le_right (le_of_max_le_right w380836)
  obtain ⟨x₁, hF'⟩ := hF w402844 h1 w908345 w066321 c B
  obtain ⟨x₂, hS'⟩ := hS w402844 h2 w908345 w066321 c B
  obtain ⟨x₃, hN'⟩ := hN w402844 h3 w908345 w066321 c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun w231743 R hx p hp ν => ?_⟩
  have hx₁ : x₁ ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₂ : x₂ ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₃ : x₃ ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hfl := (hF' w231743 R hx₁).1 p (w231743.w683382 ν)
  have hnr : (w231743.sc.n : ℝ) ≤ R.r' := by exact_mod_cast (hS' w231743 R hx₂).1
  have hnum := hN' w231743 R hx₃ p hp
  have hl : 0 ≤ Real.log w231743.x := Real.log_nonneg hx1
  set E := R.L' p
  set k : {k : R.w558414 // R.w600635 k = w231743.w683382 ν} := ⟨.inl ν, rfl⟩
  have hmeas : ∀ τ, Measurable (R.S (.inl ν) τ) := fun τ =>
    w581659.w052783 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν)
  have h0 : ∀ τ u, 0 ≤ R.S (.inl ν) τ u := fun τ u => hfl.nonneg k τ u
  have hle : ∀ τ u, R.S (.inl ν) τ u ≤ w231743.sc.n := fun τ u => by
    have hs := hfl.sum_le τ u
    have hk' : R.S (.inl ν) τ u ≤ ∑ k' : {k : R.w558414 // R.w600635 k = w231743.w683382 ν}, R.S k'.1 τ u :=
      Finset.single_le_sum (f := fun k' : {k : R.w558414 // R.w600635 k = w231743.w683382 ν} => R.S k'.1 τ u)
        (fun k' _ => hfl.nonneg k' τ u) (Finset.mem_univ k)
    linarith
  have hcell : ∀ τ, w231743.a₀ * ∫ u in (0 : ℝ)..Real.log w231743.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) ≤
      ∑ j ∈ Finset.range E.w646443, E.w348346 * E.w368455 j *
          ((R.r' : ℝ) * (E.flat w231743.a₀ (R.S (.inl ν)) τ j : ℝ) -
            (E.flat w231743.a₀ (R.S (.inl ν)) τ j : ℝ) * ((E.flat w231743.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) +
        R.r' * w231743.sc.n * w231743.a₀ * (2 * (E.N₁ * E.g.η) * Real.log w231743.x + (⌈w231743.x ^ (a + 3)⌉₊ : ℝ) * E.w348346 +
          E.w646443 * E.g.η) := fun τ =>
    w160984.w460749 hfl k τ hnr hl (hmeas τ)
  have hsplit : ∀ τ, w231743.a₀ * ∫ u in (0 : ℝ)..Real.log w231743.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) =
      R.r' * w231743.a₀ * (∫ u in (0 : ℝ)..Real.log w231743.x, R.S (.inl ν) τ u * Real.exp (-u)) -
        w231743.a₀ / 2 * ∫ u in (0 : ℝ)..Real.log w231743.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := fun τ =>
    w581659.w536768 (hmeas τ) (h0 τ) (hle τ) w231743.a₀ R.r' (Real.log w231743.x)
  clear hF hS hN hF' hS' hN'
  have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) => hcell τ
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hlhs : ∑ τ, w231743.a₀ * ∫ u in (0 : ℝ)..Real.log w231743.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) =
      R.r' * w231743.a₀ * w917169 (Real.log w231743.x) (R.S (.inl ν)) -
        w231743.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log w231743.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := by
    rw [Finset.sum_congr rfl fun τ _ => hsplit τ, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hlhs] at hsum
  linarith

end w920300.w092518

end
