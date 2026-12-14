import P.M74127

set_option autoImplicit false

open NumberField Height

namespace w230523

theorem w506171 : w931733 := by
  intro L _ _ κ _ y hy
  classical
  have hden : ∀ i, ∃ n : ℕ, n ≠ 0 ∧ ∃ a : 𝓞 L, (n : L) * y i = a := fun i => by
    obtain ⟨n, hn, a, ha, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow (y i)
    exact ⟨n, hn, a, ha⟩
  choose n hn a ha using hden
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ∏ i, n i := ⟨_, rfl⟩
  have w579870 : d ≠ 0 := by rw [hd]; exact Finset.prod_ne_zero_iff.2 fun i _ => hn i
  have hx : ∀ i, ∃ b : 𝓞 L, (d : L) * y i = b := fun i => by
    refine ⟨((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 L) * a i, ?_⟩
    have e1 := ha i
    rw [hd, ← Finset.mul_prod_erase Finset.univ n (Finset.mem_univ i)]
    calc (((n i * ∏ j ∈ Finset.univ.erase i, n j : ℕ)) : L) * y i
        = ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : L) * ((n i : L) * y i) := by push_cast; ring
      _ = ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : L) * (a i : L) := by rw [e1]
      _ = _ := by push_cast; ring
  choose x hxy using hx
  have hx0 : x ≠ 0 := by
    intro h
    apply hy
    funext i
    have h1 := hxy i
    rw [show x i = 0 from congrFun h i] at h1
    have h2 : (d : L) ≠ 0 := Nat.cast_ne_zero.2 w579870
    simpa [h2] using h1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hx0
  have hc0 : (x i₀ : L) ≠ 0 := by exact_mod_cast hi₀
  have hle : Ideal.span {x i₀} ≤ Ideal.span (Set.range x) :=
    Ideal.span_mono (Set.singleton_subset_iff.2 ⟨i₀, rfl⟩)
  obtain ⟨𝔟, w028456⟩ := Ideal.dvd_iff_le.2 hle
  have w971667 : ((Ideal.absNorm 𝔟 : ℕ) : 𝓞 L) ∈ 𝔟 := Ideal.absNorm_mem 𝔟
  have hw : ∀ i, ∃ w : 𝓞 L, ((Ideal.absNorm 𝔟 : ℕ) : 𝓞 L) * x i = x i₀ * w := fun i => by
    have h1 : ((Ideal.absNorm 𝔟 : ℕ) : 𝓞 L) * x i ∈ Ideal.span {x i₀} := by
      rw [w028456, mul_comm (Ideal.span (Set.range x)) 𝔟]
      exact Ideal.mul_mem_mul w971667 (Ideal.subset_span ⟨i, rfl⟩)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 h1
    exact ⟨w, by rw [← hw, mul_comm]⟩
  choose w hw using hw
  have hnorm : (Ideal.absNorm (Ideal.span (Set.range x)) : ℝ) * (Ideal.absNorm 𝔟 : ℝ) =
      ∏ v : InfinitePlace L, v (x i₀ : L) ^ v.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Nat.cast_mul, ← map_mul, ← w028456, Ideal.absNorm_span_singleton]
    rw [← Algebra.coe_norm_int]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
  have w595136 : Ideal.absNorm 𝔟 ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff] at h
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at w028456
    exact hi₀ w028456
  have hw' : ∀ i, (w i : L) = ((Ideal.absNorm 𝔟 : ℕ) : L) * (x i : L) / (x i₀ : L) := fun i => by
    have h1 : ((Ideal.absNorm 𝔟 : ℕ) : L) * (x i : L) = (x i₀ : L) * (w i : L) := by
      exact_mod_cast congrArg (fun t : 𝓞 L => (t : L)) (hw i)
    rw [h1, mul_div_cancel_left₀ _ hc0]
  refine ⟨((Ideal.absNorm 𝔟 : ℕ) : L) * (d : L) / (x i₀ : L), ?_, fun i => ?_⟩
  · exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 w595136) (Nat.cast_ne_zero.2 w579870)) hc0
  have hsy : ((Ideal.absNorm 𝔟 : ℕ) : L) * (d : L) / (x i₀ : L) * y i = (w i : L) := by
    rw [hw' i, div_mul_eq_mul_div, mul_assoc, hxy i]
  rw [hsy]
  refine ⟨RingOfIntegers.isIntegral_coe (w i), fun φ => ?_⟩
  have w966046 : (fun j => (x j : L)) ≠ 0 := fun h => hc0 (congrFun h i₀)
  have hH : Real.exp (logHeight y) = mulHeight (fun j => (x j : L)) := by
    have e1 : (d : L) • y = fun j => (x j : L) := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, hxy j]
    rw [← logHeight_smul_eq_logHeight y (Nat.cast_ne_zero.2 w579870 : (d : L) ≠ 0), e1,
      logHeight_eq_log_mulHeight, Real.exp_log (mulHeight_pos _)]
  rw [hH, NumberField.mulHeight_eq w966046]
  have hfin := NumberField.absNorm_mul_finprod_finitePlace_eq_one hx0
  set F := ∏ᶠ v : FinitePlace L, ⨆ j, v (x j : L) with hF
  set A : ℝ := (Ideal.absNorm (Ideal.span (Set.range x)) : ℝ) with hA
  have w670555 : 0 < F := by
    have w671926 : 0 ≤ A := Nat.cast_nonneg _
    by_contra hF0
    push_neg at hF0
    nlinarith [mul_le_mul_of_nonneg_left hF0 w671926]
  set w₀ : InfinitePlace L := InfinitePlace.mk φ
  have hap : ∀ z : L, ‖φ z‖ = w₀ z := fun z => (InfinitePlace.apply φ z).symm
  have hM : ∀ (v : InfinitePlace L) (j : κ), v (x j : L) ≤ ⨆ j', v (x j' : L) :=
    fun v j => le_ciSup (f := fun j' => v (x j' : L)) (Set.finite_range _).bddAbove j
  have w646646 : ∀ v : InfinitePlace L, 0 ≤ ⨆ j', v (x j' : L) := fun v => (apply_nonneg v _).trans (hM v i₀)
  obtain ⟨k, hk⟩ : ∃ k, w₀.mult = k + 1 := Nat.exists_eq_succ_of_ne_zero w₀.mult_ne_zero
  have key : (∏ v : InfinitePlace L, v (x i₀ : L) ^ v.mult) * w₀ (x i : L) ≤
      w₀ (x i₀ : L) * ∏ v : InfinitePlace L, (⨆ j, v (x j : L)) ^ v.mult := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀),
      ← Finset.mul_prod_erase Finset.univ (fun v : InfinitePlace L => (⨆ j, v (x j : L)) ^ v.mult)
        (Finset.mem_univ w₀), hk]
    have hPQ : ∏ v ∈ Finset.univ.erase w₀, v (x i₀ : L) ^ v.mult ≤
        ∏ v ∈ Finset.univ.erase w₀, (⨆ j, v (x j : L)) ^ v.mult :=
      by
        gcongr with v w573381
        all_goals first | exact hM v i₀ | exact apply_nonneg _ _
    have hP0 : 0 ≤ ∏ v ∈ Finset.univ.erase w₀, v (x i₀ : L) ^ v.mult :=
      Finset.prod_nonneg fun v _ => pow_nonneg (apply_nonneg v _) _
    have hab : w₀ (x i₀ : L) ^ (k + 1) * w₀ (x i : L) ≤
        w₀ (x i₀ : L) * (⨆ j, w₀ (x j : L)) ^ (k + 1) := by
      rw [pow_succ', pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (apply_nonneg w₀ _) (hM w₀ i₀) _)
        (hM w₀ i) (apply_nonneg w₀ _) (pow_nonneg (w646646 w₀) _)) (apply_nonneg w₀ _)
    calc w₀ (x i₀ : L) ^ (k + 1) * (∏ v ∈ Finset.univ.erase w₀, v (x i₀ : L) ^ v.mult) * w₀ (x i : L)
        = (w₀ (x i₀ : L) ^ (k + 1) * w₀ (x i : L)) * ∏ v ∈ Finset.univ.erase w₀, v (x i₀ : L) ^ v.mult := by
          ring
      _ ≤ (w₀ (x i₀ : L) * (⨆ j, w₀ (x j : L)) ^ (k + 1)) *
          ∏ v ∈ Finset.univ.erase w₀, (⨆ j, v (x j : L)) ^ v.mult :=
          mul_le_mul hab hPQ hP0 (mul_nonneg (apply_nonneg w₀ _) (pow_nonneg (w646646 w₀) _))
      _ = _ := by ring
  have w018247 : 0 < ‖φ (x i₀ : L)‖ := norm_pos_iff.2 ((map_ne_zero φ).2 hc0)
  rw [hw' i, map_div₀, map_mul, norm_div, norm_mul, map_natCast, Complex.norm_natCast, div_le_iff₀ w018247]
  rw [hap (x i), hap (x i₀)] at *
  calc ((Ideal.absNorm 𝔟 : ℕ) : ℝ) * w₀ (x i : L)
      = F * ((A * (Ideal.absNorm 𝔟 : ℝ)) * w₀ (x i : L)) := by
        rw [← mul_assoc, ← mul_assoc, mul_comm F A, hfin]; ring
    _ = F * ((∏ v : InfinitePlace L, v (x i₀ : L) ^ v.mult) * w₀ (x i : L)) := by rw [hnorm]
    _ ≤ F * (w₀ (x i₀ : L) * ∏ v : InfinitePlace L, (⨆ j, v (x j : L)) ^ v.mult) :=
        mul_le_mul_of_nonneg_left key w670555.le
    _ = _ := by ring


end w230523
