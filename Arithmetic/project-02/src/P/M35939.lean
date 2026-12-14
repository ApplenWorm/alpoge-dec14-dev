import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w400415

section

variable (K : Type*) [Field K] [NumberField K]

lemma w400012 (v : FinitePlace K) {x : Fin 2 → ℤ}
    (hx : Finset.univ.gcd x = 1) : ⨆ i, v (x i : K) = 1 := by
  have w573381 : IsNonarchimedean (v ·) := FinitePlace.add_le v
  have H (n : ℤ) : v (n : K) ≤ 1 := w573381.apply_intCast_le_one (map_zero_le v 1) (map_one v)
    (map_neg_eq_map v)
  obtain ⟨f, hf⟩ := Finset.gcd_eq_sum_mul .univ x
  apply_fun fun n : ℤ ↦ v (n : K) at hf
  simp_rw [hx, Int.cast_one, map_one, Int.cast_sum, Int.cast_mul] at hf
  replace hf := hf.trans_le w573381.apply_sum_univ_le
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ v ((x i : K) * (f i : K)))
  rw [← hi, map_mul] at hf
  replace hf : 1 ≤ v (x i : K) := hf.trans <| mul_le_of_le_one_right (apply_nonneg v _) (H _)
  exact le_antisymm (ciSup_le (H <| x ·)) <| Finite.le_ciSup_of_le i hf

lemma w998698 {x : Fin 2 → ℤ} (hx : Finset.univ.gcd x = 1) :
    mulHeight (fun i ↦ (x i : K)) = (⨆ i, |(x i : ℝ)|) ^ Module.finrank ℚ K := by
  have hx₀ : (fun i ↦ (x i : K)) ≠ 0 := by
    intro h
    have h0 : x = 0 := funext fun i ↦ by simpa using congrFun h i
    rw [h0, Finset.gcd_eq_zero_iff.mpr (by simp)] at hx
    exact zero_ne_one hx
  rw [NumberField.mulHeight_eq hx₀, finprod_eq_one_of_forall_eq_one
    (fun v ↦ w400012 K v hx), mul_one]
  simp_rw [InfinitePlace.map_intCast, Int.norm_eq_abs]
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

lemma w002363 (q : ℚ) :
    mulHeight₁ (q : K) = mulHeight (fun i ↦ ((![q.num, (q.den : ℤ)] i : ℤ) : K)) := by
  have hq₀ : (q.den : K) ≠ 0 := by exact_mod_cast q.den_nz
  rw [mulHeight₁_eq_mulHeight, ← mulHeight_smul_eq_mulHeight _ hq₀]
  congr 1
  ext i
  fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul]
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num, Rat.cast_intCast]
  · simp

lemma w642692 (q : ℚ) : Finset.univ.gcd ![q.num, (q.den : ℤ)] = 1 := by
  simpa [Finset.univ_fin2, Int.normalize_coe_nat, ← Int.coe_gcd q.num q.den] using
    Int.isCoprime_iff_gcd_eq_one.mp <| Rat.isCoprime_num_den q

lemma w745230 (q : ℚ) :
    logHeight₁ (q : K) = Module.finrank ℚ K * logHeight₁ q := by
  have hQ := w002363 ℚ q
  rw [Rat.cast_id] at hQ
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, w002363 K q, hQ,
    w998698 K (w642692 q), w998698 ℚ (w642692 q),
    Module.finrank_self, pow_one, Real.log_pow]

lemma w441044 (z : ℚ) {r : ℕ} (hr : 0 < r) (θ : K) (hθ : θ ^ r = z)
    (hgen : ℚ⟮θ⟯ = ⊤) :
    Module.finrank ℚ K ≤ r ∧ r * logHeight₁ θ = Module.finrank ℚ K * logHeight₁ z := by
  refine ⟨?_, ?_⟩
  · have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
    rw [← IntermediateField.finrank_top', ← hgen, IntermediateField.adjoin.finrank hint]
    have hp : (X ^ r - C z : ℚ[X]) ≠ 0 := (monic_X_pow_sub_C z hr.ne').ne_zero
    refine (natDegree_le_of_dvd (minpoly.dvd ℚ θ ?_) hp).trans natDegree_X_pow_sub_C.le
    simp [hθ]
  · rw [← logHeight₁_pow, hθ, w745230]

end

end w400415

theorem w774837 : w400415 := by
  intro z r hr
  have hp : (X ^ r - C z : ℚ[X]) ≠ 0 := (monic_X_pow_sub_C z hr.ne').ne_zero
  have hu : ¬ IsUnit (X ^ r - C z : ℚ[X]) := fun h ↦ by
    have h0 := natDegree_eq_zero_of_isUnit h
    rw [natDegree_X_pow_sub_C] at h0
    omega
  obtain ⟨f, hf, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hp
  have := Fact.mk hf
  have hθ : (AdjoinRoot.root f) ^ r = (z : AdjoinRoot f) := by
    have h0 := AdjoinRoot.mk_eq_zero.mpr hdvd
    rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
    rw [h0, eq_ratCast]
  have hgen : ℚ⟮AdjoinRoot.root f⟯ = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra ℚ _ AdjoinRoot.adjoinRoot_eq_top
  obtain ⟨h1, h2⟩ := w400415.w441044 (AdjoinRoot f) z hr _ hθ hgen
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, AdjoinRoot.root f, hθ, hgen, h1, h2⟩

end w439130.w705092.w113691
