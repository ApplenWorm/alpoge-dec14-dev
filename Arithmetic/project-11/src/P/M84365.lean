import P.M48049
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem w009686 (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) :
    (w793941 v y : ℝ) * Real.log (w131120 v) = -Real.log (v y) := by
  have hx : (⟨y, hyi⟩ : 𝓞 K) ≠ 0 := fun h => hy (by
    have h1 : y = ((0 : 𝓞 K) : K) := congrArg (fun z : 𝓞 K => (z : K)) h
    simpa using h1)
  obtain ⟨m, he⟩ : ∃ m : ℕ, v y * w131120 v ^ m = 1 := ⟨_, by
    have h := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    push_cast at h
    exact h⟩
  have hN : 0 < Real.log (w131120 v) := Real.log_pos (by linarith [w165194 v])
  have w595136 : 0 < w131120 v := by linarith [w165194 v]
  have w598398 : 0 < v y := FinitePlace.pos_iff.mpr hy
  have w573381 : Real.log (v y) = -((m : ℝ) * Real.log (w131120 v)) := by
    have h1 := congrArg Real.log he
    rw [Real.log_mul w598398.ne' (pow_pos w595136 m).ne', Real.log_pow, Real.log_one] at h1
    linarith
  have hk : w793941 v y = m := by
    unfold w793941
    rw [w573381, neg_neg, mul_div_cancel_right₀ _ hN.ne']
    exact Nat.floor_natCast m
  rw [hk, w573381, neg_neg]

theorem w578792 {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (w068826 : ∀ r j, IsIntegral ℤ (L' r j))
    (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (w254510 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (w461042 v i) ⬝ᵥ x ≠ 0) :
    w289223 (w911996.w539137 L' T w254510 w461042) (fun v i => w793941 v (L' (w461042 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (w254510 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T w254510 w461042 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w x) +
        n * Module.finrank ℚ K * c := by
  have w484146 : ∀ v : FinitePlace K, 0 < w369295 v x := fun v => w640715 v hx
  have w337887 : ∀ v : FinitePlace K, w369295 v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => w144084 v (hxi j)) zero_le_one
  have w895501 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have w303175 : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have w857491 : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (w254510 w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (w254510 w i) ⬝ᵥ x)) - Real.log (w467041 w x)) +
        (w.mult : ℝ) * (n * (Real.log (w467041 w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (w254510 w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (w254510 w i) ⬝ᵥ x)) - Real.log (w467041 w x)) +
          (Real.log (w467041 w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (w254510 w i) := by exact_mod_cast hm _
      rw [w303175, map_mul, w476384,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (w254510 w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have w165243 : ∀ v ∈ T, -∑ i, (w793941 v (L' (w461042 v i) ⬝ᵥ x) : ℝ) * Real.log (w131120 v) ≤
      ∑ i, (Real.log (v (L (w461042 v i) ⬝ᵥ x)) - Real.log (w369295 v x)) := by
    intro v w573381
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hy : 0 < v (L (w461042 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v w573381 i)
    have hy0 : L' (w461042 v i) ⬝ᵥ x ≠ 0 := by
      rw [w303175]
      exact mul_ne_zero (w895501 _) (hT v w573381 i)
    have hy' : 0 < v (L' (w461042 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr hy0
    have hle : v (L' (w461042 v i) ⬝ᵥ x) ≤ v (L (w461042 v i) ⬝ᵥ x) := by
      rw [w303175, map_mul]
      exact mul_le_of_le_one_left (apply_nonneg v _)
        (w144084 v (w479685 _))
    have h2 := w009686 v hy0 (w731075 (fun j => w068826 _ j) hxi)
    have h3 := Real.log_le_log hy' hle
    have h4 := Real.log_nonpos (w484146 v).le (w337887 v)
    linarith
  have w169351 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => w857491 w
  have w743629 := Finset.sum_le_sum w165243
  rw [Finset.sum_add_distrib] at w169351
  rw [Finset.sum_neg_distrib] at w743629
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (w467041 w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (w467041 w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (w467041 w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have w033666 := w064631 L T w254510 w461042 hx hI hT
  simp only [w289223, w911996.w539137]
  rw [e1] at w169351
  linarith

end w403962.w560503
