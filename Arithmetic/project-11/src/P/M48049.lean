import P.M77914
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140.v804606
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem w165194 (v : FinitePlace K) : (2 : ℝ) ≤ w131120 v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  have h1 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.maximalIdeal.isPrime.ne_top
  have h2 : 2 ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by omega
  unfold w131120
  exact_mod_cast h2

theorem w144084 (v : FinitePlace K) {y : K} (hy : IsIntegral ℤ y) :
    v y ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨y, hy⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

omit [NumberField K] in
theorem w731075 {l z : Fin n → K} (hl : ∀ j, IsIntegral ℤ (l j))
    (hz : ∀ j, IsIntegral ℤ (z j)) : IsIntegral ℤ (l ⬝ᵥ z) := by
  unfold dotProduct
  exact IsIntegral.sum _ fun j _ => (hl j).mul (hz j)

theorem w343281 (w : InfinitePlace K) {l : Fin n → K} {h₁ : ℝ}
    (hl : ∀ j, house (l j) ≤ Real.exp h₁) (z : Fin n → K) :
    w (l ⬝ᵥ z) ≤ n * Real.exp h₁ * w467041 w z := by
  have key : ∀ j, ‖w.embedding (l j * z j)‖ ≤ Real.exp h₁ * w467041 w z := by
    intro j
    rw [map_mul, norm_mul, InfinitePlace.norm_embedding_eq w (z j)]
    exact mul_le_mul ((norm_embedding_le_house _ _).trans (hl j))
      (le_ciSup (Finite.bddAbove_range fun i => w (z i)) j) (apply_nonneg w _)
      (Real.exp_pos _).le
  rw [← InfinitePlace.norm_embedding_eq]
  unfold dotProduct
  rw [map_sum]
  calc ‖∑ j, w.embedding (l j * z j)‖ ≤ ∑ j, ‖w.embedding (l j * z j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, Real.exp h₁ * w467041 w z := Finset.sum_le_sum fun j _ => key j
    _ = n * Real.exp h₁ * w467041 w z := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

def w793941 (v : FinitePlace K) (y : K) : ℕ := ⌊-Real.log (v y) / Real.log (w131120 v)⌋₊

theorem w109328 (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    (w793941 v y : ℝ) * Real.log (w131120 v) ≤ -Real.log (v y) := by
  have hN : 0 < Real.log (w131120 v) := Real.log_pos (by linarith [w165194 v])
  have hr : 0 ≤ -Real.log (v y) / Real.log (w131120 v) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (apply_nonneg v y) hy1)) hN.le
  have h := Nat.floor_le hr
  unfold w793941
  calc (⌊-Real.log (v y) / Real.log (w131120 v)⌋₊ : ℝ) * Real.log (w131120 v)
      ≤ -Real.log (v y) / Real.log (w131120 v) * Real.log (w131120 v) :=
        mul_le_mul_of_nonneg_right h hN.le
    _ = -Real.log (v y) := div_mul_cancel₀ _ hN.ne'

theorem w896407 (v : FinitePlace K) (y : K) :
    -Real.log (v y) - Real.log (w131120 v) ≤ (w793941 v y : ℝ) * Real.log (w131120 v) := by
  have hN : 0 < Real.log (w131120 v) := Real.log_pos (by linarith [w165194 v])
  have h := Nat.lt_floor_add_one (-Real.log (v y) / Real.log (w131120 v))
  unfold w793941
  have h2 : (-Real.log (v y) / Real.log (w131120 v) - 1) * Real.log (w131120 v) ≤
      (⌊-Real.log (v y) / Real.log (w131120 v)⌋₊ : ℝ) * Real.log (w131120 v) :=
    mul_le_mul_of_nonneg_right (by linarith) hN.le
  rw [sub_mul, div_mul_cancel₀ _ hN.ne', one_mul] at h2
  exact h2

theorem w066409 (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    v y ≤ w131120 v ^ (-(w793941 v y : ℤ)) := by
  have w595136 : 0 < w131120 v := by linarith [w165194 v]
  have w573381 : 0 < v y := FinitePlace.pos_iff.mpr hy
  rw [← Real.log_le_log_iff w573381 (zpow_pos w595136 _), Real.log_zpow]
  have := w109328 v hy hy1
  push_cast
  linarith

theorem w589936 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((w911996.w539137 L T w254510 w461042).inf w *ᵥ z) i = L (w254510 w i) ⬝ᵥ z := by
  simp [w911996.w539137, Matrix.mulVec, dotProduct]

theorem w707810 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R)
    (v : FinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((w911996.w539137 L T w254510 w461042).fin v *ᵥ z) i = L (w461042 v i) ⬝ᵥ z := by
  simp [w911996.w539137, Matrix.mulVec, dotProduct]

theorem w013468 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (w467514 : ∀ r j, IsIntegral ℤ (L r j)) (hxi : ∀ j, IsIntegral ℤ (x j))
    (hT : ∀ v ∈ T, ∀ i, L (w461042 v i) ⬝ᵥ x ≠ 0) :
    x ∈ w502884 (w911996.w539137 L T w254510 w461042) (fun v i => w793941 v (L (w461042 v i) ⬝ᵥ x)) := by
  refine ⟨hxi, fun v w573381 i => ?_⟩
  rw [w707810]
  exact w066409 v (hT v w573381 i)
    (w144084 v (w731075 (w467514 _) hxi))

theorem w679516 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hn : 0 < n) (hI : ∀ w i, L (w254510 w i) ⬝ᵥ x ≠ 0) :
    w121485 (w911996.w539137 L T w254510 w461042)
      (fun (w : InfinitePlace K) i => Real.log (w (L (w254510 w i) ⬝ᵥ x))) x = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : ∀ (w : InfinitePlace K) i, Real.exp (-Real.log (w (L (w254510 w i) ⬝ᵥ x))) *
      w (((w911996.w539137 L T w254510 w461042).inf w *ᵥ x) i) = 1 := by
    intro w i
    have hp : 0 < w (L (w254510 w i) ⬝ᵥ x) := InfinitePlace.pos_iff.mpr (hI w i)
    rw [w589936, Real.exp_neg, Real.exp_log hp]
    exact inv_mul_cancel₀ hp.ne'
  unfold w121485
  simp only [key, ciSup_const]

theorem w690322 {R : ℕ} (f : Fin n → Fin R) (hf : Function.Injective f)
    (g : Fin R → ℝ) : ∑ i, g (f i) = ∑ r, if ∃ i, f i = r then g r else 0 := by
  classical
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun r => ∃ i, f i = r) = Finset.univ.image f := by
    ext r
    simp
  rw [e, Finset.sum_image fun i _ j _ h => hf h]

theorem w749869 {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ w : InfinitePlace K, Real.log (w y) ≤ B) (P : InfinitePlace K → Prop)
    [DecidablePred P] (Q : Finset (FinitePlace K)) :
    (∑ w : InfinitePlace K, if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      ∑ v ∈ Q, -Real.log (v y) ≤
      (Module.finrank ℚ K : ℝ) * B := by
  classical
  have hwp : ∀ w : InfinitePlace K, 0 < w y := fun w => InfinitePlace.pos_iff.mpr hy
  have hvp : ∀ v : FinitePlace K, 0 < v y := fun v => FinitePlace.pos_iff.mpr hy
  have hsupp : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hfin : ∏ᶠ v : FinitePlace K, v y ≤ ∏ v ∈ Q, v y := by
    have hsub : Function.mulSupport (fun v : FinitePlace K => v y) ⊆ ↑(hsupp.toFinset ∪ Q) :=
      fun v w573381 => Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp.mem_toFinset.mpr w573381))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
      ← Finset.prod_sdiff (Finset.subset_union_right (s₁ := hsupp.toFinset))]
    have hle : ∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => (hvp v).le) fun v _ => w144084 v hyi
    calc (∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y) * ∏ v ∈ Q, v y ≤ 1 * ∏ v ∈ Q, v y :=
          mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun v _ => (hvp v).le)
      _ = ∏ v ∈ Q, v y := one_mul _
  have hI0 : 0 < ∏ w : InfinitePlace K, w y ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hwp w) _
  have w307765 : 0 < ∏ v ∈ Q, v y := Finset.prod_pos fun v _ => hvp v
  have h1 : 1 ≤ (∏ w : InfinitePlace K, w y ^ w.mult) * ∏ v ∈ Q, v y := by
    rw [← prod_abs_eq_one hy]
    exact mul_le_mul_of_nonneg_left hfin hI0.le
  have h2 : 0 ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) +
      ∑ v ∈ Q, Real.log (v y) := by
    have h3 := Real.log_nonneg h1
    rw [Real.log_mul hI0.ne' w307765.ne', Real.log_prod (fun w _ => (pow_pos (hwp w) _).ne'),
      Real.log_prod (fun v _ => (hvp v).ne')] at h3
    simpa only [Real.log_pow] using h3
  have h4 : ∀ w : InfinitePlace K, (if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      (w.mult : ℝ) * Real.log (w y) ≤ (w.mult : ℝ) * B := by
    intro w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    split_ifs
    · nlinarith
    · simpa using mul_le_mul_of_nonneg_left (hB w) hm
  have h5 : ∑ w : InfinitePlace K, (w.mult : ℝ) * B = (Module.finrank ℚ K : ℝ) * B := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have w911673 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h4 w
  rw [Finset.sum_add_distrib, h5] at w911673
  have h7 : ∑ v ∈ Q, -Real.log (v y) = -∑ v ∈ Q, Real.log (v y) :=
    Finset.sum_neg_distrib _
  linarith

theorem w265677 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R)
    (hF : v249888 L T w254510 w461042) {x : Fin n → K} (w467514 : ∀ r j, IsIntegral ℤ (L r j))
    (hxi : ∀ j, IsIntegral ℤ (x j)) (hT : ∀ v ∈ T, ∀ i, L (w461042 v i) ⬝ᵥ x ≠ 0) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ r (w : InfinitePlace K), Real.log (w (L r ⬝ᵥ x)) ≤ B) :
    -w289223 (w911996.w539137 L T w254510 w461042) (fun v i => w793941 v (L (w461042 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (w254510 w i) ⬝ᵥ x))) ≤
        R * (Module.finrank ℚ K) * B := by
  classical
  have w264767 : ∀ w, Function.Injective (w254510 w) := fun w =>
    Function.Injective.of_comp (f := L) (g := w254510 w) (hF.1 w).injective
  have w950038 : ∀ v ∈ T, Function.Injective (w461042 v) := fun v w573381 =>
    Function.Injective.of_comp (f := L) (g := w461042 v) (hF.2 v w573381).injective
  have ha : ∀ v ∈ T, ∀ i, (w793941 v (L (w461042 v i) ⬝ᵥ x) : ℝ) * Real.log (w131120 v) ≤
      -Real.log (v (L (w461042 v i) ⬝ᵥ x)) := fun v w573381 i =>
    w109328 v (hT v w573381 i)
      (w144084 v (w731075 (w467514 _) hxi))
  have w586911 : -w289223 (w911996.w539137 L T w254510 w461042) (fun v i => w793941 v (L (w461042 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (w254510 w i) ⬝ᵥ x))) ≤
      (∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (w254510 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, -Real.log (v (L (w461042 v i) ⬝ᵥ x)) := by
    have h1 : ∑ v ∈ T, ∑ i, (w793941 v (L (w461042 v i) ⬝ᵥ x) : ℝ) * Real.log (w131120 v) ≤
        ∑ v ∈ T, ∑ i, -Real.log (v (L (w461042 v i) ⬝ᵥ x)) :=
      Finset.sum_le_sum fun v w573381 => Finset.sum_le_sum fun i _ => ha v w573381 i
    have h2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L (w254510 w i) ⬝ᵥ x)) =
        -∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (w254510 w i) ⬝ᵥ x)) := by
      simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, neg_neg]
    simp only [w289223, w911996.w539137]
    linarith
  have w015617 : ∀ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (w254510 w i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, w254510 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0 := fun w =>
    w690322 (w254510 w) (w264767 w) fun r => (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x))
  have w983202 : ∀ v ∈ T, ∑ i, -Real.log (v (L (w461042 v i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, w461042 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0 := fun v w573381 =>
    w690322 (w461042 v) (w950038 v w573381) fun r => -Real.log (v (L r ⬝ᵥ x))
  rw [Finset.sum_congr rfl fun w _ => w015617 w, Finset.sum_congr rfl w983202, Finset.sum_comm,
    Finset.sum_comm (s := T), ← Finset.sum_add_distrib] at w586911
  have w443008 : ∀ r, (∑ w : InfinitePlace K,
      if ∃ i, w254510 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0) +
      ∑ v ∈ T, (if ∃ i, w461042 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0) ≤
      (Module.finrank ℚ K : ℝ) * B := by
    intro r
    by_cases h0 : L r ⬝ᵥ x = 0
    · simp only [h0, map_zero, Real.log_zero, neg_zero, mul_zero, ite_self,
        Finset.sum_const_zero, add_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
    · rw [← Finset.sum_filter (s := T)]
      exact w749869 h0 (w731075 (w467514 r) hxi) hB0
        (fun w => hB r w) (fun w => ∃ i, w254510 w i = r) _
  have h3 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => w443008 r
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

omit [NumberField K] in
theorem w204008 (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < w467041 w x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) j)

theorem w640715 (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < w369295 v x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) j)

theorem w534391 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (w254510 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (w461042 v i) ⬝ᵥ x ≠ 0) :
    0 < lhs L T w254510 w461042 x := by
  have w484146 : ∀ v : FinitePlace K, 0 < w369295 v x := fun v => w640715 v hx
  unfold lhs
  exact mul_pos (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ =>
      pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (w204008 w hx)) _)
    (Finset.prod_pos fun v w573381 => Finset.prod_pos fun i _ =>
      div_pos (FinitePlace.pos_iff.mpr (hT v w573381 i)) (w484146 v))

theorem w064631 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (w254510 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (w461042 v i) ⬝ᵥ x ≠ 0) :
    Real.log (lhs L T w254510 w461042 x) =
      (∑ w : InfinitePlace K,
        (w.mult : ℝ) * ∑ i, (Real.log (w (L (w254510 w i) ⬝ᵥ x)) - Real.log (w467041 w x))) +
        ∑ v ∈ T, ∑ i, (Real.log (v (L (w461042 v i) ⬝ᵥ x)) - Real.log (w369295 v x)) := by
  have hnI : ∀ w : InfinitePlace K, 0 < w467041 w x := fun w => w204008 w hx
  have w484146 : ∀ v : FinitePlace K, 0 < w369295 v x := fun v => w640715 v hx
  have w584435 : ∀ w i, 0 < (w (L (w254510 w i) ⬝ᵥ x) / w467041 w x) ^ w.mult := fun w i =>
    pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (hnI w)) _
  have w567507 : ∀ v ∈ T, ∀ i, 0 < v (L (w461042 v i) ⬝ᵥ x) / w369295 v x := fun v w573381 i =>
    div_pos (FinitePlace.pos_iff.mpr (hT v w573381 i)) (w484146 v)
  unfold lhs
  rw [Real.log_mul (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => w584435 w i).ne'
      (Finset.prod_pos fun v w573381 => Finset.prod_pos fun i _ => w567507 v w573381 i).ne',
    Real.log_prod (fun w _ => (Finset.prod_pos fun i _ => w584435 w i).ne'),
    Real.log_prod (fun v w573381 => (Finset.prod_pos fun i _ => w567507 v w573381 i).ne')]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.log_prod (fun i _ => (w584435 w i).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow, Real.log_div (InfinitePlace.pos_iff.mpr (hI w i)).ne' (hnI w).ne']
  · refine Finset.sum_congr rfl fun v w573381 => ?_
    rw [Real.log_prod (fun i _ => (w567507 v w573381 i).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (FinitePlace.pos_iff.mpr (hT v w573381 i)).ne' (w484146 v).ne']

omit [NumberField K] in
theorem w476384 (w : InfinitePlace K) (m : ℕ) : w (m : K) = m := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField K] in
theorem w479685 (m : ℕ) : IsIntegral ℤ (m : K) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (m : ℤ)))

theorem w280814 {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (w254510 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (w461042 v i) ⬝ᵥ x ≠ 0) :
    w289223 (w911996.w539137 L' T w254510 w461042) (fun v i => w793941 v (L' (w461042 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (w254510 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T w254510 w461042 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w x) +
        n * Real.log (w285502 T) + n * Module.finrank ℚ K * c := by
  have hnI : ∀ w : InfinitePlace K, 0 < w467041 w x := fun w => w204008 w hx
  have w484146 : ∀ v : FinitePlace K, 0 < w369295 v x := fun v => w640715 v hx
  have w337887 : ∀ v : FinitePlace K, w369295 v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => w144084 v (hxi j)) zero_le_one
  have w303175 : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have w895501 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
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
      ∑ i, (Real.log (v (L (w461042 v i) ⬝ᵥ x)) - Real.log (w369295 v x)) + n * Real.log (w131120 v) := by
    intro v w573381
    have h1 : ∀ i, -((w793941 v (L' (w461042 v i) ⬝ᵥ x) : ℝ) * Real.log (w131120 v)) ≤
        (Real.log (v (L (w461042 v i) ⬝ᵥ x)) - Real.log (w369295 v x)) + Real.log (w131120 v) := by
      intro i
      have hy : 0 < v (L (w461042 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v w573381 i)
      have hy' : 0 < v (L' (w461042 v i) ⬝ᵥ x) := by
        rw [w303175]
        exact FinitePlace.pos_iff.mpr (mul_ne_zero (w895501 _) (hT v w573381 i))
      have hle : v (L' (w461042 v i) ⬝ᵥ x) ≤ v (L (w461042 v i) ⬝ᵥ x) := by
        rw [w303175, map_mul]
        exact mul_le_of_le_one_left (apply_nonneg v _)
          (w144084 v (w479685 _))
      have h2 := w896407 v (L' (w461042 v i) ⬝ᵥ x)
      have h3 := Real.log_le_log hy' hle
      have h4 := Real.log_nonpos (w484146 v).le (w337887 v)
      linarith
    calc -∑ i, (w793941 v (L' (w461042 v i) ⬝ᵥ x) : ℝ) * Real.log (w131120 v)
        = ∑ i, -((w793941 v (L' (w461042 v i) ⬝ᵥ x) : ℝ) * Real.log (w131120 v)) :=
          (Finset.sum_neg_distrib _).symm
      _ ≤ ∑ i, ((Real.log (v (L (w461042 v i) ⬝ᵥ x)) - Real.log (w369295 v x)) + Real.log (w131120 v)) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ i, (Real.log (v (L (w461042 v i) ⬝ᵥ x)) - Real.log (w369295 v x)) + n * Real.log (w131120 v) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have w169351 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => w857491 w
  have w743629 := Finset.sum_le_sum w165243
  rw [Finset.sum_add_distrib] at w169351 w743629
  rw [Finset.sum_neg_distrib] at w743629
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (w467041 w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (w467041 w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (w467041 w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have w694113 : ∑ v ∈ T, (n : ℝ) * Real.log (w131120 v) = n * Real.log (w285502 T) := by
    have w574061 : w285502 T = ∏ v ∈ T, w131120 v := rfl
    rw [← Finset.mul_sum, w574061,
      Real.log_prod fun v _ => (lt_of_lt_of_le two_pos (w165194 v)).ne']
  have w033666 := w064631 L T w254510 w461042 hx hI hT
  simp only [w289223, w911996.w539137]
  rw [e1] at w169351
  rw [w694113] at w743629
  linarith

end w403962.w560503
