module
public import Mathlib

@[expose] public section

namespace w439130.w056610.w322523

open NumberField Height Module Polynomial

noncomputable def w481558 (d : ℕ) (M : ℤ) : Finset ℤ[X] :=
  (Fintype.piFinset fun _ : Fin (d + 1) => Finset.Icc (-M) M).image
    fun c => ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)

theorem w199786 (d : ℕ) (M : ℤ) : (w481558 d M).card ≤ (2 * M.toNat + 1) ^ (d + 1) := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  exact Nat.pow_le_pow_left (by omega) _

theorem w911934 {d : ℕ} {M : ℤ} {p : ℤ[X]} (hp : p ∈ w481558 d M) :
    p.natDegree ≤ d := by
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hp
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
  exact Nat.lt_succ_iff.1 i.2

theorem w870244 {d : ℕ} {M : ℤ} {p : ℤ[X]} (hd : p.natDegree ≤ d) (hc : ∀ i, |p.coeff i| ≤ M) :
    p ∈ w481558 d M := by
  refine Finset.mem_image.2 ⟨fun i => p.coeff i, Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
  · exact Finset.mem_Icc.2 (abs_le.1 (hc i))
  · rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (p.coeff i))]
    exact (as_sum_range' p (d + 1) (Nat.lt_succ_of_le hd)).symm

theorem w508327 {F : Type*} [Field F] [NumberField F] {z : F} {B : ℝ}
    (hz : logHeight₁ z ≤ B) (φ : F →+* ℂ) : ‖φ z‖ ≤ Real.exp B := by
  rw [NumberField.logHeight₁_eq] at hz
  set v := InfinitePlace.mk φ
  have w573381 : (v z).posLog ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * (w z).posLog := by
    calc (v z).posLog ≤ (v.mult : ℝ) * (v z).posLog := by
          have : (1 : ℝ) ≤ v.mult := by exact_mod_cast v.one_le_mult
          nlinarith [Real.posLog_nonneg (x := v z)]
      _ ≤ _ := Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * (w z).posLog)
          (fun w _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ v)
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace F, (w z).posLog := finsum_nonneg fun w => Real.posLog_nonneg
  have w463900 : Real.log ‖φ z‖ ≤ B := by
    rw [← InfinitePlace.apply]
    exact (Real.posLog_apply ▸ le_max_right _ _ : Real.log _ ≤ _).trans (by linarith)
  rcases eq_or_lt_of_le (norm_nonneg (φ z)) with h | h
  · rw [← h]; positivity
  · exact (Real.log_le_iff_le_exp h).1 w463900

theorem w252662 {F : Type*} [Field F] [NumberField F] [DecidableEq F] {z : F} {B : ℝ}
    (hz : logHeight₁ z ≤ B) :
    ∃ n ∈ Finset.Icc 1 ⌊Real.exp B⌋₊, ∃ p ∈ w481558 (finrank ℚ F)
        ⌈max (Real.exp B * Real.exp B) 1 ^ finrank ℚ F *
          ((finrank ℚ F).choose (finrank ℚ F / 2) : ℝ)⌉,
      z ∈ ((p.map (algebraMap ℤ F)).roots.toFinset.image fun w => w / (n : F)) := by
  obtain ⟨n, w143865, hnle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ z
  have hmul : mulHeight₁ z ≤ Real.exp B := by
    rw [logHeight₁_eq_log_mulHeight₁] at hz
    exact (Real.log_le_iff_le_exp (mulHeight₁_pos z)).1 hz
  have hnB : (n : ℝ) ≤ Real.exp B := hnle.trans hmul
  refine ⟨n, Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 w143865, Nat.le_floor hnB⟩,
    minpoly ℤ ((n : F) * z), ?_, ?_⟩
  · set w := (n : F) * z
    have hnorm : ∀ φ : F →+* ℂ, ‖φ w‖ ≤ Real.exp B * Real.exp B := fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul hnB (w508327 hz φ) (norm_nonneg _) (Real.exp_pos B).le
    have w428092 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine w870244 ?_ fun i => ?_
    · have w795580 := minpoly.natDegree_le (A := ℚ) w
      rwa [w428092, natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℚ))] at w795580
    · have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) hnorm i
      rw [w428092, coeff_map] at hc
      have hc' : ((|(minpoly ℤ w).coeff i| : ℤ) : ℝ) ≤
          max (Real.exp B * Real.exp B) 1 ^ finrank ℚ F *
            ((finrank ℚ F).choose (finrank ℚ F / 2) : ℝ) := by
        rw [Int.cast_abs]
        simpa [Rat.norm_cast_real, Int.norm_eq_abs] using hc
      exact Int.cast_le.1 (hc'.trans (Int.le_ceil _))
  · refine Finset.mem_image.2 ⟨(n : F) * z, Multiset.mem_toFinset.2 ?_, ?_⟩
    · rw [mem_roots ((minpoly.monic hint).map _).ne_zero, IsRoot, eval_map, ← aeval_def]
      exact minpoly.aeval ℤ _
    · exact mul_div_cancel_left₀ z (Nat.cast_ne_zero.2 w143865)

theorem w724811 (b : ℕ) : Real.exp b ≤ (3 : ℝ) ^ b := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) b

theorem w377946 (d b : ℕ) :
    ⌈max (Real.exp b * Real.exp b) 1 ^ d * (d.choose (d / 2) : ℝ)⌉ ≤
      ((2 ^ d * 9 ^ (b * d) : ℕ) : ℤ) := by
  refine Int.ceil_le.2 ?_
  have w004267 : Real.exp b * Real.exp b ≤ (9 : ℝ) ^ b := by
    have h3 := w724811 b
    calc Real.exp b * Real.exp b ≤ (3 : ℝ) ^ b * 3 ^ b :=
          mul_le_mul h3 h3 (Real.exp_pos _).le (by positivity)
      _ = (9 : ℝ) ^ b := by rw [← mul_pow]; norm_num
  have hmax : max (Real.exp b * Real.exp b) 1 ≤ (9 : ℝ) ^ b := max_le w004267 (one_le_pow₀ (by norm_num))
  have w462571 : max (Real.exp b * Real.exp b) 1 ^ d ≤ (9 : ℝ) ^ (b * d) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (le_max_right _ _ |>.trans' zero_le_one) hmax d
  have hch : (d.choose (d / 2) : ℝ) ≤ (2 : ℝ) ^ d := by
    exact_mod_cast Nat.choose_le_two_pow d (d / 2)
  push_cast
  calc max (Real.exp b * Real.exp b) 1 ^ d * (d.choose (d / 2) : ℝ) ≤ (9 : ℝ) ^ (b * d) * 2 ^ d :=
        mul_le_mul w462571 hch (by positivity) (by positivity)
    _ = 2 ^ d * 9 ^ (b * d) := mul_comm _ _

theorem w793233 (F : Type*) [Field F] [NumberField F] (b : ℕ) :
    ∃ T : Finset F, {z : F | logHeight₁ z ≤ b} ⊆ T ∧
      T.card ≤ 3 ^ b * (2 * (2 ^ finrank ℚ F * 9 ^ (b * finrank ℚ F)) + 1) ^ (finrank ℚ F + 1) *
        finrank ℚ F := by
  classical
  set M : ℤ := ⌈max (Real.exp b * Real.exp b) 1 ^ finrank ℚ F *
    ((finrank ℚ F).choose (finrank ℚ F / 2) : ℝ)⌉
  refine ⟨(Finset.Icc 1 ⌊Real.exp b⌋₊ ×ˢ w481558 (finrank ℚ F) M).biUnion
    fun q => (q.2.map (algebraMap ℤ F)).roots.toFinset.image fun w => w / (q.1 : F),
    fun z hz => ?_, ?_⟩
  · obtain ⟨n, hn, p, hp, w042980⟩ := w252662 hz
    exact Finset.mem_biUnion.2 ⟨(n, p), Finset.mem_product.2 ⟨hn, hp⟩, w042980⟩
  have hM : M.toNat ≤ 2 ^ finrank ℚ F * 9 ^ (b * finrank ℚ F) :=
    Int.toNat_le.2 (w377946 _ _)
  refine Finset.card_biUnion_le.trans ?_
  have hq : ∀ q ∈ Finset.Icc 1 ⌊Real.exp b⌋₊ ×ˢ w481558 (finrank ℚ F) M,
      ((q.2.map (algebraMap ℤ F)).roots.toFinset.image fun w => w / (q.1 : F)).card ≤ finrank ℚ F :=
    fun q hq => by
      refine Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ?_)
      exact (card_roots' _).trans ((natDegree_map_le).trans
        (w911934 (Finset.mem_product.1 hq).2))
  refine (Finset.sum_le_sum hq).trans ?_
  rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
  refine Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.floor_le_of_le (by exact_mod_cast w724811 b)) ?_)
  exact (w199786 _ _).trans (Nat.pow_le_pow_left (by omega) _)

end w439130.w056610.w322523
