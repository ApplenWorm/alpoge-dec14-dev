import P.M00167
import P.M92845

namespace w595962

open w242173.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

private theorem w861314 {t : ℝ} (ht : 0 < t) (v : ℝ) (s : Finset ℤ) :
    ∑ l ∈ s, Real.exp (-(t * |v + l|)) ≤ 2 + 2 / t := by
  have w575353 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have r1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  have hg := hasSum_geometric_of_lt_one w575353 r1
  have hs := (Equiv.addRight ⌊v⌋).hasSum_iff.2 (hg.int_rec hg)
  have w220495 : ∀ m : ℤ, Real.exp (-(t * |Int.fract v + m|)) ≤
      (Int.rec (fun n => Real.exp (-t) ^ n) (fun n => Real.exp (-t) ^ n) m : ℝ) := by
    have key : ∀ (n : ℕ) (y : ℝ), (n : ℝ) ≤ |y| → Real.exp (-(t * |y|)) ≤ Real.exp (-t) ^ n := fun n y h => by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by nlinarith)
    have w085608 := Int.fract_nonneg v
    have f1 := Int.fract_lt_one v
    rintro (n | n)
    · refine key n _ (le_trans ?_ (le_abs_self _))
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      linarith
    · refine key n _ (le_trans ?_ (neg_le_abs _))
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      linarith
  have hle : (1 - Real.exp (-t))⁻¹ ≤ 1 + 1 / t := by
    have h1 : Real.exp (-t) * (t + 1) ≤ 1 := by
      calc Real.exp (-t) * (t + 1) ≤ Real.exp (-t) * Real.exp t :=
            mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) w575353
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [inv_le_iff_one_le_mul₀ (by linarith), show 1 + 1 / t = (t + 1) / t by field_simp, div_mul_eq_mul_div,
      one_le_div ht]
    nlinarith
  refine le_trans ?_ ((sum_le_hasSum s (fun l _ => ?_) hs).trans ?_)
  · refine Finset.sum_le_sum fun l _ => le_trans (le_of_eq ?_) (w220495 (l + ⌊v⌋))
    rw [Int.cast_add, Int.fract]
    congr 4
    ring
  · exact (Real.exp_pos _).le.trans (w220495 (l + ⌊v⌋))
  · calc _ ≤ (1 + 1 / t) + (1 + 1 / t) := add_le_add hle hle
      _ = _ := by ring

omit [DecidableEq ν] in
theorem w658558 {t : ℝ} (ht : 0 < t) (v : ν → ℝ) :
    (Summable fun l : ν → ℤ => Real.exp (-(t * ∑ i, |v i + l i|))) ∧
      ∑' l : ν → ℤ, Real.exp (-(t * ∑ i, |v i + l i|)) ≤ (2 + 2 / t) ^ Fintype.card ν := by
  classical
  have key : ∀ s : Finset (ν → ℤ), ∑ l ∈ s, Real.exp (-(t * ∑ i, |v i + l i|)) ≤ (2 + 2 / t) ^ Fintype.card ν := by
    intro s
    set u : Finset ℤ := s.biUnion fun l => Finset.univ.image l
    have hs : s ⊆ Fintype.piFinset fun _ : ν => u := fun l hl =>
      Fintype.mem_piFinset.2 fun i => Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
    calc ∑ l ∈ s, Real.exp (-(t * ∑ i, |v i + l i|))
        ≤ ∑ l ∈ Fintype.piFinset fun _ : ν => u, Real.exp (-(t * ∑ i, |v i + l i|)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le
      _ = ∏ i : ν, ∑ k ∈ u, Real.exp (-(t * |v i + k|)) := by
          rw [Finset.prod_univ_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      _ ≤ ∏ _i : ν, (2 + 2 / t) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
            fun i _ => w861314 ht (v i) u
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  exact ⟨summable_of_sum_le (fun _ => (Real.exp_pos _).le) key,
    Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) key⟩

omit [DecidableEq ν] in
theorem w631403 (v : ν → ℝ) : (Summable fun l : ν → ℤ => Real.exp (-∑ i, |v i + l i|)) ∧
    ∑' l : ν → ℤ, Real.exp (-∑ i, |v i + l i|) ≤ 4 ^ Fintype.card ν := by
  simpa only [one_mul, show (2 : ℝ) + 2 / 1 = 4 by norm_num] using w658558 one_pos v

omit [DecidableEq ν] in
theorem w083103 (s x : ν → ℝ) : ‖w210963 Ω s x‖ = Real.exp (-(Real.pi * w463381 Ω x)) := by
  have h : (w040329 x ⬝ᵥ Ω *ᵥ w040329 x).im = w463381 Ω x := by
    simp [w463381, w040329, dotProduct, mulVec, Complex.im_sum]
  rw [w210963, w929164, add_im, h]
  simp [w040329, dotProduct, Complex.im_sum]

omit [DecidableEq ν] in
theorem w965236 (h : (Ω.map im).PosDef) : ∃ K, w652623 K Ω := by
  obtain ⟨c, c0, hc⟩ := w054802 h
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / c)
  refine ⟨K, fun x => ?_⟩
  have h1 : ∑ i, x i ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun i _ => abs_nonneg (x i)
  have h2 : 1 ≤ K * c := (div_le_iff₀ c0).1 hK
  calc ∑ i, x i ^ 2 ≤ K * c * (∑ i, |x i|) ^ 2 := h1.trans (le_mul_of_one_le_left (sq_nonneg _) h2)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc x) K.cast_nonneg

omit [DecidableEq ν] in
theorem w652623.w499241 {K : ℕ} (k : w652623 K Ω) (h : Ω.IsSymm) : w421579 Ω := by
  refine ⟨h, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => ?_) fun x hx => ?_⟩
  · simp [h.apply i j]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have h1 : 0 < ∑ i, x i ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_iff.2 hi⟩
    exact (pos_iff_pos_of_mul_pos (h1.trans_le (k x))).1 (lt_of_le_of_ne K.cast_nonneg fun e => by
      simpa [← e, h1.not_ge] using k x)

omit [DecidableEq ν] in
theorem w751397 (j : Option ν) : w668776 fun x : ν → ℝ => j.elim 1 fun i => (x i : ℂ) := by
  intro x
  have h0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  cases j with
  | none => simpa using h0
  | some i =>
    have := Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h1 := Real.add_one_le_exp (∑ i, |x i|)
    simp only [Option.elim_some, norm_real, Real.norm_eq_abs]
    linarith

omit [DecidableEq ν] in
theorem w999173 {D : Matrix ν ν ℂ} (h : ∀ i j, ‖D i j‖ ≤ 1) : w668776 fun x : ν → ℝ => w040329 x ⬝ᵥ D *ᵥ w040329 x := by
  intro x
  have h0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ‖w040329 x ⬝ᵥ D *ᵥ w040329 x‖ ≤ (∑ i, |x i|) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, w040329, norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (abs_nonneg _)
    rw [norm_mul, w040329, norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (h i j)
  have h2 := Real.sum_le_exp_of_nonneg h0 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2
  norm_num at h2
  nlinarith [mul_nonneg h0 (sq_nonneg (∑ i, |x i| - 3 / 2))]

end w595962
