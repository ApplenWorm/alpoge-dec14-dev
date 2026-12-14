module
public import P.M59217

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

namespace w115111

variable {g : ℕ}

def w329594 (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) : ℝ :=
  ∑ j, ∑ k, u j * (τ j k).im * u k

theorem w460195 (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) :
    w329594 τ u = star u ⬝ᵥ ((τ.map Complex.im) *ᵥ u) := by
  simp only [w329594, dotProduct, mulVec, Matrix.map_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem w178953 (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) (u : Fin g → ℝ) :
    w329594 τ (r • u) = r ^ 2 * w329594 τ u := by
  simp only [w329594, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem w056472 (u : Fin g → ℝ) : ∑ j, u j ^ 2 ≤ g * ‖u‖ ^ 2 := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin g)), u j ^ 2 ≤ ‖u‖ ^ 2 := by
    intro j _
    have h1 : ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u j
    rw [Real.norm_eq_abs] at h1
    rw [← sq_abs (u j)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ∑ j, u j ^ 2 ≤ ∑ _j : Fin g, ‖u‖ ^ 2 := Finset.sum_le_sum h
    _ = g * ‖u‖ ^ 2 := by simp

theorem w489026 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    ∃ l : ℝ, 0 < l ∧ ∀ u : Fin g → ℝ,
      l * ∑ j, u j ^ 2 ≤ ∑ j, ∑ k, u j * (τ j k).im * u k := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    exact ⟨1, one_pos, fun u => by simp⟩
  have hpos : ∀ u : Fin g → ℝ, u ≠ 0 → 0 < w329594 τ u := by
    intro u hu
    rw [w460195]
    exact hτ.2.dotProduct_mulVec_pos hu
  have hcont : Continuous (w329594 τ) := by
    unfold w329594
    fun_prop
  have w713276 : (Metric.sphere (0 : Fin g → ℝ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    simp [pi_norm_const]
  obtain ⟨u₀, w407711, w159613⟩ :=
    (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn w713276 hcont.continuousOn
  have w134152 : u₀ ≠ 0 := by
    rintro rfl
    simp at w407711
  set m := w329594 τ u₀ with hm
  have w155656 : 0 < m := hpos u₀ w134152
  have w453817 : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨m / g, div_pos w155656 w453817, fun u => ?_⟩
  change m / g * ∑ j, u j ^ 2 ≤ w329594 τ u
  by_cases hu : u = 0
  · subst hu
    simp [w329594]
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have w573381 : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have h1 : m ≤ w329594 τ (‖u‖⁻¹ • u) := w159613 w573381
  have h2 : w329594 τ u = ‖u‖ ^ 2 * w329594 τ (‖u‖⁻¹ • u) := by
    rw [w178953, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  have h3 := w056472 u
  rw [h2]
  calc m / g * ∑ j, u j ^ 2 ≤ m / g * (g * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (div_pos w155656 w453817).le
    _ = ‖u‖ ^ 2 * m := by field_simp
    _ ≤ ‖u‖ ^ 2 * w329594 τ (‖u‖⁻¹ • u) := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem w402575 {g : ℕ} (h : Fin g → ℤ → ℝ) (h0 : ∀ j n, 0 ≤ h j n)
    (hs : ∀ j, Summable (h j)) : Summable (fun n : Fin g → ℤ => ∏ j, h j (n j)) := by
  induction g with
  | zero => exact (hasSum_fintype _).summable
  | succ g ih =>
    have w220781 := ih (fun j => h j.succ) (fun j n => h0 _ n) (fun j => hs _)
    have w728137 := Summable.mul_of_nonneg (hs 0) w220781 (fun n => h0 0 n)
      (fun n => Finset.prod_nonneg fun j _ => h0 _ _)
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    refine w728137.congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem w142034 {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable (fun n : ℤ => Real.exp (-(c * ((n : ℝ) + a) ^ 2))) := by
  have hT : 0 < c / Real.pi := div_pos hc Real.pi_pos
  refine (summable_pow_mul_jacobiTheta₂_term_bound (|a| * c / Real.pi) hT 0).of_nonneg_of_le
    (fun n => (Real.exp_pos _).le) fun n => ?_
  simp only [pow_zero, one_mul]
  rw [Real.exp_le_exp, Int.cast_abs]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have key : -Real.pi * (c / Real.pi * (n : ℝ) ^ 2 - 2 * (|a| * c / Real.pi) * |(n : ℝ)|) =
      -(c * ((n : ℝ) ^ 2 - 2 * |a| * |(n : ℝ)|)) := by
    field_simp
  rw [key, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by
    rw [← abs_mul]
    exact neg_abs_le _
  nlinarith [sq_nonneg a]

theorem w994939 {l : ℝ} (hl : 0 < l) (α : Fin g → ℝ) :
    Summable (fun n : Fin g → ℤ => (1 + ∑ j, ((n j : ℝ) + α j) ^ 2) *
      Real.exp (-(l * ∑ j, ((n j : ℝ) + α j) ^ 2))) := by
  have hbase : Summable (fun n : Fin g → ℤ => ∏ j, Real.exp (-(l / 2 * ((n j : ℝ) + α j) ^ 2))) :=
    w402575 (fun j n => Real.exp (-(l / 2 * ((n : ℝ) + α j) ^ 2)))
      (fun _ _ => (Real.exp_pos _).le) fun j => w142034 (half_pos hl) (α j)
  refine (hbase.mul_left (1 + 2 / l)).of_nonneg_of_le (fun n => ?_) fun n => ?_
  · have : 0 ≤ ∑ j, ((n j : ℝ) + α j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  · rw [← Real.exp_sum]
    set s := ∑ j, ((n j : ℝ) + α j) ^ 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum : ∑ j, -(l / 2 * ((n j : ℝ) + α j) ^ 2) = -(l / 2 * s) := by
      rw [hs, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [hsum]
    have e1 : Real.exp (-(l * s)) = Real.exp (-(l / 2 * s)) * Real.exp (-(l / 2 * s)) := by
      rw [← Real.exp_add]
      ring_nf
    have e2 : l / 2 * s ≤ Real.exp (l / 2 * s) := by
      have := Real.add_one_le_exp (l / 2 * s)
      linarith
    have w694113 : s * Real.exp (-(l / 2 * s)) ≤ 2 / l := by
      have hx : Real.exp (l / 2 * s) * Real.exp (-(l / 2 * s)) = 1 := by
        rw [← Real.exp_add]; simp
      have : l / 2 * s * Real.exp (-(l / 2 * s)) ≤ 1 := by
        calc l / 2 * s * Real.exp (-(l / 2 * s))
            ≤ Real.exp (l / 2 * s) * Real.exp (-(l / 2 * s)) :=
              mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
          _ = 1 := hx
      rw [le_div_iff₀ hl]
      nlinarith
    have w033666 : Real.exp (-(l / 2 * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ l / 2 * s := by positivity
      linarith
    rw [e1]
    have hE := Real.exp_pos (-(l / 2 * s))
    nlinarith [mul_le_mul_of_nonneg_right w694113 hE.le, mul_le_mul_of_nonneg_right w033666 hE.le]

def w365459 (p : w574215 g) : ℤ := if p.1.1 = p.1.2 then 1 else 2

theorem w352386 {R : Type*} [CommRing R] (f : Fin g → Fin g → R)
    (hf : ∀ j k, f j k = f k j) :
    ∑ p : w574215 g, (w365459 p : R) * f p.1.1 p.1.2 = ∑ j, ∑ k, f j k := by
  rw [← Fintype.sum_prod_type']
  have h1 : ∑ p : w574215 g, (w365459 p : R) * f p.1.1 p.1.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2),
        ((if q.1 = q.2 then 1 else 2 : ℤ) : R) * f q.1 q.2 := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2))
      (p := fun q => q.1 ≤ q.2) (by simp)]
    rfl
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin g × Fin g => q.1 ≤ q.2)]
  have h2 : ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => ¬ q.1 ≤ q.2), f q.1 q.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 < q.2), f q.1 q.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp [hf]
  have h3 : ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 < q.2), f q.1 q.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2),
        (if q.1 = q.2 then 0 else f q.1 q.2) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : q.1 = q.2
    · simp [h]
    · simp [h, lt_iff_le_and_ne]
  rw [h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> push_cast <;> ring

def w929377 {M : ℕ} (c : w935068 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

def w742263 {M : ℕ} (c : w935068 g M) (n : Fin g → ℤ) : w574215 g → ℤ :=
  fun p => w365459 p * w929377 c n p.1.1 * w929377 c n p.1.2

theorem w691547 {M : ℕ} (c : w935068 g M) (n : Fin g → ℤ) :
    w232899 (w742263 c n) := by
  intro x
  have h := w352386 (R := ℝ)
    (fun j k => (w929377 c n j : ℝ) * x j * ((w929377 c n k : ℝ) * x k))
    (fun j k => by ring)
  have h2 : ∑ p : w574215 g, (w742263 c n p : ℝ) * x p.1.1 * x p.1.2 =
      (∑ j, (w929377 c n j : ℝ) * x j) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, ← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [w742263]
    push_cast
    ring
  rw [h2]
  positivity

def w362851 {M : ℕ} (c : w935068 g M) (n : Fin g → ℤ) (j : Fin g) : ℝ :=
  n j + ((c.1 j : ℕ) : ℝ) / M

theorem w986356 {M : ℕ} (c : w935068 g M) (n : Fin g → ℤ) :
    w659792 c n = fun j => ((w362851 c n j : ℝ) : ℂ) := by
  funext j
  simp [w659792, w362851]

theorem w503445 {M : ℕ} (hM : 0 < M) (c : w935068 g M) (n : Fin g → ℤ)
    (j : Fin g) : ((w929377 c n j : ℤ) : ℂ) = M * w659792 c n j := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [w929377, w659792]
  push_cast
  field_simp

theorem w985011 {M : ℕ} (hM : 0 < M) (c : w935068 g M)
    (n : Fin g → ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    w075646 (2 * M ^ 2) (w742263 c n) τ =
      exp (Real.pi * I * (w659792 c n ⬝ᵥ τ *ᵥ w659792 c n)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := w352386 (R := ℂ)
    (fun j k => (w929377 c n j : ℂ) * τ j k * w929377 c n k)
    (fun j k => by rw [hτ.apply j k]; ring)
  have hsum : ∑ p : w574215 g, (w742263 c n p : ℂ) * τ p.1.1 p.1.2 =
      (M : ℂ) ^ 2 * (w659792 c n ⬝ᵥ τ *ᵥ w659792 c n) := by
    calc ∑ p : w574215 g, (w742263 c n p : ℂ) * τ p.1.1 p.1.2
        = ∑ p : w574215 g, (w365459 p : ℂ) * ((w929377 c n p.1.1 : ℂ) *
            τ p.1.1 p.1.2 * w929377 c n p.1.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [w742263]
          push_cast
          ring
      _ = ∑ j, ∑ k, (w929377 c n j : ℂ) * τ j k * w929377 c n k := h
      _ = (M : ℂ) ^ 2 * (w659792 c n ⬝ᵥ τ *ᵥ w659792 c n) := by
          simp only [w503445 hM, dotProduct, mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          ring
  unfold w075646
  rw [hsum]
  congr 1
  push_cast
  field_simp

def w135789 {M : ℕ} (c : w935068 g M) (n : Fin g → ℤ) : ℂ :=
  exp (2 * Real.pi * I * (w659792 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))

theorem w919970 {M : ℕ} (hM : 0 < M) (c : w935068 g M)
    (n : Fin g → ℤ) : IsAlgebraic ℚ (w135789 c n) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ((M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I *
      (w659792 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M)) =
      ((∑ j, w929377 c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [dotProduct, w929377, w659792, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have w462571 : w135789 c n ^ (M ^ 2) = 1 := by
    rw [w135789, ← Complex.exp_nat_mul, key, Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨Polynomial.X ^ (M ^ 2) - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (by positivity) 1, ?_⟩
  simp [w462571]

theorem w271168 {M : ℕ} (c : w935068 g M) (n : Fin g → ℤ) :
    ‖w135789 c n‖ = 1 := by
  have h : (w659792 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M) =
      ((∑ j, w362851 c n j * (((c.2 j : ℕ) : ℝ) / M) : ℝ) : ℂ) := by
    rw [w986356]
    simp [dotProduct]
  rw [w135789, h, Complex.norm_exp]
  simp

theorem w941081 (τ : Matrix (Fin g) (Fin g) ℂ) (r : Fin g → ℝ) :
    ((fun j => (r j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (r j : ℂ)).im =
      ∑ j, ∑ k, r j * (τ j k).im * r k := by
  simp only [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.mul_im]
  ring

theorem w012759 {M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M) :
    w667951 M τ c = ∑' n : Fin g → ℤ,
      exp (Real.pi * I * (w659792 c n ⬝ᵥ τ *ᵥ w659792 c n)) * w135789 c n := by
  simp only [w667951, w304546, w135789, Pi.zero_apply, zero_add,
    ← Complex.exp_add]
  rfl

theorem w137988 {N : Type*} (hN : Finite N) (d : N → ℂ)
    (hd : ∀ n, IsAlgebraic ℚ (d n)) : IsAlgebraic ℚ (∑' n, d n) := by
  have := Fintype.ofFinite N
  rw [tsum_fintype, w933406]
  exact Subalgebra.sum_mem _ fun n _ => w933406.mp (hd n)

theorem w613206 {M : ℕ} (hM : 0 < M) (c : w935068 g M)
    (T : w574215 g → ℤ) : Set.Finite {n : Fin g → ℤ | w742263 c n = T} := by
  let B : Fin g → ℤ := fun j => T ⟨(j, j), le_rfl⟩
  refine (Fintype.piFinset fun j => Finset.Icc (-B j) (B j)).finite_toSet.subset ?_
  intro n hn
  change w742263 c n = T at hn
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_coe]
  intro j
  have hdiag : w929377 c n j * w929377 c n j = B j := by
    simp [B, ← hn, w742263, w365459]
  have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := by positivity
  have haM : ((c.1 j : ℕ) : ℤ) < M := by exact_mod_cast (c.1 j).isLt
  have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have hsq : n j * n j ≤ B j := by
    rw [← hdiag]
    simp only [w929377]
    rcases le_or_gt 0 (n j) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr hM1) h]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hM1) (show (0 : ℤ) ≤ -n j - 1 by omega)]
  have h1 := Int.le_self_sq (n j)
  have h2 := Int.le_self_sq (-n j)
  constructor <;> nlinarith

theorem w613178 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {l : ℝ}
    (hl : ∀ u : Fin g → ℝ, l * ∑ j, u j ^ 2 ≤ ∑ j, ∑ k, u j * (τ j k).im * u k)
    (c : w935068 g M) (n : Fin g → ℤ) :
    ‖exp (Real.pi * I * (w659792 c n ⬝ᵥ τ *ᵥ w659792 c n))‖ ≤
      Real.exp (-(Real.pi * l * ∑ j, w362851 c n j ^ 2)) := by
  rw [Complex.norm_exp, w986356]
  refine Real.exp_le_exp.mpr ?_
  have h := hl (w362851 c n)
  have w795422 : (Real.pi * I * ((fun j => (w362851 c n j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (w362851 c n j : ℂ))).re =
      -(Real.pi * ∑ j, ∑ k, w362851 c n j * (τ j k).im * w362851 c n k) := by
    rw [← w941081]
    simp [Complex.mul_re]
  rw [w795422]
  nlinarith [Real.pi_pos]

theorem w557379 {M : ℕ} {l : ℝ} (hl : 0 < l) (c : w935068 g M) :
    Summable fun n : Fin g → ℤ => (1 + ∑ j, w362851 c n j ^ 2) *
      Real.exp (-(Real.pi * l * ∑ j, w362851 c n j ^ 2)) :=
  w994939 (mul_pos Real.pi_pos hl) (fun j => ((c.1 j : ℕ) : ℝ) / M)

theorem w385242 {M : ℕ} (hM : 0 < M) (c : w935068 g M) :
    ∃ e, w935909 (2 * M ^ 2) e (fun τ => w667951 M τ c) := by
  refine ⟨fun T => ∑' n : {n // w742263 c n = T}, w135789 c n, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨⟨n, hn⟩⟩ : Nonempty {n // w742263 c n = T} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hT tsum_empty
    rw [← hn]
    exact w691547 c n
  · intro T
    exact w137988 (w613206 hM c T).to_subtype _
      fun n => w919970 hM c n
  · intro τ hτ
    obtain ⟨l, w308160, hl⟩ := w489026 hτ
    have w220495 : ∀ n, w135789 c n * w075646 (2 * M ^ 2) (w742263 c n) τ =
        exp (Real.pi * I * (w659792 c n ⬝ᵥ τ *ᵥ w659792 c n)) * w135789 c n := by
      intro n
      rw [w985011 hM c n hτ.1, mul_comm]
    have hs : Summable fun n => ‖w135789 c n * w075646 (2 * M ^ 2)
        (w742263 c n) τ‖ := by
      refine (w557379 w308160 c).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun n => ?_
      rw [w220495, norm_mul, w271168, mul_one]
      refine (w613178 hl c n).trans ?_
      have h0 : 0 ≤ ∑ j, w362851 c n j ^ 2 := by positivity
      nlinarith [Real.exp_pos (-(Real.pi * l * ∑ j, w362851 c n j ^ 2))]
    refine w495266 _ _ τ hs ?_
    show HasSum _ (w667951 M τ c)
    rw [w012759]
    simp only [w220495] at hs ⊢
    exact hs.of_norm.hasSum

theorem w092718 (p : w574215 g) (u : Fin g → ℂ) :
    u ⬝ᵥ w629181 p *ᵥ u = 2 * u p.1.1 * u p.1.2 := by
  simp only [w629181, add_mulVec, dotProduct_add]
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq]
  ring

theorem w695283 (τ D : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (u : Fin g → ℂ) :
    u ⬝ᵥ (τ + t • D) *ᵥ u = u ⬝ᵥ τ *ᵥ u + t * (u ⬝ᵥ D *ᵥ u) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem w798500 (r : Fin g → ℝ) (j k : Fin g) : |r j * r k| ≤ ∑ i, r i ^ 2 := by
  have hj : r j ^ 2 ≤ ∑ i, r i ^ 2 :=
    Finset.single_le_sum (f := fun i => r i ^ 2) (fun i _ => sq_nonneg (r i)) (Finset.mem_univ j)
  have hk : r k ^ 2 ≤ ∑ i, r i ^ 2 :=
    Finset.single_le_sum (f := fun i => r i ^ 2) (fun i _ => sq_nonneg (r i)) (Finset.mem_univ k)
  rw [abs_mul]
  nlinarith [sq_nonneg (|r j| - |r k|), sq_abs (r j), sq_abs (r k)]

theorem w385122 {M : ℕ} (hM : 0 < M) (c : w935068 g M)
    (n : Fin g → ℤ) (j k : Fin g) : IsAlgebraic ℚ (w659792 c n j * w659792 c n k) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : algebraMap ℚ ℂ ((M : ℚ) ^ 2)⁻¹ = ((M : ℂ) ^ 2)⁻¹ := by simp
  have h : w659792 c n j * w659792 c n k = ((w929377 c n j * w929377 c n k : ℤ) :
      ℂ) * algebraMap ℚ ℂ ((M : ℚ) ^ 2)⁻¹ := by
    rw [hq]
    push_cast
    rw [w503445 hM, w503445 hM]
    field_simp
  rw [h, w933406]
  exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.algebraMap_mem _ _)

theorem w275607 {M : ℕ} (c : w935068 g M) (p : w574215 g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    HasSum (fun n : Fin g → ℤ => w659792 c n p.1.1 * w659792 c n p.1.2 *
      (exp (Real.pi * I * (w659792 c n ⬝ᵥ τ *ᵥ w659792 c n)) * w135789 c n))
      (w424508 M τ c p) := by
  obtain ⟨l, w308160, hl⟩ := w489026 hτ
  set D := w629181 p
  let F : (Fin g → ℤ) → ℂ → ℂ := fun n t =>
    exp (Real.pi * I * (w659792 c n ⬝ᵥ (τ + t • D) *ᵥ w659792 c n)) * w135789 c n
  have hF : ∀ n, F n = fun t => exp (Real.pi * I * ((w659792 c n ⬝ᵥ τ *ᵥ w659792 c n) +
      t * (2 * w659792 c n p.1.1 * w659792 c n p.1.2))) * w135789 c n := by
    intro n
    funext t
    simp only [F, w695283, D, w092718]
  have hderiv : ∀ n, HasDerivAt (F n) (exp (Real.pi * I * (w659792 c n ⬝ᵥ τ *ᵥ
      w659792 c n)) * (Real.pi * I * (2 * w659792 c n p.1.1 * w659792 c n p.1.2)) *
      w135789 c n) 0 := by
    intro n
    rw [hF n]
    have hG := (((hasDerivAt_id (0 : ℂ)).mul_const
      (2 * w659792 c n p.1.1 * w659792 c n p.1.2)).const_add
      (w659792 c n ⬝ᵥ τ *ᵥ w659792 c n)).const_mul ((Real.pi : ℂ) * I)
    have := (hG.cexp).mul_const (w135789 c n)
    simpa using this
  have hbound : ∀ n, ∀ t ∈ Metric.ball (0 : ℂ) (l / 4), ‖F n t‖ ≤
      (1 + ∑ j, w362851 c n j ^ 2) *
        Real.exp (-(Real.pi * (l / 2) * ∑ j, w362851 c n j ^ 2)) := by
    intro n t ht
    rw [mem_ball_zero_iff] at ht
    have hS : 0 ≤ ∑ j, w362851 c n j ^ 2 := by positivity
    have hB := w798500 (w362851 c n) p.1.1 p.1.2
    have hq := hl (w362851 c n)
    have hti : |t.im| ≤ ‖t‖ := Complex.abs_im_le_norm t
    have w795422 : (Real.pi * I * ((w659792 c n ⬝ᵥ τ *ᵥ w659792 c n) +
        t * (2 * w659792 c n p.1.1 * w659792 c n p.1.2))).re =
        -(Real.pi * ((∑ j, ∑ k, w362851 c n j * (τ j k).im * w362851 c n k) +
          t.im * (2 * (w362851 c n p.1.1 * w362851 c n p.1.2)))) := by
      rw [w986356, ← w941081]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.re_ofNat,
        Complex.im_ofNat]
      ring
    rw [hF n, norm_mul, w271168, mul_one, Complex.norm_exp, w795422]
    have w728137 : -(‖t‖ * (2 * |w362851 c n p.1.1 * w362851 c n p.1.2|)) ≤
        t.im * (2 * (w362851 c n p.1.1 * w362851 c n p.1.2)) := by
      have := abs_mul t.im (2 * (w362851 c n p.1.1 * w362851 c n p.1.2))
      have h2 := neg_abs_le (t.im * (2 * (w362851 c n p.1.1 * w362851 c n p.1.2)))
      rw [this, abs_mul, abs_two] at h2
      nlinarith [abs_nonneg (w362851 c n p.1.1 * w362851 c n p.1.2)]
    have w354342 : Real.exp (-(Real.pi * ((∑ j, ∑ k, w362851 c n j * (τ j k).im *
        w362851 c n k) + t.im * (2 * (w362851 c n p.1.1 * w362851 c n p.1.2))))) ≤
        Real.exp (-(Real.pi * (l / 2) * ∑ j, w362851 c n j ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hnorm : ‖t‖ * (2 * |w362851 c n p.1.1 * w362851 c n p.1.2|) ≤
          l / 2 * ∑ j, w362851 c n j ^ 2 := by
        have := norm_nonneg t
        nlinarith [abs_nonneg (w362851 c n p.1.1 * w362851 c n p.1.2)]
      nlinarith [Real.pi_pos]
    refine w354342.trans ?_
    nlinarith [Real.exp_pos (-(Real.pi * (l / 2) * ∑ j, w362851 c n j ^ 2))]
  have hdiff : ∀ n, Differentiable ℂ (F n) := by
    intro n
    rw [hF n]
    fun_prop
  have hsum := hasSum_deriv_of_summable_norm (w557379 (half_pos w308160) c)
    (fun n => (hdiff n).differentiableOn) Metric.isOpen_ball hbound
    (Metric.mem_ball_self (by positivity : (0 : ℝ) < l / 4))
  have w962453 : (fun w => ∑' n, F n w) = fun t => w667951 M (τ + t • D) c := by
    funext t
    rw [w012759]
  rw [w962453] at hsum
  have h2 := hsum.div_const (2 * Real.pi * I)
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  convert h2 using 1
  all_goals first
    | rfl
    | (funext n
       rw [(hderiv n).deriv]
       field_simp)

theorem w162207 {M : ℕ} (hM : 0 < M) (c : w935068 g M)
    (p : w574215 g) :
    ∃ e, w935909 (2 * M ^ 2) e (fun τ => w424508 M τ c p) := by
  refine ⟨fun T => ∑' n : {n // w742263 c n = T},
    w659792 c n p.1.1 * w659792 c n p.1.2 * w135789 c n, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨⟨n, hn⟩⟩ : Nonempty {n // w742263 c n = T} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hT tsum_empty
    rw [← hn]
    exact w691547 c n
  · intro T
    refine w137988 (w613206 hM c T).to_subtype _
      fun n => ?_
    rw [w933406]
    exact Subalgebra.mul_mem _
      (w933406.mp (w385122 hM c n _ _))
      (w933406.mp (w919970 hM c n))
  · intro τ hτ
    obtain ⟨l, w308160, hl⟩ := w489026 hτ
    have w220495 : ∀ n, w659792 c n p.1.1 * w659792 c n p.1.2 * w135789 c n *
        w075646 (2 * M ^ 2) (w742263 c n) τ =
        w659792 c n p.1.1 * w659792 c n p.1.2 *
          (exp (Real.pi * I * (w659792 c n ⬝ᵥ τ *ᵥ w659792 c n)) * w135789 c n) := by
      intro n
      rw [w985011 hM c n hτ.1]
      ring
    have hs : Summable fun n => ‖w659792 c n p.1.1 * w659792 c n p.1.2 * w135789 c n *
        w075646 (2 * M ^ 2) (w742263 c n) τ‖ := by
      refine (w557379 w308160 c).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun n => ?_
      have hw : ‖w659792 c n p.1.1 * w659792 c n p.1.2‖ =
          |w362851 c n p.1.1 * w362851 c n p.1.2| := by
        rw [w986356]
        simp [abs_mul]
      rw [w220495, norm_mul _ (exp _ * w135789 c n), hw, norm_mul, w271168, mul_one]
      have hB := w798500 (w362851 c n) p.1.1 p.1.2
      have hE := w613178 hl c n
      have hS : 0 ≤ ∑ j, w362851 c n j ^ 2 := by positivity
      have hN := norm_nonneg (exp (Real.pi * I * (w659792 c n ⬝ᵥ τ *ᵥ w659792 c n)))
      calc |w362851 c n p.1.1 * w362851 c n p.1.2| *
            ‖exp (Real.pi * I * (w659792 c n ⬝ᵥ τ *ᵥ w659792 c n))‖
          ≤ (1 + ∑ j, w362851 c n j ^ 2) *
            ‖exp (Real.pi * I * (w659792 c n ⬝ᵥ τ *ᵥ w659792 c n))‖ := by
            exact mul_le_mul_of_nonneg_right (by linarith) hN
        _ ≤ _ := mul_le_mul_of_nonneg_left hE (by linarith)
    refine w495266 (L := 2 * M ^ 2)
      (fun n => w659792 c n p.1.1 * w659792 c n p.1.2 * w135789 c n)
      (w742263 c) τ hs ?_
    show HasSum _ (w424508 M τ c p)
    simp only [w220495]
    exact w275607 c p hτ

end w115111

end w439130.w611278
