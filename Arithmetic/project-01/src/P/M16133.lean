module
public import P.M19553

public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

private lemma w782164 {α : ℝ} (hα : 0 < α) (s : ℝ) :
    Summable fun k : ℤ => Real.exp (-(α * ((k : ℝ) + s) ^ 2)) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound (α * |s| / Real.pi)
    (T := α / Real.pi) (by positivity) 0
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) h
  simp only [pow_zero, one_mul]
  apply Real.exp_le_exp.mpr
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : -Real.pi * (α / Real.pi * (k : ℝ) ^ 2 - 2 * (α * |s| / Real.pi) * |(k : ℝ)|) =
      -(α * (k : ℝ) ^ 2 - 2 * α * |s| * |(k : ℝ)|) := by field_simp
  rw [Int.cast_abs, e]
  have h1 : -(|s| * |(k : ℝ)|) ≤ s * k := by
    rw [← abs_mul]; exact neg_abs_le _ |>.trans (le_of_eq (by ring))
  nlinarith [sq_nonneg s]

private lemma w698256 {α : ℝ} (hα : 0 < α) :
    ∀ (g : ℕ) (s : Fin g → ℝ),
      Summable fun n : Fin g → ℤ => Real.exp (-(α * ∑ i, ((n i : ℝ) + s i) ^ 2))
  | 0, _ => Summable.of_finite
  | g + 1, s => by
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    have h := (w782164 hα (s 0)).mul_of_nonneg
      (w698256 hα g (fun i => s i.succ)) (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)
    refine h.congr fun p => ?_
    simp only [Function.comp_apply, Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, ← Real.exp_add]
    ring_nf

private lemma w613475 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (x : Fin g → ℝ) :
    ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)).im = x ⬝ᵥ τ.map Complex.im *ᵥ x := by
  simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

private lemma w274490 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (x y : Fin g → ℝ) :
    ‖cexp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)) +
      2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)))‖ =
      Real.exp (-(Real.pi * (x ⬝ᵥ τ.map Complex.im *ᵥ x))) := by
  rw [Complex.norm_exp]
  congr 1
  have hy : ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)) = ((x ⬝ᵥ y : ℝ) : ℂ) := by
    simp [dotProduct]
  rw [hy, Complex.add_re, ← w613475]
  simp [Complex.mul_re, Complex.mul_im]


variable {g : ℕ}

private def w677071 (M : ℕ) (a : Fin g → Fin M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((a j : ℕ) : ℝ) / M

private def w013654 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (ch : w935068 g M)
    (n : Fin g → ℤ) : ℂ :=
  cexp (Real.pi * I * ((fun j => (w677071 M ch.1 n j : ℂ)) ⬝ᵥ τ *ᵥ
      fun j => (w677071 M ch.1 n j : ℂ)) +
    2 * Real.pi * I * ((fun j => (w677071 M ch.1 n j : ℂ)) ⬝ᵥ
      fun j => ((((ch.2 j : ℕ) : ℝ) / M : ℝ) : ℂ)))

private lemma w012759 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ch : w935068 g M) : w667951 M τ ch = ∑' n, w013654 M τ ch n := by
  unfold w667951 w304546 w013654 w677071
  congr 1
  funext n
  push_cast
  simp

private lemma w198652 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (ch : w935068 g M)
    (n : Fin g → ℤ) :
    ‖w013654 M τ ch n‖ =
      Real.exp (-(Real.pi * (w677071 M ch.1 n ⬝ᵥ τ.map Complex.im *ᵥ w677071 M ch.1 n))) :=
  w274490 τ _ _

private lemma w455542 {c r : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w700251 c τ) (x : Fin g → ℝ) (hx : ∀ i, r ≤ x i ^ 2) :
    c * r / 2 * ∑ i, (τ i i).im + c ^ 2 / 2 * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x := by
  have h1 := hτ.2.2.1 x
  have h2 : r * ∑ i, (τ i i).im ≤ ∑ i, (τ i i).im * x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := (hc.trans_le (hτ.1 i)).le
    nlinarith [hx i]
  have h3 : c * ∑ i, x i ^ 2 ≤ ∑ i, (τ i i).im * x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hτ.1 i) (sq_nonneg _)
  nlinarith

private lemma w310694 {M : ℕ} {c r : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w700251 c τ) (ch : w935068 g M)
    (hr : ∀ i (k : ℤ), r ≤ ((k : ℝ) + ((ch.1 i : ℕ) : ℝ) / M) ^ 2) :
    ‖w667951 M τ ch‖ ≤ Real.exp (-(Real.pi * (c * r / 2 * ∑ i, (τ i i).im))) *
      ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 2 *
        ∑ i, ((n i : ℝ) + ((ch.1 i : ℕ) : ℝ) / M) ^ 2)) := by
  have hG := w698256 (α := Real.pi * c ^ 2 / 2) (by positivity) g
    (fun i => ((ch.1 i : ℕ) : ℝ) / M)
  set E := Real.exp (-(Real.pi * (c * r / 2 * ∑ i, (τ i i).im)))
  have w167635 : ∀ n, ‖w013654 M τ ch n‖ ≤ E * Real.exp (-(Real.pi * c ^ 2 / 2 *
      ∑ i, ((n i : ℝ) + ((ch.1 i : ℕ) : ℝ) / M) ^ 2)) := by
    intro n
    rw [w198652, ← Real.exp_add, Real.exp_le_exp]
    have := w455542 hc hτ (w677071 M ch.1 n) (fun i => hr i (n i))
    simp only [w677071] at this ⊢
    nlinarith [Real.pi_pos]
  have hs : Summable fun n => ‖w013654 M τ ch n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) w167635 (hG.mul_left E)
  rw [w012759]
  calc ‖∑' n, w013654 M τ ch n‖ ≤ ∑' n, ‖w013654 M τ ch n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ _ := hs.tsum_le_tsum w167635 (hG.mul_left E)
    _ = _ := tsum_mul_left

private lemma w410398 {M : ℕ} (hM : 0 < M) (a : Fin M) (hq : M ∣ 4 * (a : ℕ))
    (hodd : 4 * (a : ℕ) / M % 2 = 1) (k : ℤ) : 1 / 16 ≤ ((k : ℝ) + ((a : ℕ) : ℝ) / M) ^ 2 := by
  obtain ⟨q, hq⟩ := hq
  have w146431 : 4 * (a : ℕ) / M = q := by rw [hq, Nat.mul_div_cancel_left _ hM]
  rw [w146431] at hodd
  have w713276 : 4 * k + (q : ℤ) ≠ 0 := by omega
  have h1 : (1 : ℤ) ≤ (4 * k + q) ^ 2 := by nlinarith [Int.one_le_abs w713276, sq_abs (4 * k + (q : ℤ))]
  have w860464 : (1 : ℝ) ≤ ((4 * k + q : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hqr : (4 * (a : ℕ) : ℝ) = M * q := by exact_mod_cast hq
  have e : (k : ℝ) + ((a : ℕ) : ℝ) / M = ((4 * k + q : ℤ) : ℝ) / 4 := by
    field_simp
    push_cast
    linarith
  rw [e]
  nlinarith

private lemma w597709 {M : ℕ} (k : ℤ) (hk : ¬ (M : ℤ) ∣ k) :
    ∑ t : Fin M, cexp (2 * Real.pi * I * k * ((t : ℕ) : ℂ) / M) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | w646646
  · simp
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast w646646.ne'
  set ζ := cexp (2 * Real.pi * I * k / M)
  have w220495 : ∀ t : ℕ, cexp (2 * Real.pi * I * k * (t : ℂ) / M) = ζ ^ t := by
    intro t
    rw [← Complex.exp_nat_mul]
    ring_nf
  simp_rw [w220495]
  rw [Fin.sum_univ_eq_sum_range (fun i => ζ ^ i)]
  have hζ : ζ ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    apply hk
    refine ⟨m, ?_⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (k : ℂ) = M * m := by
      field_simp at hm
      linear_combination hm
    exact_mod_cast this
  rw [geom_sum_eq hζ]
  have w875972 : ζ ^ M = 1 := by
    rw [← Complex.exp_nat_mul]
    have : (M : ℂ) * (2 * Real.pi * I * k / M) = k * (2 * Real.pi * I) := by
      field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  simp [w875972]

private lemma w626997 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → ℤ) (j : Fin g) (hj : ¬ (M : ℤ) ∣ n j) :
    ∑ b : Fin g → Fin M, w013654 M τ ((fun _ => ⟨0, hM⟩), b) n = 0 := by
  have hx : w677071 M (fun _ => (⟨0, hM⟩ : Fin M)) n = fun j => (n j : ℝ) := by
    funext j; simp [w677071]
  have key : ∀ b : Fin g → Fin M, w013654 M τ ((fun _ => ⟨0, hM⟩), b) n =
      cexp (Real.pi * I * ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((n j : ℝ) : ℂ))) *
        ∏ i, cexp (2 * Real.pi * I * (n i : ℤ) * ((b i : ℕ) : ℂ) / M) := by
    intro b
    unfold w013654
    rw [hx, Complex.exp_add, ← Complex.exp_sum]
    congr 2
    simp only [dotProduct, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [key, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun i (t : Fin M) => cexp (2 * Real.pi * I * (n i : ℤ) *
    ((t : ℕ) : ℂ) / M))]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (w597709 _ hj))

private lemma w518869 {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M)
    (w247499 : Real.exp (-(Real.pi * c ^ 2 / 4 * M ^ 2)) *
      ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2)) ≤ 1 / 2)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w700251 c τ) :
    ∃ ch : w935068 g M, 1 / 2 ≤ ‖w667951 M τ ch‖ := by
  set a0 : Fin g → Fin M := fun _ => ⟨0, hM⟩
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hx : ∀ n : Fin g → ℤ, w677071 M a0 n = fun j => (n j : ℝ) := by
    intro n; funext j; simp [w677071, a0]
  set h : (Fin g → ℤ) → ℝ := fun n => Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2))
  have hh : Summable h := by
    simpa using w698256 (α := Real.pi * c ^ 2 / 4) (by positivity) g 0
  have w391614 : Summable fun n : Fin g → ℤ =>
      Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (n i : ℝ) ^ 2)) := by
    simpa using w698256 (α := Real.pi * c ^ 2 / 2) (by positivity) g 0
  set ε := Real.exp (-(Real.pi * c ^ 2 / 4 * M ^ 2))
  have w220495 : ∀ b n, ‖w013654 M τ (a0, b) n‖ ≤
      Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (n i : ℝ) ^ 2)) := by
    intro b n
    rw [w198652, Real.exp_le_exp]
    have := w455542 (r := 0) hc hτ (w677071 M a0 n) (fun i => sq_nonneg _)
    simp only [hx] at this ⊢
    nlinarith [Real.pi_pos]
  have w718680 : ∀ b, Summable (w013654 M τ (a0, b)) := fun b =>
    Summable.of_norm_bounded w391614 (w220495 b)
  set A : (Fin g → ℤ) → ℂ := fun n => ∑ b, w013654 M τ (a0, b) n
  have hA : Summable A := summable_sum fun b _ => w718680 b
  have w130404 : ∑ b, w667951 M τ (a0, b) = ∑' n, A n := by
    simp only [w012759]
    exact (Summable.tsum_finsetSum fun b _ => w718680 b).symm
  have w671926 : A 0 = (M : ℂ) ^ g := by
    simp [A, w013654, w677071, a0, dotProduct]
  have htail : ∀ n, ‖if n = 0 then 0 else A n‖ ≤ (M : ℝ) ^ g * (ε * h n) := by
    intro n
    split_ifs with w143865
    · simp only [norm_zero]; positivity
    by_cases hd : ∀ j, (M : ℤ) ∣ n j
    · obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
        by_contra hcon; push Not at hcon; exact w143865 (funext hcon)
      have w691808 : (M : ℝ) ^ 2 ≤ ∑ i, (n i : ℝ) ^ 2 := by
        have h1 : (M : ℤ) ≤ |n j| := Int.le_of_dvd (abs_pos.mpr hj) ((dvd_abs _ _).mpr (hd j))
        have h2 : (M : ℝ) ≤ |(n j : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
        have h3 : (M : ℝ) ^ 2 ≤ (n j : ℝ) ^ 2 := by
          nlinarith [sq_abs (n j : ℝ), (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
        exact h3.trans (Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ j))
      have hpc : 0 ≤ Real.pi * c ^ 2 := by positivity
      calc ‖A n‖ ≤ ∑ b, ‖w013654 M τ (a0, b) n‖ := norm_sum_le _ _
        _ ≤ ∑ b : Fin g → Fin M, Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (n i : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun b _ => w220495 b n
        _ = (M : ℝ) ^ g * Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (n i : ℝ) ^ 2)) := by simp
        _ ≤ (M : ℝ) ^ g * (ε * h n) := by
          gcongr
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_left w691808 hpc]
    · push Not at hd
      obtain ⟨j, hj⟩ := hd
      rw [show A n = 0 from w626997 hM τ n j hj, norm_zero]
      positivity
  have hbound : Summable fun n => (M : ℝ) ^ g * (ε * h n) := (hh.mul_left ε).mul_left _
  have w082701 : Summable fun n => ‖if n = 0 then 0 else A n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail hbound
  have w619423 : (M : ℝ) ^ g / 2 ≤ ‖∑ b, w667951 M τ (a0, b)‖ := by
    rw [w130404, hA.tsum_eq_add_tsum_ite 0, w671926]
    set X := ∑' n, if n = 0 then 0 else A n
    have h1 : ‖X‖ ≤ (M : ℝ) ^ g * (ε * ∑' n, h n) := by
      calc ‖X‖ ≤ ∑' n, ‖if n = 0 then 0 else A n‖ := norm_tsum_le_tsum_norm w082701
        _ ≤ ∑' n, (M : ℝ) ^ g * (ε * h n) := w082701.tsum_le_tsum htail hbound
        _ = _ := by rw [tsum_mul_left, tsum_mul_left]
    have h3 : ‖(M : ℂ) ^ g‖ - ‖X‖ ≤ ‖(M : ℂ) ^ g + X‖ := by
      simpa using norm_sub_norm_le ((M : ℂ) ^ g) (-X)
    have h4 : ‖(M : ℂ) ^ g‖ = (M : ℝ) ^ g := by simp
    have hMg : 0 < (M : ℝ) ^ g := by positivity
    nlinarith
  by_contra hcon
  push Not at hcon
  have : ‖∑ b, w667951 M τ (a0, b)‖ < (M : ℝ) ^ g / 2 := by
    calc _ ≤ ∑ b, ‖w667951 M τ (a0, b)‖ := norm_sum_le _ _
      _ < ∑ b : Fin g → Fin M, (1 / 2 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => hcon (a0, b)
      _ = (M : ℝ) ^ g / 2 := by simp; ring
  linarith

theorem w976390 : w960567.w150324 := by
  intro g c hc M hM
  set S := ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2))
  have hS : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hpc : 0 < Real.pi * c ^ 2 / 4 := by positivity
  set M₁ := ⌊2 * S / (Real.pi * c ^ 2 / 4)⌋₊ + 1 with w550873
  have hM₁ : 2 * S / (Real.pi * c ^ 2 / 4) < M₁ := by
    rw [w550873]; push_cast; exact Nat.lt_floor_add_one _
  have w523915 : w960567.w119285 g c = M₁ + 1 := rfl
  rw [w523915] at hM
  have w646646 : 0 < M := by omega
  have w247499 : Real.exp (-(Real.pi * c ^ 2 / 4 * M ^ 2)) * S ≤ 1 / 2 := by
    set y := Real.pi * c ^ 2 / 4 * M ^ 2
    have hy : 2 * S ≤ y := by
      have h1 : 2 * S ≤ Real.pi * c ^ 2 / 4 * M₁ := by
        rw [div_lt_iff₀ hpc] at hM₁; linarith
      have h2 : (M₁ : ℝ) ≤ (M : ℝ) ^ 2 := by
        have : (M₁ : ℝ) + 1 ≤ M := by exact_mod_cast hM
        nlinarith
      have w590547 : y = Real.pi * c ^ 2 / 4 * M ^ 2 := rfl
      nlinarith [mul_le_mul_of_nonneg_left h2 hpc.le]
    have hy0 : 0 < y := by positivity
    have he : Real.exp (-y) * (y + 1) ≤ 1 := by
      calc Real.exp (-y) * (y + 1) ≤ Real.exp (-y) * Real.exp y :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp y]) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-y)]
  set G : w935068 g M → ℝ := fun ch => ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 2 *
    ∑ i, ((n i : ℝ) + ((ch.1 i : ℕ) : ℝ) / M) ^ 2))
  have w736210 : ∀ ch, 0 ≤ G ch := fun ch => tsum_nonneg fun _ => (Real.exp_pos _).le
  set C0 := max 1 (∑ ch, G ch)
  have w819175 : 1 ≤ C0 := le_max_left _ _
  have w094850 : ∀ ch, G ch ≤ C0 := fun ch =>
    (Finset.single_le_sum (fun ch _ => w736210 ch) (Finset.mem_univ ch)).trans (le_max_right _ _)
  set N := Fintype.card (w935068 g M)
  have : Nonempty (Fin M) := ⟨⟨0, w646646⟩⟩
  have hN : N ≠ 0 := Fintype.card_ne_zero
  refine ⟨C0 ^ N, min (1 / 2) (Real.pi * c / 32), by positivity, fun τ _ hτ => ?_⟩
  have w700477 : ∀ ch, ‖w667951 M τ ch‖ ≤ C0 := by
    intro ch
    have := w310694 (r := 0) hc hτ ch (fun _ _ => sq_nonneg _)
    simp only [mul_zero, zero_div, zero_mul, neg_zero, Real.exp_zero, one_mul] at this
    exact this.trans (w094850 ch)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ch, h⟩ := w518869 hc w646646 w247499 hτ
    exact ⟨ch, (min_le_left _ _).trans h⟩
  · exact fun ch => (w700477 ch).trans (le_self_pow₀ w819175 hN)
  · intro T hT
    have w592256 : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => hc.le.trans (hτ.1 i)
    obtain ⟨cs, w909434, w394419⟩ := hT.2.surjOn
      (show ((fun _ => 1, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
        {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} by simp)
    have hq := hT.1 cs w909434
    have hr : ∀ i (k : ℤ), 1 / 16 ≤ ((k : ℝ) + ((cs.1 i : ℕ) : ℝ) / M) ^ 2 := by
      intro i k
      have hodd : 4 * (cs.1 i : ℕ) / M % 2 = 1 := congrFun (congrArg Prod.fst w394419) i
      exact w410398 w646646 (cs.1 i) (hq i).1 hodd k
    have w254445 := w310694 hc hτ cs hr
    set E := Real.exp (-(Real.pi * (c * (1 / 16) / 2 * ∑ i, (τ i i).im)))
    have hE : E ≤ Real.exp (-(min (1 / 2) (Real.pi * c / 32) * ∑ i, (τ i i).im)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (Real.pi * c / 32)) w592256
      linarith
    have w728137 : eval (w453003 M τ) (w787330 T) = ∏ ch ∈ T, w667951 M τ ch := by
      simp [w787330, w453003]
    rw [w728137, norm_prod, ← Finset.mul_prod_erase T _ w909434]
    have w220781 : ∏ ch ∈ T.erase cs, ‖w667951 M τ ch‖ ≤ C0 ^ (T.erase cs).card := by
      rw [← Finset.prod_const]
      gcongr with ch
      exact w700477 ch
    have hcard : (T.erase cs).card + 1 ≤ N := by
      rw [Finset.card_erase_add_one w909434]; exact Finset.card_le_univ T
    calc ‖w667951 M τ cs‖ * ∏ ch ∈ T.erase cs, ‖w667951 M τ ch‖
        ≤ (E * C0) * C0 ^ (T.erase cs).card := by
          gcongr
          exact w254445.trans (mul_le_mul_of_nonneg_left (w094850 cs) (Real.exp_pos _).le)
      _ = E * C0 ^ ((T.erase cs).card + 1) := by ring
      _ ≤ E * C0 ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w819175 hcard) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hE (by positivity)

end w439130.w611278
