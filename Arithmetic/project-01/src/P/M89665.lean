module
public import P.M49949

@[expose] public section

noncomputable section

namespace w439130.w611278.w298518

open Matrix Complex

def w226308 {g : ℕ} (n : Fin g → ℤ) : ℝ := ∑ i, ((n i : ℝ)) ^ 2

theorem w598571 {g : ℕ} (n : Fin g → ℤ) : 0 ≤ w226308 n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem w113940 {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-(a * (n : ℝ) ^ 2)) := by
  have hg : Summable fun n : ℕ => Real.exp (-(a * (n : ℝ))) := by
    have := Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos ha)
    simpa [mul_comm, neg_mul, mul_neg] using this
  have hb : ∀ n : ℕ, Real.exp (-(a * ((n : ℤ) : ℝ) ^ 2)) ≤ Real.exp (-(a * (n : ℝ))) := by
    intro n
    apply Real.exp_le_exp.2
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    push_cast
    nlinarith
  apply Summable.of_nat_of_neg
  · exact hg.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hb
  · refine hg.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
    simpa using hb n

theorem w289539 (φ : ℤ → ℝ) (h0 : ∀ n, 0 ≤ φ n) (hφ : Summable φ) :
    ∀ g : ℕ, Summable fun n : Fin g → ℤ => ∏ i, φ (n i)
  | 0 => Summable.of_finite
  | g + 1 => by
    have ih := w289539 φ h0 hφ g
    rw [← (Fin.consEquiv (fun _ : Fin (g + 1) => ℤ)).summable_iff]
    have := hφ.mul_of_nonneg ih h0 (fun n => Finset.prod_nonneg fun i _ => h0 _)
    refine this.congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem w838142 {g : ℕ} (p : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable fun n : Fin g → ℤ => w226308 n ^ p * Real.exp (-(a * w226308 n)) := by
  have hs := (w289539 _ (fun _ => (Real.exp_pos _).le)
    (w113940 (half_pos ha)) g).mul_left ((p.factorial : ℝ) / (a / 2) ^ p)
  refine hs.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg (w598571 n) _)
    (Real.exp_pos _).le) fun n => ?_
  have hS := w598571 n
  have w728137 : ∏ i, Real.exp (-(a / 2 * ((n i : ℤ) : ℝ) ^ 2)) = Real.exp (-(a / 2 * w226308 n)) := by
    rw [← Real.exp_sum, w226308, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [w728137]
  have hf := Real.pow_div_factorial_le_exp (a / 2 * w226308 n) (by positivity) p
  have hfp : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  rw [div_le_iff₀ hfp, mul_pow] at hf
  have w158765 : 0 < (a / 2) ^ p := by positivity
  have e1 : Real.exp (-(a * w226308 n)) * Real.exp (a / 2 * w226308 n) =
      Real.exp (-(a / 2 * w226308 n)) := by rw [← Real.exp_add]; ring_nf
  rw [div_mul_eq_mul_div, le_div_iff₀ w158765]
  calc w226308 n ^ p * Real.exp (-(a * w226308 n)) * (a / 2) ^ p
      = ((a / 2) ^ p * w226308 n ^ p) * Real.exp (-(a * w226308 n)) := by ring
    _ ≤ (Real.exp (a / 2 * w226308 n) * p.factorial) * Real.exp (-(a * w226308 n)) :=
        mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    _ = p.factorial * Real.exp (-(a / 2 * w226308 n)) := by rw [← e1]; ring

variable {g : ℕ}

def w602630 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

def w117318 (n : Fin g → ℤ) : Fin g → ℝ := fun j => (n j : ℝ)

def w033067 (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) : ℂ :=
  cexp (Real.pi * I * (w602630 n ⬝ᵥ τ *ᵥ w602630 n))

def w760836 (M : ℕ) (b : Fin g → Fin M) (n : Fin g → ℤ) : ℂ :=
  cexp (2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M))

def w734760 {M : ℕ} (hM : 0 < M) : Fin g → Fin M := fun _ => ⟨0, hM⟩

theorem w687830 (n : Fin g → ℤ) (i : Fin g) : ((n i : ℝ)) ^ 2 ≤ w226308 n :=
  Finset.single_le_sum (f := fun i => ((n i : ℝ)) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem w241000 (n : Fin g → ℤ) (i j : Fin g) :
    |(n i : ℝ) * n j| ≤ w226308 n := by
  have h1 := w687830 n i
  have h2 := w687830 n j
  rw [abs_mul]
  nlinarith [sq_nonneg (|(n i : ℝ)| - |(n j : ℝ)|), sq_abs (n i : ℝ), sq_abs (n j : ℝ)]

theorem w390324 (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    (w602630 n ⬝ᵥ τ *ᵥ w602630 n).im = w117318 n ⬝ᵥ τ.map Complex.im *ᵥ w117318 n := by
  simp [w602630, w117318, dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

theorem w064345 (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    ‖w033067 τ n‖ = Real.exp (-(Real.pi * (w117318 n ⬝ᵥ τ.map Complex.im *ᵥ w117318 n))) := by
  rw [w033067, Complex.norm_exp, ← w390324]
  congr 1
  simp [Complex.mul_re]

theorem w055676 (M : ℕ) (b : Fin g → Fin M) (n : Fin g → ℤ) :
    ‖w760836 M b n‖ = 1 := by
  have : 2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M) =
      ((2 * Real.pi * ∑ j, (n j : ℝ) * ((b j : ℕ) / M) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [w760836, this, Complex.norm_exp_ofReal_mul_I]

theorem w133889 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : w700251 c τ) (n : Fin g → ℤ) :
    c ^ 2 * w226308 n ≤ w117318 n ⬝ᵥ τ.map Complex.im *ᵥ w117318 n := by
  have h3 := h.2.2.1 (w117318 n)
  refine le_trans ?_ h3
  rw [w226308, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := h.1 i
  simp only [w117318]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (sq_nonneg (n i : ℝ))) hc.le
  linarith [show c ^ 2 * (n i : ℝ) ^ 2 = c * (c * (n i : ℝ) ^ 2) by ring]

theorem w993010 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → Fin M) :
    w667951 M τ (w734760 hM, b) = ∑' n, w033067 τ n * w760836 M b n := by
  unfold w667951 w304546
  congr 1
  funext n
  rw [w033067, w760836, ← Complex.exp_add]
  simp [w734760, w602630, dotProduct]
  rfl

theorem w535244 (v w : Fin g → ℂ) (i j : Fin g) :
    v ⬝ᵥ Matrix.single i j 1 *ᵥ w = v i * w j := by
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and]

theorem w667100 (τ : Matrix (Fin g) (Fin g) ℂ) (p : w574215 g) (t : ℂ)
    (n : Fin g → ℤ) :
    w602630 n ⬝ᵥ (τ + t • w629181 p) *ᵥ w602630 n =
      w602630 n ⬝ᵥ τ *ᵥ w602630 n + t * (2 * (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ)) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    w629181, Matrix.add_mulVec, dotProduct_add, w535244, w535244]
  simp only [w602630]
  push_cast
  ring

theorem v015867 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : w700251 c τ) {M : ℕ} (b : Fin g → Fin M) (n : Fin g → ℤ) :
    ‖w033067 τ n * w760836 M b n‖ ≤ Real.exp (-(Real.pi * c ^ 2 * w226308 n)) := by
  rw [norm_mul, w055676, mul_one, w064345, Real.exp_le_exp]
  have := w133889 hc h n
  nlinarith [Real.pi_pos]

theorem w920077 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : w700251 c τ) {M : ℕ} (hM : 0 < M) (b : Fin g → Fin M) (p : w574215 g) :
    w424508 M τ (w734760 hM, b) p =
      ∑' n, (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ) * (w033067 τ n * w760836 M b n) := by
  set N : (Fin g → ℤ) → ℝ := fun n => (n p.1.1 : ℝ) * n p.1.2 with hN
  set A : (Fin g → ℤ) → ℂ := fun n => Real.pi * I * (w602630 n ⬝ᵥ τ *ᵥ w602630 n) with hA
  set B : (Fin g → ℤ) → ℂ := fun n => Real.pi * I * (2 * (N n : ℂ)) with hB
  set F : (Fin g → ℤ) → ℂ → ℂ := fun n t => cexp (A n + B n * t) * w760836 M b n with hF
  set F' : (Fin g → ℤ) → ℂ → ℂ := fun n t => cexp (A n + B n * t) * B n * w760836 M b n
    with hF'
  have w990265 : (fun t : ℂ => w667951 M (τ + t • w629181 p) (w734760 hM, b)) =
      fun t => ∑' n, F n t := by
    funext t
    rw [w993010]
    congr 1
    funext n
    simp only [hF, hA, hB, hN, w033067, w667100]
    congr 2
    ring
  set r : ℝ := c ^ 2 / 4 with hr
  have hr0 : 0 < r := by positivity
  have hderiv : ∀ n, ∀ y ∈ Metric.ball (0 : ℂ) r, HasDerivAt (F n) (F' n y) y := by
    intro n y _
    have := (((hasDerivAt_id y).const_mul (B n)).const_add (A n)).cexp.mul_const (w760836 M b n)
    simpa [hF, hF'] using this
  have hbound : ∀ n, ∀ y ∈ Metric.ball (0 : ℂ) r, ‖F' n y‖ ≤
      2 * Real.pi * (w226308 n ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * w226308 n))) := by
    intro n y hy
    rw [mem_ball_zero_iff] at hy
    have w729679 : |N n| ≤ w226308 n := w241000 n _ _
    have w800715 := w133889 hc h n
    have w593488 : |y.im| ≤ r := (Complex.abs_im_le_norm y).trans hy.le
    have hnB : ‖B n‖ = 2 * Real.pi * |N n| := by
      simp [hB, Complex.norm_real, abs_of_pos Real.pi_pos]
      ring
    have w795422 : (A n + B n * y).re = -(Real.pi * (w117318 n ⬝ᵥ τ.map Complex.im *ᵥ w117318 n)) -
        2 * Real.pi * N n * y.im := by
      rw [← w390324]
      simp [hA, hB, Complex.mul_re, Complex.mul_im]
      ring
    rw [hF', norm_mul, norm_mul, w055676, mul_one, Complex.norm_exp, w795422, hnB]
    have w354342 : Real.exp (-(Real.pi * (w117318 n ⬝ᵥ τ.map Complex.im *ᵥ w117318 n)) -
        2 * Real.pi * N n * y.im) ≤ Real.exp (-(Real.pi * c ^ 2 / 2 * w226308 n)) := by
      rw [Real.exp_le_exp]
      have h1 : -(N n * y.im) ≤ |N n| * r := by
        have := abs_mul (N n) y.im
        have := neg_abs_le (N n * y.im)
        nlinarith [abs_nonneg (N n), abs_nonneg y.im]
      have h2 : |N n| * r ≤ w226308 n * r := mul_le_mul_of_nonneg_right w729679 hr0.le
      rw [hr] at h2
      have h3 := mul_le_mul_of_nonneg_left w800715 Real.pi_pos.le
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) Real.pi_pos.le
      nlinarith [Real.pi_pos]
    rw [pow_one]
    calc Real.exp (-(Real.pi * (w117318 n ⬝ᵥ τ.map Complex.im *ᵥ w117318 n)) - 2 * Real.pi * N n * y.im)
          * (2 * Real.pi * |N n|)
        ≤ Real.exp (-(Real.pi * c ^ 2 / 2 * w226308 n)) * (2 * Real.pi * w226308 n) :=
          mul_le_mul w354342 (by nlinarith [Real.pi_pos]) (by positivity) (Real.exp_pos _).le
      _ = _ := by ring
  have hsum : Summable fun n : Fin g → ℤ => 2 * Real.pi *
      (w226308 n ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * w226308 n))) :=
    (w838142 1 (by positivity)).mul_left _
  have w579418 : ∀ n, F n 0 = w033067 τ n * w760836 M b n := by
    intro n; simp [hF, hA, w033067]
  have hs0 : Summable fun n => F n 0 := by
    refine Summable.of_norm_bounded (w838142 0 (a := Real.pi * c ^ 2) (by positivity))
      fun n => ?_
    rw [w579418, pow_zero, one_mul]
    exact v015867 hc h b n
  have hd := hasDerivAt_tsum_of_isPreconnected hsum Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hderiv hbound (Metric.mem_ball_self hr0) hs0
    (Metric.mem_ball_self hr0)
  rw [w424508, w990265, hd.deriv, ← tsum_div_const]
  congr 1
  funext n
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  rw [div_eq_iff hpi]
  simp only [hF', hB, hA, w033067, mul_zero, add_zero]
  ring

theorem w886121 {M : ℕ} (hM : 0 < M) (d : ℤ) :
    ∑ β : Fin M, cexp (2 * Real.pi * I * (d * ((β : ℕ) : ℂ) / M)) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set ζ : ℂ := cexp (2 * Real.pi * I * (d / M)) with hζ
  have w462571 : ∀ β : ℕ, cexp (2 * Real.pi * I * (d * (β : ℂ) / M)) = ζ ^ β := by
    intro β
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [w462571]
  rw [Fin.sum_univ_eq_sum_range (fun β => ζ ^ β)]
  split_ifs with hd
  · obtain ⟨e, he⟩ := hd
    have : ζ = 1 := by
      rw [hζ, he]
      push_cast
      rw [show 2 * (Real.pi : ℂ) * I * (M * e / M) = e * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I e
    simp [this]
  · have h1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨e, he⟩ := h1
      apply hd
      refine ⟨e, ?_⟩
      have h2 : (d : ℂ) = M * e := by
        have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
          exact_mod_cast Real.pi_ne_zero
        field_simp at he
        linear_combination he
      exact_mod_cast h2
    have h3 : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_nat_mul,
        show (M : ℂ) * (2 * Real.pi * I * (d / M)) = d * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [geom_sum_eq h1, h3, sub_self, zero_div]

theorem w545822 {M : ℕ} (hM : 0 < M) (k n : Fin g → ℤ) :
    ∑ b : Fin g → Fin M, cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) *
        w760836 M b n = if ∀ j, (M : ℤ) ∣ n j - k j then (M : ℂ) ^ g else 0 := by
  have h1 : ∀ b : Fin g → Fin M,
      cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) * w760836 M b n =
        ∏ j, cexp (2 * Real.pi * I * (((n j - k j : ℤ) : ℂ) * ((b j : ℕ) : ℂ) / M)) := by
    intro b
    rw [w760836, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [h1]
  rw [← Fintype.prod_sum (fun j (β : Fin M) =>
    cexp (2 * Real.pi * I * (((n j - k j : ℤ) : ℂ) * ((β : ℕ) : ℂ) / M)))]
  simp only [w886121 hM]
  rw [Finset.prod_ite_zero]
  simp

def w821599 (t : Option (w574215 g)) (n : Fin g → ℤ) : ℂ :=
  t.elim 1 fun p => (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ)

def w017105 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → Fin M)
    (t : Option (w574215 g)) : ℂ :=
  t.elim (w667951 M τ (w734760 hM, b)) fun p => w424508 M τ (w734760 hM, b) p

def w395127 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ℤ)
    (b : Fin g → Fin M) : ℂ :=
  cexp (-(Real.pi * I * (w602630 k ⬝ᵥ τ *ᵥ w602630 k))) / (M : ℂ) ^ g *
    cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M)))

def w679430 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ℤ)
    (t : Option (w574215 g)) : ℂ :=
  ∑' m : Fin g → ℤ, w821599 t (k + (M : ℤ) • m) *
    (w033067 τ (k + (M : ℤ) • m) * cexp (-(Real.pi * I * (w602630 k ⬝ᵥ τ *ᵥ w602630 k))))

theorem w562271 (t : Option (w574215 g)) (n : Fin g → ℤ) :
    ‖w821599 t n‖ ≤ 1 + w226308 n := by
  cases t with
  | none => simp [w821599, w598571]
  | some p =>
    simp only [w821599, Option.elim, Complex.norm_real, Real.norm_eq_abs]
    linarith [w241000 n p.1.1 p.1.2]

theorem w586023 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : w700251 c τ) {M : ℕ} (b : Fin g → Fin M) (t : Option (w574215 g)) :
    Summable fun n => w821599 t n * (w033067 τ n * w760836 M b n) := by
  have ha : 0 < Real.pi * c ^ 2 := by positivity
  refine Summable.of_norm_bounded ((w838142 0 ha).add (w838142 1 ha))
    fun n => ?_
  rw [norm_mul]
  calc ‖w821599 t n‖ * ‖w033067 τ n * w760836 M b n‖
      ≤ (1 + w226308 n) * Real.exp (-(Real.pi * c ^ 2 * w226308 n)) :=
        mul_le_mul (w562271 t n) (v015867 hc h b n) (norm_nonneg _)
          (by linarith [w598571 n])
    _ = _ := by ring

theorem w695028 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : w700251 c τ) {M : ℕ} (hM : 0 < M) (b : Fin g → Fin M)
    (t : Option (w574215 g)) :
    w017105 hM τ b t = ∑' n, w821599 t n * (w033067 τ n * w760836 M b n) := by
  cases t with
  | none => simp [w017105, w821599, w993010]
  | some p => exact w920077 hc h hM b p

theorem w659651 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : w700251 c τ) {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) (t : Option (w574215 g)) :
    ∑ b, w395127 M τ k b * w017105 hM τ b t = w679430 M τ k t := by
  have hM' : (M : ℂ) ^ g ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
  set C : ℂ := cexp (-(Real.pi * I * (w602630 k ⬝ᵥ τ *ᵥ w602630 k))) with hC
  simp only [w695028 hc h hM]
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun b _ => (w586023 hc h b t).mul_left _]
  have h1 : ∀ n, ∑ b, w395127 M τ k b * (w821599 t n * (w033067 τ n * w760836 M b n))
      = if ∀ j, (M : ℤ) ∣ n j - k j then w821599 t n * (w033067 τ n * C) else 0 := by
    intro n
    have h2 : ∑ b, w395127 M τ k b * (w821599 t n * (w033067 τ n * w760836 M b n)) =
        w821599 t n * w033067 τ n * (C / (M : ℂ) ^ g) *
          ∑ b : Fin g → Fin M, cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) *
            w760836 M b n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [w395127, hC]
      ring
    rw [h2, w545822 hM]
    split_ifs
    · field_simp
    · simp
  simp only [h1]
  have hinj : Function.Injective fun m : Fin g → ℤ => k + (M : ℤ) • m := by
    intro m m' hm
    funext j
    have := congrFun hm j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at this
    exact mul_left_cancel₀ (by exact_mod_cast hM.ne') this
  rw [w679430, ← hinj.tsum_eq]
  · refine tsum_congr fun m => ?_
    have hd : ∀ j, (M : ℤ) ∣ (k + (M : ℤ) • m) j - k j := fun j => ⟨m j, by simp⟩
    simp only [hd, implies_true, ite_true, hC]
  · intro n hn
    rw [Function.mem_support] at hn
    by_cases hd : ∀ j, (M : ℤ) ∣ n j - k j
    · refine ⟨fun j => (n j - k j) / M, ?_⟩
      funext j
      simp [Int.mul_ediv_cancel' (hd j)]
    · simp only [hd, ite_false, ne_eq, not_true_eq_false] at hn

end w439130.w611278.w298518
