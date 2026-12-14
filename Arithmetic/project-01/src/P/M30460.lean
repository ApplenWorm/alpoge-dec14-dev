module
public import P.M89264
public import P.M50379

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private def w303185 (c : w935068 g M) (n : Fin g → ℤ) : Fin g → ℚ :=
  fun j => (n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M

private def w760836 (c : w935068 g M) (n : Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ j, w303185 c n j * ((c.2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

private def w056823 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (x : w043739 g M)
    (n : Fin g → ℤ) : ℂ :=
  ((Sum.elim (fun _ => (1 : ℚ))
      (fun p : w935068 g M × Fin g => w303185 (w646209 x) n p.2) x : ℚ) :
      ℂ) *
    w760836 (w646209 x) n *
    w329949 (Matrix.of fun j k =>
        w303185 (w646209 x) n j * w303185 (w646209 x) n k)
      (if w986586 x then w303185 (w646209 x) n else 0) τ z

private theorem w747396 {ι : Type} (t : Finset ι)
    (A : ι → Matrix (Fin g) (Fin g) ℚ) (v : ι → Fin g → ℚ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    ∏ s ∈ t, w329949 (A s) (v s) τ z =
      w329949 (∑ s ∈ t, A s) (∑ s ∈ t, v s) τ z := by
  simp only [w329949, ← Complex.exp_sum]
  congr 1
  simp only [Matrix.sum_apply, Finset.sum_apply, Rat.cast_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

private theorem w032611 (m : w043739 g M →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (n : w054800 m → Fin g → ℤ) :
    ∏ s, w056823 τ z s.1 (n s) =
      (w989072 n : ℂ) * w905437 n *
        w329949 (w694571 n) (w500513 n) τ z := by
  simp only [w056823, Finset.prod_mul_distrib]
  rw [w747396]
  congr 2
  · rw [w989072, Rat.cast_prod]
    rfl
  · simp only [w905437, w760836, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    push_cast
    rfl

private theorem w933158 (x : w043739 g M → ℂ) (m : w043739 g M →₀ ℕ) :
    eval x (monomial m 1) = ∏ s : w054800 m, x s.1 := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma]
  simp [Finset.prod_const]

private theorem w152715 {X : Type} (k : ℕ) :
    ∀ (f : Fin k → X → ℂ) (a : Fin k → ℂ), (∀ i, Summable fun x => ‖f i x‖) →
      (∀ i, HasSum (f i) (a i)) →
      Summable (fun n : Fin k → X => ‖∏ i, f i (n i)‖) ∧
        HasSum (fun n : Fin k → X => ∏ i, f i (n i)) (∏ i, a i) := by
  induction k with
  | zero =>
    intro f a _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, norm_one]
    exact ⟨Summable.of_finite, by simp⟩
  | succ k ih =>
    intro f a hs ha
    obtain ⟨hs', ha'⟩ := ih (fun i => f i.succ) (fun i => a i.succ)
      (fun i => hs i.succ) (fun i => ha i.succ)
    set G : (Fin k → X) → ℂ := fun n => ∏ i, f i.succ (n i) with hG
    have he : ∀ p : X × (Fin k → X),
        ∏ i, f i (Fin.consEquiv (fun _ => X) p i) = f 0 p.1 * G p.2 := by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    have hsn : Summable fun p : X × (Fin k → X) => ‖f 0 p.1 * G p.2‖ := (hs 0).mul_norm hs'
    have hm : HasSum (fun p : X × (Fin k → X) => f 0 p.1 * G p.2)
        (a 0 * ∏ i : Fin k, a i.succ) := by
      rw [← (ha 0).tsum_eq, ← ha'.tsum_eq, tsum_mul_tsum_of_summable_norm (hs 0) hs']
      exact hsn.of_norm.hasSum
    refine ⟨?_, ?_⟩
    · rw [← (Fin.consEquiv fun _ => X).summable_iff]
      exact hsn.congr fun p => by simp only [Function.comp_apply, he]
    · rw [← (Fin.consEquiv fun _ => X).hasSum_iff, Fin.prod_univ_succ]
      exact hm.congr_fun fun p => by simp only [Function.comp_apply, he]

private theorem w454821 {ι X : Type} [Fintype ι] (f : ι → X → ℂ) (a : ι → ℂ)
    (hs : ∀ i, Summable fun x => ‖f i x‖) (ha : ∀ i, HasSum (f i) (a i)) :
    Summable (fun n : ι → X => ‖∏ i, f i (n i)‖) ∧
      HasSum (fun n : ι → X => ∏ i, f i (n i)) (∏ i, a i) := by
  let e := Fintype.equivFin ι
  obtain ⟨hs', ha'⟩ := w152715 (Fintype.card ι) (fun j => f (e.symm j))
    (fun j => a (e.symm j)) (fun j => hs _) (fun j => ha _)
  let φ : (Fin (Fintype.card ι) → X) ≃ (ι → X) := (e.arrowCongr (Equiv.refl X)).symm
  have hφ : ∀ p, ∏ i, f i (φ p i) = ∏ j, f (e.symm j) (p j) := by
    intro p
    exact Fintype.prod_equiv e _ _ fun i => by simp [φ, Equiv.arrowCongr]
  refine ⟨?_, ?_⟩
  · rw [← φ.summable_iff]
    exact hs'.congr fun p => by simp only [Function.comp_apply, hφ]
  · rw [← φ.hasSum_iff, ← Fintype.prod_equiv e.symm (fun j => a (e.symm j)) a fun _ => rfl]
    exact ha'.congr_fun fun p => by simp only [Function.comp_apply, hφ]

private theorem w366968 {X Y : Type} (F c : X → ℂ) (E : Y → ℂ) (fr : X → Y)
    (hF : ∀ x, F x = c x * E (fr x)) (hs : Summable fun x => ‖F x‖) {a : ℂ} (ha : HasSum F a) :
    Summable (fun y => ‖(∑' x : {x // fr x = y}, c x) * E y‖) ∧
      HasSum (fun y => (∑' x : {x // fr x = y}, c x) * E y) a := by
  let e := Equiv.sigmaFiberEquiv fr
  have w423081 : ∀ y, (∑' x : {x // fr x = y}, c x) * E y = ∑' x : {x // fr x = y}, F x := by
    intro y
    rw [← tsum_mul_right]
    exact tsum_congr fun x => by rw [hF, x.2]
  have hsF : Summable fun p => F (e p) := e.summable_iff.mpr hs.of_norm
  have hsN : Summable fun p => ‖F (e p)‖ := e.summable_iff.mpr hs
  refine ⟨?_, ?_⟩
  · have hN := (e.hasSum_iff.mpr hs.hasSum).sigma fun y => (hsN.sigma_factor y).hasSum
    refine hN.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
    rw [w423081]
    exact norm_tsum_le_tsum_norm (hsN.sigma_factor y)
  · have hA := (e.hasSum_iff.mpr ha).sigma fun y => (hsF.sigma_factor y).hasSum
    refine hA.congr_fun fun y => ?_
    rw [w423081]
    rfl

private def w512256 (c : w935068 g M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M

private def w391351 (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (c : w935068 g M)
    (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
  Complex.exp (Real.pi * Complex.I * dotProduct u (Matrix.mulVec τ u) +
    2 * Real.pi * Complex.I * dotProduct u fun j => w j + ((c.2 j : ℕ) : ℂ) / M)

private theorem w985867 (q : Fin g → ℚ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) :
    w329949 (Matrix.of fun j k => q j * q k) q τ w =
      w745677 τ w (fun j => (q j : ℝ)) := by
  simp only [w329949, w745677, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Complex.ofReal_ratCast, Rat.cast_mul]
  congr 1
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

private theorem w208335 (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    w329949 A 0 τ z = w329949 A v τ 0 := by
  simp [w329949]

private theorem w880502 (c : w935068 g M) (n : Fin g → ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    w760836 c n * w329949 (Matrix.of fun j k => w303185 c n j * w303185 c n k)
      (w303185 c n) τ w = w391351 τ w c n := by
  simp only [w760836, w329949, w391351, ← Complex.exp_add, dotProduct,
    Matrix.mulVec, Matrix.of_apply]
  congr 1
  push_cast [w303185]
  have h1 : ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) *
      ∑ y, τ x y * ((n y : ℂ) + ((c.1 y : ℕ) : ℂ) / M) =
      ∑ x, ∑ y, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * ((n y : ℂ) + ((c.1 y : ℕ) : ℂ) / M) *
        τ x y :=
    Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * (w x + ((c.2 x : ℕ) : ℂ) / M) =
      ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * ((c.2 x : ℕ) : ℂ) / M +
        ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * w x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2]
  ring

private theorem w055676 (c : w935068 g M) (n : Fin g → ℤ) : ‖w760836 c n‖ = 1 := by
  rw [w760836, Complex.norm_exp]
  simp

private theorem w549837 (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : w935068 g M) (n : Fin g → ℤ) :
    ‖w391351 τ w c n‖ = ‖w745677 τ w (w512256 c n)‖ := by
  rw [← w880502, norm_mul, w055676, one_mul, w985867]
  congr 3
  funext j
  simp [w303185, w512256]

private theorem w343896 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (s : Multiset (Fin g)) (w : Fin g → ℂ) (c : w935068 g M) :
    Summable fun n => ‖w223043 s (w512256 c n) * w391351 τ w c n‖ := by
  refine (w153136 s hτ (fun j => ((c.1 j : ℕ) : ℝ) / M) w).congr fun n => ?_
  rw [norm_mul, norm_mul, w549837]
  rfl

section

open Matrix Real

private def w363787 (u : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, u j • ContinuousLinearMap.proj j

private lemma w625021 (u v : Fin g → ℂ) : w363787 u v = u ⬝ᵥ v := by
  simp [w363787, dotProduct]

private lemma w697023 (u : Fin g → ℂ) : ‖w363787 u‖ ≤ ∑ j, ‖u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  rw [w625021, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)

private def w528836 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  Complex.exp (π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j))

private lemma w367824 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ) (z : Fin g → ℂ) :
    (π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
      2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j)).re =
      -π * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * π * ∑ j, u j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma w749908 (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖w528836 τ u b z‖ ≤
      Real.exp (-(π * lam) * ∑ j, u j ^ 2 + 2 * π * R * ∑ j, |u j|) := by
  rw [w528836, Complex.norm_exp, w367824]
  refine Real.exp_le_exp.mpr ?_
  have w220495 : ∀ j, -(u j * (z j).im) ≤ R * |u j| := fun j => by
    calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
      _ = |u j| * |(z j).im| := abs_mul _ _
      _ ≤ |u j| * R := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = R * |u j| := mul_comm _ _
  have h1 : -∑ j, u j * (z j).im ≤ R * ∑ j, |u j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => w220495 j
  have h3 := mul_le_mul_of_nonneg_left (hq u) pi_pos.le
  nlinarith [pi_pos]

private lemma w139235 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) :
    HasFDerivAt (w528836 τ u b)
      (w528836 τ u b z • ((2 * π * Complex.I) • w363787 fun j => (u j : ℂ))) z := by
  have he : w528836 τ u b = fun x => Complex.exp ((π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (u j : ℂ)) + 2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ
        fun j => (b j : ℂ))) + ((2 * π * Complex.I) • w363787 fun j => (u j : ℂ)) x) := by
    funext x
    simp only [w528836, _root_.smul_apply, w625021, smul_eq_mul,
      dotProduct, mul_add, Finset.sum_add_distrib]
    ring_nf
  rw [he]
  exact (((2 * π * Complex.I) • w363787 fun j => (u j : ℂ)).hasFDerivAt.const_add _).cexp

private lemma w365532 (u : Fin g → ℝ) (j : Fin g) : |u j| ≤ Real.exp (∑ k, |u k|) := by
  have := Finset.single_le_sum (f := fun k => |u k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  linarith [Real.add_one_le_exp (∑ k, |u k|)]

private lemma w717241 (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖w528836 τ u b z • ((2 * π * Complex.I) • w363787 fun j => (u j : ℂ))‖ ≤
      2 * π * Real.exp (-(π * lam) * ∑ j, u j ^ 2 + (2 * π * R + 1) * ∑ j, |u j|) := by
  have hT := w749908 τ hq u b z hz
  have hL : ‖w363787 fun j => (u j : ℂ)‖ ≤ Real.exp (∑ j, |u j|) := by
    refine (w697023 _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (∑ j, |u j|)]
  have h2π : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  rw [norm_smul, norm_smul, h2π]
  calc ‖w528836 τ u b z‖ * (2 * π * ‖w363787 fun j => (u j : ℂ)‖)
      ≤ Real.exp (-(π * lam) * ∑ j, u j ^ 2 + 2 * π * R * ∑ j, |u j|) *
          (2 * π * Real.exp (∑ j, |u j|)) := by
        gcongr
    _ = 2 * π * Real.exp (-(π * lam) * ∑ j, u j ^ 2 + (2 * π * R + 1) * ∑ j, |u j|) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

private theorem w975408 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (z : Fin g → ℂ)
    (c : w935068 g M) (j : Fin g) :
    Summable (fun n : Fin g → ℤ => ‖((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) *
        Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => z j + ((c.2 j : ℕ) : ℂ) / M))‖) ∧
      HasSum (fun n : Fin g → ℤ => ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) *
        Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => z j + ((c.2 j : ℕ) : ℂ) / M)))
        (w645936 M τ z c j) := by
  obtain ⟨lam, w605702, hq⟩ := w137641.w396860 hτ
  let shift : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
  let idx : (Fin g → ℤ) → Fin g → ℝ := fun n j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have w220495 : ∀ n w, Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => w j + ((c.2 j : ℕ) : ℂ) / M)) = w528836 τ (idx n) shift w := by
    intro n w
    simp only [w528836, idx, shift]
    push_cast
    rfl
  have w696798 : ∀ n : Fin g → ℤ, ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (idx n j : ℂ) := by
    intro n
    simp only [idx]
    push_cast
    rfl
  simp only [w220495, w696798]
  have hθ : (fun w => w304546 M τ w c) =
      fun w => ∑' n, w528836 τ (idx n) shift w := by
    funext w
    rw [w304546]
    exact tsum_congr fun n => w220495 n w
  obtain ⟨R, w726349⟩ : ∃ R : ℝ, R = ‖z‖ + 1 := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [w726349]; positivity
  have w728137 : Summable fun n : Fin g → ℤ =>
      Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
    refine (w542500 0 (mul_pos pi_pos w605702) one_ne_zero (2 * π * R + 1)
      fun j => ((c.1 j : ℕ) : ℝ) / M).congr fun n => ?_
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, idx]
    congr 3 <;> exact Finset.sum_congr rfl fun j _ => by ring_nf
  have hball : ∀ x ∈ Metric.ball z 1, ∀ j, |(x j).im| ≤ R := by
    intro x hx j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc |(x j).im| ≤ ‖x j‖ := Complex.abs_im_le_norm _
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ ‖z‖ + ‖x - z‖ := norm_le_norm_add_norm_sub' x z
      _ ≤ R := by rw [w726349]; linarith
  have hz : z ∈ Metric.ball z 1 := Metric.mem_ball_self one_pos
  have hnorm : ∀ n, ‖w528836 τ (idx n) shift z‖ ≤
      Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
    intro n
    refine (w749908 τ hq (idx n) shift z (hball z hz)).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ ∑ j, |idx n j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    nlinarith
  have w029106 : Summable fun n => w528836 τ (idx n) shift z :=
    (w728137.of_nonneg_of_le (fun n => norm_nonneg _) hnorm).of_norm
  have hD := hasFDerivAt_tsum_of_isPreconnected (w728137.mul_left (2 * π)) Metric.isOpen_ball
    (convex_ball z 1).isPreconnected
    (fun n x _ => w139235 τ (idx n) shift x)
    (fun n x hx => w717241 τ hq _ _ x (hball x hx)) hz w029106 hz
  have w599326 : Summable fun n =>
      w528836 τ (idx n) shift z •
        ((2 * π * Complex.I) • w363787 fun j => (idx n j : ℂ)) :=
    Summable.of_norm_bounded (w728137.mul_left (2 * π))
      fun n => w717241 τ hq _ _ z (hball z hz)
  have hA := (w599326.hasSum.mapL (ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1))).div_const
    (2 * π * Complex.I)
  have w961354 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [pi_ne_zero]
  refine ⟨?_, ?_⟩
  · refine (w728137.mul_left 1).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    calc |idx n j| * ‖w528836 τ (idx n) shift z‖
        ≤ Real.exp (∑ k, |idx n k|) *
          Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + 2 * π * R * ∑ j, |idx n j|) :=
          mul_le_mul (w365532 _ j) (w749908 τ hq _ _ z (hball z hz))
            (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
          rw [← Real.exp_add]
          ring_nf
  · rw [w645936, hθ, hD.fderiv]
    refine hA.congr_fun fun n => ?_
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul,
      w625021, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp

end

private theorem w535900 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (z : Fin g → ℂ)
    (x : w043739 g M) :
    Summable (fun n => ‖w056823 τ z x n‖) ∧ HasSum (w056823 τ z x) (w170417 M τ z x) := by
  rcases x with (c | c) | ⟨c, j⟩
  · have ht : ∀ n, w056823 τ z (Sum.inl (Sum.inl c)) n = w391351 τ 0 c n := by
      intro n
      simp only [w056823, w986586, w646209, Sum.elim_inl, id_eq,
        Rat.cast_one, one_mul, Bool.false_eq_true, ite_false]
      rw [w208335 _ (w303185 c n), w880502]
    have hs : Summable fun n => ‖w391351 τ 0 c n‖ := by
      simpa [w223043] using w343896 hτ 0 0 c
    have w573381 : w170417 M τ z (Sum.inl (Sum.inl c)) = ∑' n, w391351 τ 0 c n := rfl
    rw [w573381, show w056823 τ z (Sum.inl (Sum.inl c)) = w391351 τ 0 c from funext ht]
    exact ⟨hs, hs.of_norm.hasSum⟩
  · have ht : ∀ n, w056823 τ z (Sum.inl (Sum.inr c)) n = w391351 τ z c n := by
      intro n
      simp only [w056823, w986586, w646209, Sum.elim_inl, Sum.elim_inr,
        id_eq, Rat.cast_one, one_mul, ite_true]
      rw [w880502]
    have hs : Summable fun n => ‖w391351 τ z c n‖ := by
      simpa [w223043] using w343896 hτ 0 z c
    have w573381 : w170417 M τ z (Sum.inl (Sum.inr c)) = ∑' n, w391351 τ z c n := rfl
    rw [w573381, show w056823 τ z (Sum.inl (Sum.inr c)) = w391351 τ z c from funext ht]
    exact ⟨hs, hs.of_norm.hasSum⟩
  · have ht : ∀ n, w056823 τ z (Sum.inr (c, j)) n =
        ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) * w391351 τ z c n := by
      intro n
      simp only [w056823, w986586, w646209, Sum.elim_inr, ite_true]
      rw [mul_assoc, w880502]
      congr 1
      push_cast [w303185]
      rfl
    obtain ⟨h1, h2⟩ := w975408 hτ z c j
    show _ ∧ HasSum _ (w645936 M τ z c j)
    refine ⟨h1.congr fun n => ?_, h2.congr_fun fun n => ?_⟩
    · rw [ht]
      rfl
    · rw [ht]
      rfl

private theorem w244849 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (z : Fin g → ℂ)
    (m : w043739 g M →₀ ℕ) :
    Summable (fun n : w054800 m → Fin g → ℤ =>
        ‖(w989072 n : ℂ) * w905437 n *
          w329949 (w694571 n) (w500513 n) τ z‖) ∧
      HasSum (fun n : w054800 m → Fin g → ℤ =>
          (w989072 n : ℂ) * w905437 n *
            w329949 (w694571 n) (w500513 n) τ z)
        (eval (w170417 M τ z) (monomial m 1)) := by
  obtain ⟨hs, ha⟩ := w454821 (fun s : w054800 m => w056823 τ z s.1)
    (fun s => w170417 M τ z s.1) (fun s => (w535900 hτ z s.1).1)
    (fun s => (w535900 hτ z s.1).2)
  rw [w933158]
  simp only [w032611] at hs ha
  exact ⟨hs, ha⟩

private theorem w020755 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (z : Fin g → ℂ)
    (m : w043739 g M →₀ ℕ) :
    Summable (fun w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖w724644 m w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z‖) ∧
      HasSum (fun w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          w724644 m w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z)
        (eval (w170417 M τ z) (monomial m 1)) := by
  obtain ⟨hs, ha⟩ := w244849 hτ z m
  have hc : ∀ w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ), w724644 m w294945.1 w294945.2 =
      ∑' n : {n : w054800 m → Fin g → ℤ // (w694571 n, w500513 n) = w294945},
        (w989072 n.1 : ℂ) * w905437 n.1 := by
    intro w294945
    rw [w724644]
    exact (Equiv.tsum_eq (Equiv.subtypeEquivRight fun n => by
      rw [Prod.ext_iff]) (fun n => (w989072 n.1 : ℂ) * w905437 n.1)).symm
  have key := w366968
    (fun n : w054800 m → Fin g → ℤ => (w989072 n : ℂ) * w905437 n *
      w329949 (w694571 n) (w500513 n) τ z)
    (fun n => (w989072 n : ℂ) * w905437 n)
    (fun w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) => w329949 w294945.1 w294945.2 τ z)
    (fun n => (w694571 n, w500513 n)) (fun _ => rfl) hs ha
  simp only [hc]
  exact key

theorem w795088 : w302764 g M := by
  intro _ Q τ z hτ
  have hQ : ∀ w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      w800728 Q w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z =
        ∑ m ∈ Q.support, Q.coeff m *
          (w724644 m w294945.1 w294945.2 * w329949 w294945.1 w294945.2 τ z) := by
    intro w294945
    simp only [w800728, Finset.sum_mul, mul_assoc]
  have w573381 : eval (w170417 M τ z) Q =
      ∑ m ∈ Q.support, Q.coeff m * eval (w170417 M τ z) (monomial m 1) := by
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum, eval_monomial, one_mul]
  simp only [hQ, w573381]
  refine ⟨?_, hasSum_sum fun m _ => (w020755 hτ z m).2.mul_left _⟩
  refine (summable_sum (s := Q.support)
    fun m _ => ((w020755 hτ z m).1.mul_left ‖Q.coeff m‖)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun w294945 => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end w439130.w611278
