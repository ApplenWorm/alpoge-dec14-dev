module
public import P.M01925

noncomputable section

namespace w439130.w611278

open Complex Matrix Real

variable {g : ℕ}

private lemma w402575 :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have w220781 := w402575 g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) w220781 (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma w371924 {lam C : ℝ} (w605702 : 0 < lam) (hC : 0 ≤ C) (a : ℝ) :
    Summable fun n : ℤ => Real.exp (-lam * ((n : ℝ) + a) ^ 2 + C * |(n : ℝ) + a|) := by
  have hs := (summable_pow_mul_jacobiTheta₂_term_bound ((2 * lam * |a| + C) / (2 * π))
    (div_pos w605702 pi_pos) 0).mul_left (Real.exp (C * |a|))
  refine hs.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => ?_
  rw [pow_zero, one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by rw [← abs_mul]; exact neg_abs_le _
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le (n : ℝ) a) hC
  have h3 := mul_le_mul_of_nonneg_left h1 w605702.le
  have hpi : π ≠ 0 := pi_pos.ne'
  have h4 : -π * (lam / π * (n : ℝ) ^ 2 - 2 * ((2 * lam * |a| + C) / (2 * π)) * |(n : ℝ)|) =
      -lam * (n : ℝ) ^ 2 + (2 * lam * |a| + C) * |(n : ℝ)| := by
    field_simp
    ring
  rw [Int.cast_abs, h4]
  nlinarith [mul_nonneg w605702.le (sq_nonneg a)]

private lemma w885829 (A : Matrix (Fin g) (Fin g) ℝ) (hA : A.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have hq : Continuous fun x : Fin g → ℝ => x ⬝ᵥ A *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨y, hyS, w159613⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one) hq.continuousOn
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyS
  have hm : 0 < y ⬝ᵥ A *ᵥ y := by simpa using hA.dotProduct_mulVec_pos hy0
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨(y ⬝ᵥ A *ᵥ y) / g, div_pos hm hg', fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set r := ‖x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hx
  have hxS : r⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, ← hr, hr0.ne', abs_of_pos hr0]
  have hle : y ⬝ᵥ A *ᵥ y ≤ (r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x) := w159613 hxS
  have w269974 : x ⬝ᵥ A *ᵥ x = r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hsum : ∑ j, x j ^ 2 ≤ g * r ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, r ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x j) 2
      _ = g * r ^ 2 := by simp
  calc (y ⬝ᵥ A *ᵥ y) / g * ∑ j, x j ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) / g * (g * r ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (div_pos hm hg').le
    _ = r ^ 2 * (y ⬝ᵥ A *ᵥ y) := by field_simp
    _ ≤ r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    _ = x ⬝ᵥ A *ᵥ x := w269974.symm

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
  cexp (π * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j))

private lemma w367824 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ) (z : Fin g → ℂ) :
    (π * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
      2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j)).re =
      -π * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * π * ∑ j, u j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma w749908 (τ : Matrix (Fin g) (Fin g) ℂ) {lam R C : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (w911481 : 2 * π * R ≤ C) (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖w528836 τ u b z‖ ≤ ∏ j, Real.exp (-(π * lam) * u j ^ 2 + C * |u j|) := by
  rw [w528836, Complex.norm_exp, w367824, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have w220495 : ∀ j, -(u j * (z j).im) ≤ R * |u j| := fun j => by
    calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
      _ = |u j| * |(z j).im| := abs_mul _ _
      _ ≤ |u j| * R := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = R * |u j| := mul_comm _ _
  have h1 : -∑ j, u j * (z j).im ≤ R * ∑ j, |u j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => w220495 j
  have h2 : (2 * π * R) * ∑ j, |u j| ≤ C * ∑ j, |u j| :=
    mul_le_mul_of_nonneg_right w911481 (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (hq u) pi_pos.le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [pi_pos]


private def w625931 (u : Fin g → ℝ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  (2 * π * I) • w363787 fun j => (u j : ℂ)

private lemma w667475 (u : Fin g → ℝ) : ‖w625931 u‖ ≤ 2 * π * ∑ j, |u j| := by
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  refine (norm_smul_le _ _).trans ?_
  rw [h2π]
  refine mul_le_mul_of_nonneg_left ((w697023 _).trans_eq ?_) (by positivity)
  simp [Complex.norm_real]

private lemma w428777 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z h : Fin g → ℂ) :
    w528836 τ u b (z + h) = w528836 τ u b z * cexp (w625931 u h) := by
  rw [w528836, w528836, ← Complex.exp_add]
  congr 1
  simp only [w625931, FunLike.coe_smul, Pi.smul_apply, w625021,
    smul_eq_mul, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private def w639804 (a : ℂ) (L : (Fin g → ℂ) →L[ℂ] ℂ) (k : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin g → ℂ) ℂ :=
  (a / k.factorial) • (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
    fun _ => L

private lemma w420911 (a : ℂ) (L : (Fin g → ℂ) →L[ℂ] ℂ) (k : ℕ)
    (h : Fin g → ℂ) : w639804 a L k (fun _ => h) = a * L h ^ k / k.factorial := by
  simp [w639804, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  ring

private lemma w777285 (a : ℂ) (L : (Fin g → ℂ) →L[ℂ] ℂ) (k : ℕ) :
    ‖w639804 a L k‖ ≤ ‖a‖ * ‖L‖ ^ k / k.factorial := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have w728137 : ∏ i, ‖L (m i)‖ ≤ ‖L‖ ^ k * ∏ i, ‖m i‖ := by
    rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
    gcongr with i
    exact L.le_opNorm _
  simp only [w639804, _root_.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, smul_eq_mul, norm_mul,
    norm_div, norm_prod, Complex.norm_natCast]
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  calc ‖a‖ / k.factorial * ∏ i, ‖L (m i)‖ ≤ ‖a‖ / k.factorial * (‖L‖ ^ k * ∏ i, ‖m i‖) :=
        mul_le_mul_of_nonneg_left w728137 (by positivity)
    _ = ‖a‖ * ‖L‖ ^ k / k.factorial * ∏ i, ‖m i‖ := by ring

private lemma w634220 (x : ℝ) :
    HasSum (fun k : ℕ => x ^ k / k.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma w241025 (x : ℂ) :
    HasSum (fun k : ℕ => x ^ k / k.factorial) (cexp x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp x

public theorem w459582 : w944295 := by
  intro g M τ hτ c z₀ _
  obtain ⟨lam, w605702, hq⟩ := w885829 _ hτ.2
  let shift : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
  let idx : (Fin g → ℤ) → Fin g → ℝ := fun n j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have hθ : (fun z => w304546 M τ z c) =
      fun z => ∑' n, w528836 τ (idx n) shift z := by
    funext z
    simp only [w304546, w528836, idx, shift]
    push_cast
    rfl
  rw [hθ]
  let a : (Fin g → ℤ) → ℂ := fun n => w528836 τ (idx n) shift z₀
  let L : (Fin g → ℤ) → (Fin g → ℂ) →L[ℂ] ℂ := fun n => w625931 (idx n)
  have hz : ∀ j, |(z₀ j).im| ≤ ‖z₀‖ := fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z₀ j)
  have hD : Summable fun n => ‖a n‖ * Real.exp ‖L n‖ := by
    have w728137 := w402575 g
      (fun j k => Real.exp (-(π * lam) * ((k : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 +
        (2 * π * ‖z₀‖ + 2 * π) * |(k : ℝ) + ((c.1 j : ℕ) : ℝ) / M|))
      (fun _ _ => (Real.exp_pos _).le)
      fun j => w371924 (mul_pos pi_pos w605702) (by positivity) _
    refine w728137.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have hT := w749908 τ hq le_rfl (idx n) shift z₀ hz
    have hL : Real.exp ‖L n‖ ≤ ∏ j, Real.exp (2 * π * |idx n j|) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (w667475 _)
    calc ‖a n‖ * Real.exp ‖L n‖ ≤
          (∏ j, Real.exp (-(π * lam) * idx n j ^ 2 + 2 * π * ‖z₀‖ * |idx n j|)) *
            ∏ j, Real.exp (2 * π * |idx n j|) :=
        mul_le_mul hT hL (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = _ := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.exp_add]
        simp only [idx]
        ring_nf
  have hbound : ∀ k n, ‖w639804 (a n) (L n) k‖ ≤ ‖a n‖ * Real.exp ‖L n‖ := by
    intro k n
    refine (w777285 _ _ _).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_hasSum (w634220 _) k fun _ _ => by positivity) (norm_nonneg _)
  have hsk : ∀ k, Summable fun n => w639804 (a n) (L n) k :=
    fun k => Summable.of_norm_bounded hD (hbound k)
  let p : FormalMultilinearSeries ℂ (Fin g → ℂ) ℂ :=
    fun k => ∑' n, w639804 (a n) (L n) k
  have hp : HasFPowerSeriesOnBall (fun z => ∑' n, w528836 τ (idx n) shift z) p z₀ 1 := by
    refine ⟨?_, one_pos, fun {h} hh => ?_⟩
    · have hr := p.le_radius_of_bound (∑' n, ‖a n‖ * Real.exp ‖L n‖) (r := 1) fun k => by
        rw [NNReal.coe_one, one_pow, mul_one]
        exact tsum_of_norm_bounded hD.hasSum (hbound k)
      simpa using hr
    have w420040 : ‖h‖ ≤ 1 := by
      have h' : edist h 0 < 1 := hh
      rw [edist_dist, ENNReal.ofReal_lt_one, dist_zero_right] at h'
      exact h'.le
    let f : (Fin g → ℤ) × ℕ → ℂ := fun q => a q.1 * L q.1 h ^ q.2 / q.2.factorial
    have hF : Summable fun q : (Fin g → ℤ) × ℕ => ‖a q.1‖ * ‖L q.1‖ ^ q.2 / q.2.factorial := by
      refine (summable_prod_of_nonneg fun q => by positivity).2 ⟨fun n => ?_, ?_⟩
      · simp only [mul_div_assoc]
        exact (w634220 _).summable.mul_left _
      · refine hD.congr fun n => ?_
        simp only [mul_div_assoc]
        rw [tsum_mul_left, (w634220 _).tsum_eq]
    have hf : Summable f := by
      refine Summable.of_norm_bounded hF fun q => ?_
      simp only [f, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      gcongr
      exact (L q.1).le_of_opNorm_le le_rfl h |>.trans (by
        simpa using mul_le_mul_of_nonneg_left w420040 (norm_nonneg (L q.1)))
    have w908846 : HasSum (fun n => a n * cexp (L n h)) (∑' q, f q) :=
      hf.hasSum.prod_fiberwise fun n => by
        simp only [f, mul_div_assoc]
        exact (w241025 _).mul_left _
    have hcol : HasSum (fun k => p k fun _ => h) (∑' q, f q) := by
      have hswap : HasSum (f ∘ Equiv.prodComm ℕ (Fin g → ℤ)) (∑' q, f q) :=
        (Equiv.prodComm ℕ (Fin g → ℤ)).hasSum_iff.2 hf.hasSum
      refine hswap.prod_fiberwise fun k => ?_
      have hk := (hsk k).hasSum.mapL
        (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => Fin g → ℂ) ℂ fun _ => h)
      simpa [f, w420911] using hk
    have w107972 : (∑' n, w528836 τ (idx n) shift (z₀ + h)) = ∑' q, f q := by
      rw [← w908846.tsum_eq]
      exact tsum_congr fun n => w428777 τ (idx n) shift z₀ h
    simpa only [w107972] using hcol
  exact hp.analyticAt

end w439130.w611278
