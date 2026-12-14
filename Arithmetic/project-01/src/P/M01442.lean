import P.M98322
import P.M89908
import P.M79346

noncomputable section

open Metric Set Filter Topology

namespace w439130.w772194.v795747

open w165641 w989138

variable {N M : ℕ}

private theorem w310208 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : ℂ) (x : v506607 N) : MvPolynomial.eval (c • x) p = c ^ d * MvPolynomial.eval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : (m.sum fun _ k => k) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul, ← hd, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  ring

private theorem w247572 (p : MvPolynomial (Fin N) ℂ) :
    Differentiable ℂ fun x : v506607 N => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (differentiable_apply i)

private theorem w736067 {x : v506607 N} (hx : x ≠ 0) : 0 < w142498 x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem w124187 (c : ℂ) (v : v506607 N) : w142498 (c • v) = ‖c‖ ^ 2 * w142498 v := by
  simp [w142498, mul_pow, Finset.mul_sum]

private theorem w584610 (v : v506607 N) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private def w599225 (ρ : ℝ) (y x : v506607 N) : ℝ :=
  ρ * ‖star y ⬝ᵥ x‖ ^ 2 - w142498 ((w142498 y : ℂ) • x - (star y ⬝ᵥ x) • y)

private theorem w376577 (ρ : ℝ) (y : v506607 N) : Continuous (w599225 ρ y) := by
  show Continuous fun x => w599225 ρ y x
  simp only [w599225, w142498, dotProduct]
  fun_prop

private theorem w881067 (ρ : ℝ) (y x : v506607 N) (c : ℂ) :
    w599225 ρ y (c • x) = ‖c‖ ^ 2 * w599225 ρ y x := by
  have h1 : (w142498 y : ℂ) • (c • x) - (star y ⬝ᵥ (c • x)) • y =
      c • ((w142498 y : ℂ) • x - (star y ⬝ᵥ x) • y) := by
    rw [dotProduct_smul, smul_eq_mul, smul_sub, smul_comm c (w142498 y : ℂ) x, mul_smul]
  rw [w599225, w599225, h1, w124187, dotProduct_smul, smul_eq_mul, norm_mul]
  ring

private theorem w567518 (ρ : ℝ) (y : v506607 N) (c : ℂ) :
    w599225 ρ y (c • y) = ρ * ‖c‖ ^ 2 * w142498 y ^ 2 := by
  have w315725 : star y ⬝ᵥ y = (w142498 y : ℂ) := by
    simp [dotProduct, w142498, Complex.conj_mul']
  have h0 : (w142498 y : ℂ) • (c • y) - (star y ⬝ᵥ (c • y)) • y = 0 := by
    rw [dotProduct_smul, w315725, smul_smul, smul_eq_mul, mul_comm c, sub_self]
  rw [w599225, h0, dotProduct_smul, w315725, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (w584610 y)]
  simp [w142498]
  ring

private theorem w585106 {ρ ρ' : ℝ} (h : ρ ≤ ρ') (y x : v506607 N) : w599225 ρ y x ≤ w599225 ρ' y x := by
  unfold w599225
  gcongr

private theorem w785054 (u v : v506607 N) : w142498 (u + v) ≤ 2 * w142498 u + 2 * w142498 v := by
  unfold w142498
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := norm_add_le (u i) (v i)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖u i‖ - ‖v i‖), norm_nonneg (u i), norm_nonneg (v i), norm_nonneg (u i + v i)]

private theorem w524542 (v : v506607 N) : w142498 v ≤ N * ‖v‖ ^ 2 := by
  unfold w142498
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private theorem w087526 (v : v506607 N) : ‖v‖ ≤ Real.sqrt (w142498 v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

private theorem w679289 {y x : v506607 N} (hy : 0 < w142498 y) {ρ : ℝ} (hρ : ρ ≤ w142498 y / 4)
    (hx : 0 < w599225 ρ y x) : star y ⬝ᵥ x ≠ 0 ∧ w142498 ((star y ⬝ᵥ x)⁻¹ • x) ≤ 3 / w142498 y ∧
      1 / (4 * w142498 y) ≤ w142498 ((star y ⬝ᵥ x)⁻¹ • x) := by
  unfold w599225 at hx
  set l := star y ⬝ᵥ x with w004168
  have hl : l ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    nlinarith [w584610 ((w142498 y : ℂ) • x - (0 : ℂ) • y)]
  set Z := l⁻¹ • x
  set W := (w142498 y : ℂ) • Z - y
  have hW : (w142498 y : ℂ) • x - l • y = l • W := by
    ext i
    simp only [W, Z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have w667311 : 0 < ‖l‖ ^ 2 := by positivity
  have w899388 : w142498 W < ρ := by
    rw [hW, w124187] at hx
    nlinarith
  have w249481 : w142498 ((w142498 y : ℂ) • Z) = w142498 y ^ 2 * w142498 Z := by
    rw [w124187, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have w974735 := w785054 W y
  have hlo := w785054 ((w142498 y : ℂ) • Z) (-W)
  rw [show W + y = (w142498 y : ℂ) • Z by simp [W], w249481] at w974735
  rw [show (w142498 y : ℂ) • Z + -W = y by simp [W], w249481,
    show w142498 (-W) = w142498 W by simpa using w124187 (-1) W] at hlo
  have h0 := w584610 W
  refine ⟨hl, ?_, ?_⟩
  · rw [le_div_iff₀ hy]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

private theorem w193695 (hG : w915377) {y : v506607 N} (hy : y ≠ 0) {ρ : ℝ}
    (hρ : ρ ≤ w142498 y / 4) : ∃ K : ℝ, ∀ (X : ℂ → v506607 N) (s : ℝ), 0 < s → DifferentiableOn ℂ X (ball 0 s) →
      (∀ z ∈ ball (0 : ℂ) s, 0 < w599225 ρ y (X z)) → w189011 (X 0) (deriv X 0) ≤ K / s ^ 2 := by
  have hny : 0 < w142498 y := w736067 hy
  refine ⟨48 * N, fun X s hs hX w054873 => ?_⟩
  set l : v506607 N → ℂ := fun x => star y ⬝ᵥ x with w004168
  have w760782 : Differentiable ℂ l := by
    simp only [w004168, dotProduct]
    fun_prop
  set Z : ℂ → v506607 N := fun z => (l (X z))⁻¹ • X z with w508491
  have hb := fun z hz => w679289 hny hρ (w054873 z hz)
  have h0s : (0 : ℂ) ∈ ball (0 : ℂ) s := mem_ball_self hs
  have w764872 : DifferentiableOn ℂ (fun z => l (X z)) (ball 0 s) := w760782.comp_differentiableOn hX
  have w675658 : DifferentiableOn ℂ Z (ball 0 s) :=
    (w764872.inv fun z hz => (hb z hz).1).smul hX
  have w019127 : DifferentiableAt ℂ Z 0 := w675658.differentiableAt (isOpen_ball.mem_nhds h0s)
  have w308160 : DifferentiableAt ℂ (fun z => l (X z)) 0 := w764872.differentiableAt (isOpen_ball.mem_nhds h0s)
  have heq : (fun z => l (X z) • Z z) =ᶠ[𝓝 0] X := by
    filter_upwards [isOpen_ball.mem_nhds h0s] with z hz
    simp only [Z]
    rw [smul_smul, mul_inv_cancel₀ (show l (X z) ≠ 0 from (hb z hz).1), one_smul]
  have w197245 : deriv X 0 = l (X 0) • deriv Z 0 + deriv (fun z => l (X z)) 0 • Z 0 :=
    ((w308160.hasDerivAt.smul w019127.hasDerivAt).congr_of_eventuallyEq heq.symm).deriv
  have w966046 : X 0 = l (X 0) • Z 0 := heq.eq_of_nhds.symm
  obtain ⟨hl, w609424, w600534⟩ := hb 0 h0s
  have w247349 : 0 < w142498 (Z 0) := lt_of_lt_of_le (by positivity) w600534
  have hZne : Z 0 ≠ 0 := fun h => by simp [h, w142498] at w247349
  obtain ⟨-, -, w858944, hinv⟩ := ((hG N 0).2 (Z 0) hZne).2 (deriv Z 0)
  have hf : w189011 (X 0) (deriv X 0) = w189011 (Z 0) (deriv Z 0) := by
    have h1 := hinv (l (X 0)) (deriv (fun z => l (X z)) 0) hl
    rw [← w966046, ← w197245] at h1
    exact h1
  set T := Real.sqrt (3 / w142498 y)
  have w344415 : 0 < s / 2 := half_pos hs
  have w754823 : closedBall (0 : ℂ) (s / 2) ⊆ ball 0 s := closedBall_subset_ball (half_lt_self hs)
  have w005232 : closure (ball (0 : ℂ) (s / 2)) ⊆ ball 0 s := by rwa [closure_ball _ w344415.ne']
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le w344415 (w675658.mono w005232).diffContOnCl
    (C := T) fun z hz => (w087526 _).trans (Real.sqrt_le_sqrt
      (hb z (w754823 (sphere_subset_closedBall hz))).2.1)
  have w944431 : T ^ 2 = 3 / w142498 y := Real.sq_sqrt (by positivity)
  have w469865 : ‖deriv Z 0‖ ^ 2 ≤ (T / (s / 2)) ^ 2 := by gcongr
  have hN := w524542 (deriv Z 0)
  have hfd := w858944
  rw [hf]
  calc w189011 (Z 0) (deriv Z 0) ≤ w142498 (deriv Z 0) / w142498 (Z 0) := hfd
    _ ≤ w142498 (deriv Z 0) * (4 * w142498 y) := by
        rw [div_le_iff₀ w247349]
        have := w584610 (deriv Z 0)
        rw [div_le_iff₀ (by positivity)] at w600534
        nlinarith
    _ ≤ N * (T / (s / 2)) ^ 2 * (4 * w142498 y) := by
        gcongr
        exact hN.trans (by gcongr)
    _ = 48 * N / s ^ 2 := by
        rw [div_pow, w944431]
        field_simp
        ring

private theorem w251770 {x : v506607 N} (hx : w142498 x = 0) : x = 0 := by
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hx i (Finset.mem_univ _)
  simpa using h

private theorem w936653 (w686387 : w889430) {n : ℕ} {C : Cone N n} {x : v506607 N} (hx : x ∈ C.w715738) :
    ∃ s : ℂ, s ≠ 0 ∧ s⁻¹ • x ∈ C.w715738 ∧ w142498 (s⁻¹ • x) = 1 ∧ x = s • (s⁻¹ • x) := by
  have hpos := w736067 hx.1
  have hs : (Real.sqrt (w142498 x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos)
  refine ⟨Real.sqrt (w142498 x), hs, (((w686387 N n C).2.2 x hx).1 _ (inv_ne_zero hs)).1, ?_, ?_⟩
  · rw [w124187, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem w887425 (w686387 : w889430) {n : ℕ} {C : Cone N n} {y : v506607 N} (hy : y ∈ C.w715738)
    {Q : v506607 N → Prop} (hQ : IsClosed {x | Q x}) (hQs : ∀ x ∈ C.w715738, ∀ c : ℂ, c ≠ 0 → Q (c • x) → Q x)
    (w611094 : ∀ c : ℂ, c ≠ 0 → ¬ Q (c • y)) : ∃ ρ > 0, ∀ x ∈ C.w715738, 0 ≤ w599225 ρ y x → ¬ Q x := by
  set Z := {x ∈ C.w715738 | w142498 x = 1} ∩ {x | Q x} with w508491
  have w512847 : IsCompact Z := (w686387 N n C).1.inter_right hQ
  set g : v506607 N → ℝ := fun x => w142498 ((w142498 y : ℂ) • x - (star y ⬝ᵥ x) • y) with w799495
  set f : v506607 N → ℝ := fun x => ‖star y ⬝ᵥ x‖ ^ 2 with w388461
  have w316762 : ∀ ρ x, w599225 ρ y x = ρ * f x - g x := fun ρ x => rfl
  have w783857 : Continuous g := by
    have h1 := w376577 0 y
    have : g = fun x => - w599225 0 y x := by funext x; simp [w316762, f]
    rw [this]; exact h1.neg
  have hfc : Continuous f := by
    have h1 := (w376577 1 y).add w783857
    have : f = fun x => w599225 1 y x + g x := by funext x; simp [w316762]
    rw [this]; exact h1
  have w455624 : ∀ x ∈ Z, 0 < g x := by
    rintro x ⟨⟨hx, hx1⟩, hQx⟩
    rcases (show (0 : ℝ) ≤ g x from Finset.sum_nonneg fun _ _ => by positivity).lt_or_eq with h | h
    · exact h
    exfalso
    have h0 := w251770 h.symm
    have hny : (w142498 y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (w736067 hy.1).ne'
    have hxy : x = ((w142498 y : ℂ)⁻¹ * (star y ⬝ᵥ x)) • y := by
      rw [mul_smul, ← sub_eq_zero.1 h0, smul_smul, inv_mul_cancel₀ hny, one_smul]
    have hc : (w142498 y : ℂ)⁻¹ * (star y ⬝ᵥ x) ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at hxy
      rw [hxy] at hx1
      simp [w142498] at hx1
    exact w611094 _ hc (hxy ▸ hQx)
  obtain ⟨ρ, hρ, w064593⟩ : ∃ ρ > 0, ∀ x ∈ Z, w599225 ρ y x < 0 := by
    rcases Z.eq_empty_or_nonempty with hE | w713276
    · exact ⟨1, one_pos, by simp [hE]⟩
    obtain ⟨w790841, hxm, w159613⟩ := w512847.exists_isMinOn w713276 w783857.continuousOn
    obtain ⟨xM, w755455, hmax⟩ := w512847.exists_isMaxOn w713276 hfc.continuousOn
    have hm := w455624 w790841 hxm
    have hB : 0 ≤ f xM := by positivity
    refine ⟨g w790841 / (f xM + 1), by positivity, fun x hx => ?_⟩
    rw [w316762]
    have h1 : f x ≤ f xM := hmax hx
    have h2 : g w790841 ≤ g x := w159613 hx
    have h3 : g w790841 / (f xM + 1) * f x ≤ g w790841 / (f xM + 1) * f xM := by gcongr
    have h4 : g w790841 / (f xM + 1) * f xM < g w790841 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨ρ, hρ, fun x hx hw hQx => ?_⟩
  obtain ⟨s, hs, hx1, hn1, hxs⟩ := w936653 w686387 hx
  have w146387 : Q (s⁻¹ • x) := hQs _ hx1 s hs (hxs ▸ hQx)
  have hw1 := w064593 _ ⟨⟨hx1, hn1⟩, w146387⟩
  rw [hxs, w881067] at hw
  have : 0 < ‖s‖ ^ 2 := by positivity
  nlinarith

private theorem w253811 (w686387 : w889430) {n : ℕ} {C : Cone N n} {S Δ : Set (v506607 M)}
    (w961691 : ∀ p ∈ S, ∀ c : ℂ, c ≠ 0 → c • p ∈ S) (w048444 : w910908 S Δ) {A : v506607 N → v506607 M} {d : ℕ}
    (hA : Differentiable ℂ A) (hAs : ∀ (c : ℂ) x, A (c • x) = c ^ d • A x) {U : Set (v506607 N)}
    (hU : IsOpen U) (w001722 : ∀ x ∈ C.w715738 ∩ U, A x ∈ S) {y : v506607 N} (hy : y ∈ C.w715738) (hyU : y ∈ U)
    (w913813 : A y ∉ Δ) {ρ : ℝ} (hρ : 0 < ρ) (w054873 : ∀ x ∈ C.w715738, 0 ≤ w599225 ρ y x → x ∈ U)
    (hinj : ∀ x ∈ C.w715738, x ∈ U → ∀ c : ℂ, A x = c • A y → ∃ μ : ℂ, μ ≠ 0 ∧ x = μ • y) :
    ∃ δ > 0, ∀ x ∈ C.w715738, w599225 ρ y x = 0 → ∀ c : ℂ, c ≠ 0 → ∀ L, v887503 S L (A y) (c • A x) → δ ≤ L := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_le] at hcon
  set K := {x ∈ C.w715738 | w142498 x = 1} ∩ {x | w599225 ρ y x = 0} with w423438
  have hK : IsCompact K := (w686387 N n C).1.inter_right (isClosed_eq (w376577 ρ y) continuous_const)
  have hseq : ∀ k : ℕ, ∃ u ∈ K, ∃ L < 1 / ((k : ℝ) + 1), v887503 S L (A y) (A u) := by
    intro k
    obtain ⟨x, hx, hw, c, hc, L, hL, w788170⟩ := hcon (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨s, hs, hx1, hn1, hxs⟩ := w936653 w686387 hx
    refine ⟨s⁻¹ • x, ⟨⟨hx1, hn1⟩, ?_⟩, L, w788170, ?_⟩
    · show w599225 ρ y (s⁻¹ • x) = 0
      rw [w881067, hw, mul_zero]
    · have h2 := w780592 hL (inv_ne_zero (mul_ne_zero hc (pow_ne_zero d hs)))
      have e1 : (c * s ^ d)⁻¹ * c * s ^ d = 1 := by
        rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc (pow_ne_zero d hs))]
      rwa [hxs, hAs, smul_smul, smul_smul, e1, one_smul] at h2
  choose u hu L hL hch using hseq
  obtain ⟨xs, hxs, φ, hφ, hlim⟩ := hK.tendsto_subseq hu
  have w849029 : xs ∈ C.w715738 := hxs.1.1
  have w016689 : xs ∈ U := w054873 xs w849029 (le_of_eq hxs.2.symm)
  have w252126 : Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝[C.w715738] xs) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Filter.Eventually.of_forall fun k => (hu (φ k)).1.1⟩
  have w579418 : ∀ ε > 0, ∃ L < ε, v887503 S L (A y) (A xs) := by
    intro ε hε
    have w000881 := w252126.eventually (w959881 w686387 w961691 hA hAs hU w001722 w849029 w016689 (half_pos hε))
    have w740289 : ∀ᶠ k in Filter.atTop, 1 / ((φ k : ℝ) + 1) < ε / 2 := by
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (half_pos hε)
      refine Filter.eventually_atTop.2 ⟨k₀, fun k hk => lt_of_le_of_lt ?_ hk₀⟩
      have : (k₀ : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ.id_le k)
      gcongr
    obtain ⟨k, w578897, w053627⟩ := (w000881.and w740289).exists
    obtain ⟨L', hL', w374706⟩ := (w578897 1 one_ne_zero).2
    rw [one_smul] at w374706
    exact ⟨L (φ k) + L', by linarith [hL (φ k)], w625577 (hch (φ k)) w374706⟩
  rcases w048444 (A y) (w001722 y ⟨hy, hyU⟩) (A xs) (w001722 xs ⟨w849029, w016689⟩) w579418 with ⟨c, hc⟩ | ⟨w492350, -⟩
  · obtain ⟨μ, hμ, w450180⟩ := hinj xs w849029 w016689 c hc
    have h1 : w599225 ρ y xs = 0 := hxs.2
    rw [w450180, w567518] at h1
    have hny := w736067 hy.1
    have : 0 < ρ * ‖μ‖ ^ 2 * w142498 y ^ 2 := by positivity
    linarith
  · exact w913813 w492350

private theorem w078536 {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε < 1 ∧ ∀ s : ℝ, 0 ≤ s → s < ε → Real.log ((1 + s) / (1 - s)) < δ := by
  have hc : ContinuousAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) 0 := by
    refine ContinuousAt.log ?_ (by norm_num)
    exact (continuous_const.add continuous_id).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by norm_num)
  obtain ⟨ε₀, hε₀, hε⟩ := Metric.continuousAt_iff.1 hc δ hδ
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun s hs0 hs => ?_⟩
  have h1 := hε (x := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hs.trans_le (min_le_left _ _))
  simp only [add_zero, sub_zero, div_one, Real.log_one, Real.dist_eq] at h1
  exact (le_abs_self _).trans_lt h1

private theorem w975485 (w686387 : w889430) {n : ℕ} (C : Pair N n) {x : v506607 N} (hx : x ∈ C.v668078)
    {c : ℂ} (hc : c ≠ 0) : c • x ∈ C.v668078 := by
  have hcx : c • x ∈ C.w715738 := (((w686387 N n C.toCone).2.2 x hx.1).1 c hc).1
  refine ⟨hcx, ((C.fibre _ hcx).2.2.2.2).1 fun V hV => ?_⟩
  have hVx : C.v864413 x V := by
    have := (((w686387 N n C.toCone).2.2 (c • x) hcx).1 c⁻¹ (inv_ne_zero hc)).2 V hV
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  obtain ⟨c', hc'⟩ := ((C.fibre x hx.1).2.2.2.2).2 hx.2 V hVx
  refine ⟨(c ^ C.e)⁻¹ • c', ?_⟩
  rw [← hc']
  funext l
  simp only [v279246, Pi.smul_apply, smul_eq_mul, w310208 (C.degrees.1 _ l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hce : c ^ C.e ≠ 0 := pow_ne_zero _ hc
  field_simp

theorem w090852 : w931227 := by
  intro hG w686387 N n M e e' C S Δ a₀ b h hS0 w961691 w048444 he hb ha hloc hab y hy hhy w913813
  set A : v506607 N → v506607 M := fun x i => MvPolynomial.eval x (a₀ i) with w948971
  set B : v506607 M → v506607 N := fun q l => MvPolynomial.eval q (b l) with w332491
  have w057948 : Differentiable ℂ A := differentiable_pi.2 fun i => w247572 (a₀ i)
  have hAs : ∀ (c : ℂ) x, A (c • x) = c ^ e' • A x := fun c x => funext fun i => by
    simp [A, w310208 (ha i)]
  have hBs : ∀ (c : ℂ) q, B (c • q) = c ^ e • B q := fun c q => funext fun l => by
    simp [B, w310208 (hb l)]
  have hBA : ∀ x ∈ C.w715738, B (A x) = MvPolynomial.eval x h • x := fun x hx => funext fun l => by
    simpa [B, A] using hab x hx l
  have hB0 : B 0 = 0 := by
    have := hBs 0 0
    rwa [zero_smul, zero_pow he.ne', zero_smul] at this
  have w883989 : ∀ x ∈ C.v668078, A x ∈ insert 0 S := by
    intro x hx
    obtain ⟨a, haS, hrel⟩ := hloc x hx
    by_cases h0 : A x = 0
    · exact Or.inl h0
    refine Or.inr (w794571 hS0 w961691 haS h0 fun i j => ?_)
    simpa [A] using hrel x hx.1 i j
  set U : Set (v506607 N) := {x | MvPolynomial.eval x h ≠ 0} ∩ {x | ∃ l, MvPolynomial.eval x (C.w512112 l) ≠ 0}
    with w119769
  have hU : IsOpen U := by
    refine (isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const).inter ?_
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun l => isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have w001722 : ∀ x ∈ C.w715738 ∩ U, A x ∈ S := by
    rintro x ⟨hx, hxU⟩
    rcases w883989 x ⟨hx, hxU.2⟩ with h0 | h0
    · exfalso
      have h1 := hBA x hx
      rw [show A x = 0 from h0, hB0] at h1
      exact smul_ne_zero hxU.1 hx.1 h1.symm
    · exact h0
  have w557215 : ∀ x ∈ C.w715738, ∀ c : ℂ, c ≠ 0 → c • x ∈ C.w715738 := fun x hx c hc =>
    (((w686387 N n C.toCone).2.2 x hx).1 c hc).1
  have hUs : ∀ x ∈ C.w715738, ∀ c : ℂ, c ≠ 0 → x ∈ U → c • x ∈ U := by
    intro x hx c hc hxU
    refine ⟨fun hcx => ?_, (w975485 w686387 C ⟨hx, hxU.2⟩ hc).2⟩
    have h1 := hBA (c • x) (w557215 x hx c hc)
    rw [hAs, hBs, hBA x hx] at h1
    have h2 : MvPolynomial.eval (c • x) h = 0 := hcx
    rw [h2, zero_smul, smul_smul] at h1
    exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hc)) hxU.1) hx.1 h1
  have hyU : y ∈ U := ⟨hhy, hy.2⟩
  obtain ⟨ρ₁, w784983, w210544⟩ := w887425 w686387 hy.1 (Q := fun x => x ∉ U) hU.isClosed_compl
    (fun x hx c hc hQ hxU => hQ (hUs x hx c hc hxU))
    (fun c hc hQ => hQ (hUs y hy.1 c hc hyU))
  have hny : 0 < w142498 y := w736067 hy.1.1
  set ρ := min ρ₁ (w142498 y / 4) with w782590
  have w401770 : 0 < ρ := lt_min w784983 (by positivity)
  have w054873 : ∀ x ∈ C.w715738, 0 ≤ w599225 ρ y x → x ∈ U := fun x hx hw =>
    not_not.1 (w210544 x hx (hw.trans (w585106 (min_le_left _ _) y x)))
  have hinj : ∀ x ∈ C.w715738, x ∈ U → ∀ c : ℂ, A x = c • A y → ∃ μ : ℂ, μ ≠ 0 ∧ x = μ • y := by
    intro x hx hxU c hc
    have h1 := hBA x hx
    rw [hc, hBs, hBA y hy.1, smul_smul] at h1
    refine ⟨(MvPolynomial.eval x h)⁻¹ * (c ^ e * MvPolynomial.eval y h), ?_, ?_⟩
    · rintro h0
      apply hx.1
      have h3 : c ^ e * MvPolynomial.eval y h = 0 :=
        (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hxU.1)
      have h2 : MvPolynomial.eval x h • x = 0 := by
        rw [← h1, h3, zero_smul]
      exact (smul_eq_zero.1 h2).resolve_left hxU.1
    · rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ hxU.1, one_smul]
  obtain ⟨δ, hδ, w191601⟩ := w253811 w686387 w961691 w048444 w057948 hAs hU w001722 hy.1 hyU w913813 w401770 w054873 hinj
  obtain ⟨ε, hε0, w316566, w223052⟩ := w078536 (half_pos hδ)
  obtain ⟨K, hK⟩ := w193695 hG hy.1.1 (min_le_right _ _)
  refine ⟨K / (ε / 2) ^ 2, ?_⟩
  have hwy : 0 < w599225 ρ y y := by
    have h1 := w567518 ρ y 1
    rw [one_smul, norm_one] at h1
    rw [h1]
    positivity
  have w039659 : ∀ᶠ x in 𝓝 y, 0 < w599225 ρ y x :=
    (w376577 ρ y).continuousAt.eventually (lt_mem_nhds hwy)
  have w699822 := w959881 w686387 w961691 w057948 hAs hU w001722 hy.1 hyU (half_pos hδ)
  rw [eventually_nhdsWithin_iff] at w699822
  filter_upwards [w039659, w699822] with x hx1 hx2
  intro X hX w966046
  have w289992 : x ∈ C.w715738 := w966046 ▸ (hX.2 0 (mem_ball_self one_pos)).1
  set F : ℂ → v506607 M := fun z => A (X z) with w517647
  have hF : DifferentiableOn ℂ F (ball 0 1) := w057948.comp_differentiableOn hX.1
  have w875129 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S := fun z hz => w883989 _ (hX.2 z hz)
  have w656899 : ∀ z ∈ ball (0 : ℂ) 1, ∃ E : ℂ → v506607 M, ContinuousAt E z ∧ E z ∈ S ∧
      ∀ᶠ ζ in 𝓝 z, ∀ i j, E ζ i * F ζ j = E ζ j * F ζ i := by
    intro z hz
    obtain ⟨a, haS, hrel⟩ := hloc (X z) (hX.2 z hz)
    have w437290 : Differentiable ℂ fun x : v506607 N => fun i => MvPolynomial.eval x (a i) :=
      differentiable_pi.2 fun i => w247572 (a i)
    refine ⟨fun ζ i => MvPolynomial.eval (X ζ) (a i),
      w437290.continuous.continuousAt.comp (hX.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)), haS, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
    intro i j
    simpa [F, A] using hrel (X ζ) (hX.2 ζ hζ).1 i j
  have w933724 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ U → F z ≠ 0 := fun z hz w453528 h0 =>
    hS0 (h0 ▸ w001722 (X z) ⟨(hX.2 z hz).1, w453528⟩)
  have hxU : x ∈ U := w054873 x w289992 hx1.le
  have hF0 : F 0 ≠ 0 := w933724 0 (mem_ball_self one_pos) (w966046 ▸ hxU)
  obtain ⟨G, w779249, w707638, w927910⟩ := w806269 hS0 w961691 hF w875129 w656899 hF0 (r := 1 / 2) (by norm_num)
  have w714305 : ε / 2 < 1 / 2 := by linarith
  have w660186 : ∀ z ∈ ball (0 : ℂ) (ε / 2), 0 < w599225 ρ y (X z) := by
    intro z hz
    by_contra hle'
    have hle := not_lt.1 hle'
    have w922698 : ∀ t ∈ Icc (0 : ℝ) 1, ((t : ℂ) • z) ∈ ball (0 : ℂ) (ε / 2) := by
      intro t ht
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
        _ < ε / 2 := by rw [one_mul]; exact hz
    have hsub : ball (0 : ℂ) (ε / 2) ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hcont : ContinuousOn (fun t : ℝ => w599225 ρ y (X ((t : ℂ) • z))) (Icc 0 1) := by
      refine (w376577 ρ y).comp_continuousOn ?_
      refine (hX.1.continuousOn.mono hsub).comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) • z).continuousOn
        (fun t ht => w922698 t ht)
    have w234761 : (0 : ℝ) ∈ Icc (w599225 ρ y (X (((1 : ℝ) : ℂ) • z))) (w599225 ρ y (X (((0 : ℝ) : ℂ) • z))) := by
      refine ⟨by simpa using hle, ?_⟩
      simpa [w966046] using hx1.le
    obtain ⟨t, ht, hwt⟩ := intermediate_value_Icc' zero_le_one hcont w234761
    set w : ℂ := (t : ℂ) • z with w381514
    have hw : w ∈ ball (0 : ℂ) (ε / 2) := w922698 t ht
    have hw1 : w ∈ ball (0 : ℂ) 1 := hsub hw
    have w482601 : X w ∈ C.w715738 := (hX.2 w hw1).1
    have w616946 : X w ∈ U := w054873 _ w482601 (le_of_eq hwt.symm)
    obtain ⟨w364621, w351557, w089497⟩ := w927910 w (ball_subset_ball w714305.le hw) (w933724 w hw1 w616946)
    obtain ⟨c0, hc0, w736210⟩ := w927910 0 (mem_ball_self (by norm_num)) hF0
    obtain ⟨L₁, hL₁, hch₁⟩ := (hx2 w289992 c0 hc0).1
    have w428092 : ∀ z' ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * z' ∈ ball (0 : ℂ) (1 / 2) := by
      intro z' hz'
      rw [mem_ball_zero_iff] at hz' ⊢
      rw [norm_mul]
      norm_num
      linarith
    have hD : DifferentiableOn ℂ (fun z' => G ((1 / 2 : ℂ) * z')) (ball 0 1) :=
      w779249.comp (by fun_prop) w428092
    have w868476 : ∀ z' ∈ ball (0 : ℂ) 1, G ((1 / 2 : ℂ) * z') ∈ S := fun z' hz' => w707638 _ (w428092 z' hz')
    have w503105 : ‖(2 : ℂ) * w‖ < ε := by
      rw [mem_ball_zero_iff] at hw
      rw [norm_mul]
      norm_num
      linarith
    have hch₂ := w123481 (fun z' => G ((1 / 2 : ℂ) * z')) hD w868476 (a := 2 * w) (c := 1)
      (w503105.trans w316566) one_ne_zero
    have hD0 : G ((1 / 2 : ℂ) * 0) = c0 • A x := by
      rw [mul_zero, w736210]
      simp [F, w966046]
    have w838079 : (1 : ℂ) • G ((1 / 2 : ℂ) * (2 * w)) = w364621 • A (X w) := by
      rw [one_smul, show (1 / 2 : ℂ) * (2 * w) = w by ring, w089497]
    rw [hD0, w838079] at hch₂
    have hch := w625577 hch₁ hch₂
    have w800715 := w191601 (X w) w482601 hwt w364621 w351557 _ hch
    have w463900 := w223052 ‖(2 : ℂ) * w‖ (norm_nonneg _) w503105
    linarith
  have hXs : DifferentiableOn ℂ X (ball 0 (ε / 2)) := hX.1.mono (ball_subset_ball (by linarith))
  have := hK X (ε / 2) (by positivity) hXs w660186
  rwa [w966046] at this

end w439130.w772194.v795747
