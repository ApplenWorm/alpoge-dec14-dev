import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w285516

open Set Filter Topology Metric
open scoped ContDiff ComplexConjugate
open w772194 (v506607 w142498 w292380)

theorem v900797 {M c ε u K : ℝ} (hM : 0 < M) (hc : 0 < c) (hε : 0 < ε) (hu0 : 0 ≤ u)
    (hK : M ^ 3 / (c * ε ^ 2) ≤ K) : M * u ≤ c * K * u ^ 3 + ε := by
  have hK' : M ^ 3 / ε ^ 2 ≤ c * K := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hK
    nlinarith
  have hu3 : 0 ≤ u ^ 3 := by positivity
  by_cases h : M * u ≤ ε
  · have : 0 ≤ c * K * u ^ 3 := le_trans (mul_nonneg (by positivity) hu3)
      (mul_le_mul_of_nonneg_right hK' hu3)
    linarith
  · replace h := not_le.mp h
    have h2 : ε ^ 2 ≤ (M * u) ^ 2 := by nlinarith
    have h3 : M * u ≤ M ^ 3 / ε ^ 2 * u ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : M * u * ε ^ 2 ≤ M * u * (M * u) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith [this]
    have h4 : M ^ 3 / ε ^ 2 * u ^ 3 ≤ c * K * u ^ 3 := mul_le_mul_of_nonneg_right hK' hu3
    linarith

theorem w721812 (w537204 : w032377) {n : ℕ} (θ τ : v506607 n → ℝ) (y v : v506607 n) (P : ℝ)
    (hθ : ContDiffAt ℝ 2 θ y) (hτ : ContDiffAt ℝ 2 τ y) (w965683 : 0 ≤ θ y) (w663229 : θ y ≤ 1)
    (hP : 1 ≤ P) (w551961 : 0 ≤ τ y) (w493388 : τ y ≤ P)
    (w373346 : ‖fderiv ℝ θ y‖ ≤ P) (w624645 : ‖fderiv ℝ (fderiv ℝ θ) y‖ ≤ P)
    (w142746 : ‖fderiv ℝ τ y‖ ≤ P) (w501310 : ‖fderiv ℝ (fderiv ℝ τ) y‖ ≤ P) :
    w292380 (fun z => θ z ^ 3 * τ z) y v ≤ 16 * P ^ 3 * θ y * w142498 v := by
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => t ^ 3) (θ y) :=
    (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => t ^ 3)).contDiffAt
  have w110546 : deriv (fun t : ℝ => t ^ 3) = fun t => 3 * t ^ 2 := by
    funext t; simp
  have w469865 : deriv (deriv (fun t : ℝ => t ^ 3)) (θ y) = 6 * θ y := by
    rw [w110546]; simp; ring
  have w311785 : ContDiffAt ℝ 2 (fun z => θ z ^ 3) y := hθ.pow 3
  have w728137 := (w537204.second.w074797 n (fun z => θ z ^ 3) τ 0 y v w311785 hτ).2.2.2.2
  have w570746 : w292380 (fun z => θ z ^ 3) y v =
      3 * θ y ^ 2 * w292380 θ y v + 6 * θ y * ‖w302613 θ y v‖ ^ 2 := by
    have := w537204.w292380.2.2.1 (v506607 n) (fun t : ℝ => t ^ 3) θ y v hθ hχ
    rw [w469865, w110546] at this
    exact this
  have hr : w302613 (fun z => θ z ^ 3) y v = ((3 * θ y ^ 2 : ℝ) : ℂ) * w302613 θ y v := by
    have := w537204.first.real n (fun t : ℝ => t ^ 3) θ y v (hθ.differentiableAt (by simp))
      (hχ.differentiableAt (by simp))
    rw [w110546] at this
    exact this
  rw [w570746, hr] at w728137
  rw [w728137]
  have w424394 := (w537204.second.w048799 n θ θ y v).1
  have w180936 := (w537204.second.w048799 n τ τ y v).1
  have w939329 := (w537204.first.bound n θ y v v).1
  have w065057 := (w537204.first.bound n τ y v v).1
  have hN := (w537204.first.bound n θ y v v).2.2.1
  have w795422 : (((3 * θ y ^ 2 : ℝ) : ℂ) * w302613 θ y v * conj (w302613 τ y v)).re ≤
      3 * θ y ^ 2 * (‖w302613 θ y v‖ * ‖w302613 τ y v‖) := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    ring
  set a := θ y
  set T := τ y
  set s := ‖v‖
  set X := ‖w302613 θ y v‖
  set Y := ‖w302613 τ y v‖
  have hs : 0 ≤ s := norm_nonneg _
  have w966046 : 0 ≤ X := norm_nonneg _
  have w597482 : 0 ≤ Y := norm_nonneg _
  clear_value a T s X Y
  have hP0 : 0 ≤ P := by linarith
  have w940141 : X ≤ P * s := w939329.trans (mul_le_mul_of_nonneg_right w373346 hs)
  have w498202 : Y ≤ P * s := w065057.trans (mul_le_mul_of_nonneg_right w142746 hs)
  have w270254 : |w292380 θ y v| ≤ P * s ^ 2 := w424394.trans (mul_le_mul_of_nonneg_right w624645 (by positivity))
  have w751333 : |w292380 τ y v| ≤ P * s ^ 2 := w180936.trans (mul_le_mul_of_nonneg_right w501310 (by positivity))
  have w773225 : a ^ 3 ≤ a := by nlinarith [mul_nonneg w965683 w965683]
  have w158765 : a ^ 2 ≤ a := by nlinarith
  have hPs : 0 ≤ P * s ^ 2 := by positivity
  have t1 : a ^ 3 * w292380 τ y v ≤ a * (P * s ^ 2) :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans w751333) (by positivity)).trans
      (mul_le_mul_of_nonneg_right w773225 hPs)
  have w420806 : w292380 θ y v * T ≤ P * s ^ 2 * P :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans w270254) w551961).trans
      (mul_le_mul_of_nonneg_left w493388 hPs)
  have t2 : 3 * a ^ 2 * w292380 θ y v * T ≤ a * (3 * P ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left w420806 (by positivity : (0 : ℝ) ≤ 3 * a ^ 2)
    have h' : 3 * a ^ 2 * (P * s ^ 2 * P) ≤ 3 * a * (P * s ^ 2 * P) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 3 * a ^ 2 * w292380 θ y v * T = 3 * a ^ 2 * (w292380 θ y v * T) := by ring
      _ ≤ 3 * a ^ 2 * (P * s ^ 2 * P) := h
      _ ≤ 3 * a * (P * s ^ 2 * P) := h'
      _ = a * (3 * P ^ 2 * s ^ 2) := by ring
  have hX2 : X ^ 2 ≤ (P * s) ^ 2 := pow_le_pow_left₀ w966046 w940141 2
  have w823203 : 6 * a * X ^ 2 * T ≤ a * (6 * P ^ 3 * s ^ 2) := by
    have h := mul_le_mul hX2 w493388 w551961 (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 6 * a)
    calc 6 * a * X ^ 2 * T = 6 * a * (X ^ 2 * T) := by ring
      _ ≤ 6 * a * ((P * s) ^ 2 * P) := h'
      _ = a * (6 * P ^ 3 * s ^ 2) := by ring
  have hXY : X * Y ≤ (P * s) * (P * s) := mul_le_mul w940141 w498202 w597482 (by positivity)
  have w748634 : 2 * (3 * a ^ 2 * (X * Y)) ≤ a * (6 * P ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hXY (by positivity : (0 : ℝ) ≤ 6 * a ^ 2)
    have h' : 6 * a ^ 2 * ((P * s) * (P * s)) ≤ 6 * a * ((P * s) * (P * s)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 2 * (3 * a ^ 2 * (X * Y)) = 6 * a ^ 2 * (X * Y) := by ring
      _ ≤ 6 * a ^ 2 * ((P * s) * (P * s)) := h
      _ ≤ 6 * a * ((P * s) * (P * s)) := h'
      _ = a * (6 * P ^ 2 * s ^ 2) := by ring
  have hsum : a ^ 3 * w292380 τ y v + (3 * a ^ 2 * w292380 θ y v + 6 * a * X ^ 2) * T +
      2 * (((3 * a ^ 2 : ℝ) : ℂ) * w302613 θ y v * conj (w302613 τ y v)).re ≤
      a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) := by
    have w354342 : a ^ 3 * w292380 τ y v + (3 * a ^ 2 * w292380 θ y v + 6 * a * X ^ 2) * T +
        2 * (((3 * a ^ 2 : ℝ) : ℂ) * w302613 θ y v * conj (w302613 τ y v)).re =
        a ^ 3 * w292380 τ y v + 3 * a ^ 2 * w292380 θ y v * T + 6 * a * X ^ 2 * T +
        2 * (((3 * a ^ 2 : ℝ) : ℂ) * w302613 θ y v * conj (w302613 τ y v)).re := by ring
    have w347995 : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) = a * (P * s ^ 2) +
        a * (3 * P ^ 2 * s ^ 2) + a * (6 * P ^ 3 * s ^ 2) + a * (6 * P ^ 2 * s ^ 2) := by ring
    rw [w354342, w347995]
    linarith [t1, t2, w823203, w748634, w795422]
  have hP2 : P ^ 2 ≤ P ^ 3 := by nlinarith
  have hP1 : P ≤ P ^ 3 := by nlinarith
  have hfin : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ 16 * P ^ 3 * a * w142498 v := by
    have h1 : P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2 ≤ 16 * P ^ 3 := by linarith
    have h2 : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ a * s ^ 2 * (16 * P ^ 3) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : a * s ^ 2 * (16 * P ^ 3) ≤ a * w142498 v * (16 * P ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN w965683) (by positivity)
    calc a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ a * s ^ 2 * (16 * P ^ 3) := h2
      _ ≤ a * w142498 v * (16 * P ^ 3) := h3
      _ = 16 * P ^ 3 * a * w142498 v := by ring
  have : a ^ 3 * w292380 τ y v + (3 * a ^ 2 * w292380 θ y v + 6 * a * X ^ 2) * T +
      2 * (((3 * a ^ 2 : ℝ) : ℂ) * w302613 θ y v * conj (w302613 τ y v)).re ≤ 16 * P ^ 3 * a * w142498 v :=
    hsum.trans hfin
  exact this

theorem v044035 : w014977 := by
  intro w537204 w920889 n B Q τ hB hQ w290141 hτ hpos
  obtain ⟨G, w269957, hG, w180066, w568790, w297803, hκs, w843604, w427857, w650702⟩ := w920889 n B Q hB hQ w290141
  have w020163 : IsOpen B := hB.1
  obtain ⟨δ, hδ, w887109⟩ := w568790.exists_cthickening_subset_open w020163 w297803
  obtain ⟨θ, hθs, w262054, w136409, w663229⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (Metric.isOpen_thickening (δ := δ / 2) (E := closure G)) isClosed_closure
    (Metric.self_subset_thickening (half_pos hδ) _)
  set W := Metric.thickening δ (closure G) with w591657
  have w812566 : tsupport θ ⊆ W := by
    rw [tsupport, w136409]
    exact (Metric.closure_thickening_subset_cthickening _ _).trans
      (Metric.cthickening_subset_thickening' hδ (by linarith) _)
  have w292249 : IsCompact (closure W) :=
    (w568790.cthickening (r := δ)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening _ _)
  have w173605 : closure W ⊆ B := (Metric.closure_thickening_subset_cthickening _ _).trans w887109
  have w006759 : W ⊆ B := subset_closure.trans w173605
  have w325820 : G ⊆ W := subset_closure.trans (Metric.self_subset_thickening hδ _)
  have w637004 : ∀ y, 0 ≤ θ y ∧ θ y ≤ 1 := fun y => w262054 ⟨y, rfl⟩
  have w301232 : ∀ y, y ∉ B → θ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (w006759 (w812566 h)))
  set τ' : v506607 n → ℝ := fun z => θ z ^ 3 * τ z with w119154
  have w336762 : tsupport τ' ⊆ W := by
    refine (tsupport_mul_subset_left).trans (Set.Subset.trans ?_ w812566)
    refine closure_mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp [h0]
  have w989070 : ContDiff ℝ ∞ τ' := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ B
    · exact (hθs.contDiffAt.pow 3).mul (hτ.contDiffAt (w020163.mem_nhds hy))
    · have hy' : y ∉ tsupport τ' := fun h => hy (w006759 (w336762 h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy')
  have w103906 : ∀ y, 0 ≤ τ' y := by
    intro y
    by_cases hy : y ∈ B
    · exact mul_nonneg (pow_nonneg (w637004 y).1 3) (hpos y hy).le
    · simp [τ', w301232 y hy]
  have w423864 : w670651 W τ' :=
    ⟨w989070, w292249.of_isClosed_subset (isClosed_tsupport _) (w336762.trans subset_closure),
      w336762, w103906⟩
  have w214820 : EqOn τ' τ G := by
    intro y hy
    have : θ y = 1 := (w663229 y).mp (subset_closure hy)
    simp [τ', this]
  have w341318 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have w841570 : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  obtain ⟨C1, w821773⟩ := w292249.exists_bound_of_continuousOn
    ((hτ.continuousOn_fderiv_of_isOpen w020163 w341318).mono w173605)
  obtain ⟨w171972, w221389⟩ := w292249.exists_bound_of_continuousOn
    (((hτ.fderiv_of_isOpen w020163 w841570).continuousOn_fderiv_of_isOpen w020163 le_rfl).mono w173605)
  obtain ⟨w534748, w234689⟩ := w292249.exists_bound_of_continuousOn (hτ.continuousOn.mono w173605)
  obtain ⟨w790561, w726338⟩ := w292249.exists_bound_of_continuousOn
    (hθs.continuous_fderiv (by simp)).continuousOn
  obtain ⟨w998768, w522864⟩ := w292249.exists_bound_of_continuousOn
    ((hθs.fderiv_right w841570).continuous_fderiv (by simp)).continuousOn
  obtain ⟨w930921, w312752⟩ := w292249.exists_bound_of_continuousOn
    ((hτ.continuousOn.mono w173605).inv₀ fun y hy => (hpos y (w173605 hy)).ne')
  set P : ℝ := |C1| + |w171972| + |w534748| + |w790561| + |w998768| + 1 with w799076
  have hPs := abs_nonneg C1; have := abs_nonneg w171972; have := abs_nonneg w534748
  have := abs_nonneg w790561; have := abs_nonneg w998768
  have hP1 : 1 ≤ P := by linarith
  clear_value P
  set D : ℝ := |w930921| + 1 with w134855
  have hD : 0 < D := by positivity
  clear_value D
  have w242877 : ∀ y ∈ closure W, D⁻¹ ≤ τ y := by
    intro y hy
    have w911673 := w312752 y hy
    have w722735 := hpos y (w173605 hy)
    rw [Pi.inv_apply, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr w722735)] at w911673
    exact (inv_le_comm₀ w722735 hD).mp (w911673.trans (by linarith [le_abs_self w930921]))
  refine ⟨G, W, τ', hG, Metric.isOpen_thickening, w180066, w325820, w292249, w173605, w423864, w214820, ?_⟩
  intro ε hε
  set M : ℝ := 16 * P ^ 3 with w357003
  have hM : 0 < M := by positivity
  clear_value M
  set K : ℝ := M ^ 3 / (D⁻¹ * ε ^ 2) + |Real.log ε| with w423438
  have hK0 : 0 ≤ K := by positivity
  have w938125 : |Real.log ε| ≤ K := by
    have : 0 ≤ M ^ 3 / (D⁻¹ * ε ^ 2) := by positivity
    linarith
  have hKM : M ^ 3 / (D⁻¹ * ε ^ 2) ≤ K := by
    have := abs_nonneg (Real.log ε)
    linarith
  clear_value K
  have w722164 : ∀ y ∈ B, ContDiffAt ℝ 2 w269957 y := fun y hy =>
    (hκs.contDiffAt (w020163.mem_nhds hy)).of_le (by simp)
  have w025334 : ∀ y ∈ B, ∀ v, w292380 (fun z => K * w269957 z) y v = K * w292380 w269957 y v := fun y hy v =>
    (w537204.second.w074797 n w269957 w269957 K y v (w722164 y hy) (w722164 y hy)).2.2.1
  refine ⟨fun z => K * w269957 z, contDiffOn_const.mul hκs, fun y hy => by simp [w843604 y hy],
    fun y hy => ⟨mul_nonneg hK0 (w427857 y hy).1, fun v => ?_⟩, fun y hy => ⟨?_, fun v => ?_⟩⟩
  · rw [w025334 y hy v]; exact mul_nonneg hK0 ((w427857 y hy).2 v)
  · have w310462 : y ∈ B \ G := ⟨w006759 hy.1, hy.2⟩
    have h1 := (w650702 y w310462).1
    have : -(K * w269957 y) ≤ Real.log ε := by
      have : K * 1 ≤ K * w269957 y := mul_le_mul_of_nonneg_left h1 hK0
      have : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
      linarith
    calc Real.exp (-(K * w269957 y)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr this
      _ = ε := Real.exp_log hε
  · have w310462 : y ∈ B := w006759 hy.1
    have w072924 : y ∈ closure W := subset_closure hy.1
    have w103763 : ContDiffAt ℝ 2 θ y := hθs.contDiffAt.of_le (by simp)
    have w292796 : ContDiffAt ℝ 2 τ y :=
      (hτ.contDiffAt (w020163.mem_nhds w310462)).of_le (by simp)
    have hT := w234689 y w072924
    rw [Real.norm_eq_abs] at hT
    have hbound := w721812 w537204 θ τ y v P w103763 w292796 (w637004 y).1 (w637004 y).2 hP1
      (hpos y w310462).le (by linarith [le_abs_self (τ y), le_abs_self w534748])
      (by linarith [w726338 y w072924, le_abs_self w790561]) (by linarith [w522864 y w072924, le_abs_self w998768])
      (by linarith [w821773 y w072924, le_abs_self C1]) (by linarith [w221389 y w072924, le_abs_self w171972])
    have hN : 0 ≤ w142498 v := le_trans (sq_nonneg _) (w537204.first.bound n θ y v v).2.2.1
    have w890153 := v900797 (u := θ y) (K := K) hM (inv_pos.mpr hD) hε (w637004 y).1
      hKM
    have hlv := (w650702 y ⟨w310462, hy.2⟩).2 v
    rw [w025334 y w310462 v]
    have e1 : D⁻¹ * K * θ y ^ 3 * w142498 v ≤ τ' y * (K * w292380 w269957 y v) := by
      have h := mul_le_mul (w242877 y w072924) hlv hN (hpos y w310462).le
      have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hK0 (pow_nonneg (w637004 y).1 3))
      simp only [τ']
      nlinarith [h']
    have e2 := mul_le_mul_of_nonneg_right w890153 hN
    have : w292380 τ' y v ≤ M * θ y * w142498 v := by
      simpa [w357003] using hbound
    nlinarith [e1, e2, this]

end w285516

theorem w285516 : w014977 := w285516.v044035

end w439130.w705092.v651840
