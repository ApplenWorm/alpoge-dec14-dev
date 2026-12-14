import Mathlib
import P.M88794

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

section w299683

variable {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
  {S : Set (w052118 g d e)} {Γ : Subgroup (w467740 g)} {g' : ℕ}

private def w171849 (X : w949109 S Γ g') (φ : w541248 g' → ℝ) (w : d → ℂ) : Set ℝ :=
  {x | ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = x}

private def w522955 (X : w949109 S Γ g') (φ : w541248 g' → ℝ) (w : d → ℂ) : ℝ :=
  sSup (w171849 X φ w)

omit [Fintype d] [Fintype e] in
private theorem w385900 (X : w949109 S Γ g') {φ : w541248 g' → ℝ}
    (hφ : ∀ γ : Γ, ∀ v ∈ w624951 g', φ (w177209 (X.π γ) v) = φ v)
    {γ : w467740 g} (hγ : γ ∈ Γ) {p : w052118 g d e} (hp : p ∈ S) :
    φ (X.pr (w177209 γ p.2.1)) = φ (X.pr p.2.1) := by
  have h1 : X.pr (w177209 γ p.2.1) = w177209 (X.π ⟨γ, hγ⟩) (X.pr p.2.1) := X.w163620 ⟨γ, hγ⟩ p hp
  rw [h1]
  exact hφ _ _ (X.w464246 p hp).2

private theorem w935089 (hS : w925139 h S Γ) (X : w949109 S Γ g') {φ : w541248 g' → ℝ}
    (hφ : ∀ γ : Γ, ∀ v ∈ w624951 g', φ (w177209 (X.π γ) v) = φ v)
    {w579066 : d → ℂ} (hw0 : MvPolynomial.eval w579066 h ≠ 0) :
    ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → v996760 g e), 𝓑.Finite ∧
      (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (ball w579066 r) ∧ ∀ w ∈ ball w579066 r, (w, σ w) ∈ S) ∧
      ∀ w ∈ ball w579066 r, w171849 X φ w = (fun σ => φ (X.pr (σ w).1)) '' 𝓑 := by
  obtain ⟨r, hr, 𝓑, hfin, hB, hcov⟩ := hS.loc w579066 hw0
  refine ⟨r, hr, 𝓑, hfin, hB, fun w hw => ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, σ, hσ, hq'⟩ := hcov (w, q) hq hw
    refine ⟨σ, hσ, ?_⟩
    have hq'' : q = w468274 γ (σ w) := hq'
    rw [hq'']
    exact (w385900 X hφ hγ (p := (w, σ w)) ((hB σ hσ).2 w hw)).symm
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ w, (hB σ hσ).2 w hw, rfl⟩

private theorem w705877 (w258432 : w106873) (hS : w925139 h S Γ) (w713276 : S.Nonempty) (X : w949109 S Γ g')
    {φ : w541248 g' → ℝ} (hφ : ∀ γ : Γ, ∀ v ∈ w624951 g', φ (w177209 (X.π γ) v) = φ v)
    {w : d → ℂ} (hw : MvPolynomial.eval w h ≠ 0) :
    w522955 X φ w ∈ w171849 X φ w ∧ ∀ x ∈ w171849 X φ w, x ≤ w522955 X φ w := by
  obtain ⟨r, hr, 𝓑, hfin, -, w107972⟩ := w935089 hS X hφ hw
  have w249954 : (w171849 X φ w).Finite := by
    rw [w107972 w (mem_ball_self hr)]
    exact hfin.image _
  obtain ⟨q, hq⟩ := w258432 g d e h S Γ hS w713276 w hw
  have w441097 : (w171849 X φ w).Nonempty := ⟨_, q, hq, rfl⟩
  exact ⟨w441097.csSup_mem w249954, fun x hx => le_csSup w249954.bddAbove hx⟩

omit [Fintype d] in
private theorem w367418 {w : d → ℂ} (w' : d → ℂ) (hw : MvPolynomial.eval w h ≠ 0) :
    ∃ Z : Finset ℂ, ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0 := by
  classical
  have key : ∀ (t : ℂ) (p : MvPolynomial d ℂ),
      (MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (w' i - w i))
        p).eval t = MvPolynomial.eval (w + t • (w' - w)) p := by
    intro t p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp_all
    | mul_X p i hp => simp_all
  obtain ⟨P, w799076⟩ : ∃ P : Polynomial ℂ, P =
      MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (w' i - w i)) h :=
    ⟨_, rfl⟩
  have hP0 : P ≠ 0 := by
    intro hP
    have h0 : P.eval 0 = MvPolynomial.eval w h := by
      rw [w799076, key, zero_smul, add_zero]
    rw [hP, Polynomial.eval_zero] at h0
    exact hw h0.symm
  refine ⟨P.roots.toFinset, fun t => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, w799076, key]

private theorem w160521 (w258432 : w106873) (hS : w925139 h S Γ) (w713276 : S.Nonempty) (X : w949109 S Γ g')
    {φ : w541248 g' → ℝ} (w905566 : w969028 φ) (hφ : ∀ γ : Γ, ∀ v ∈ w624951 g', φ (w177209 (X.π γ) v) = φ v)
    (w w' : d → ℂ) {t0 : ℂ} (w846707 : MvPolynomial.eval (w + t0 • (w' - w)) h ≠ 0) :
    ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
      (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ w183201 f t ∧
        f t ≤ w522955 X φ (w + t • (w' - w))) ∧
      ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = w522955 X φ (w + t • (w' - w)) := by
  set v := w' - w with w573381
  obtain ⟨r', hr', 𝓑, hfin, hB, hV⟩ := w935089 hS X hφ w846707
  have hpos : (0 : ℝ) < ‖v‖ + 1 := by positivity
  have hball : ∀ t ∈ ball t0 (r' / (‖v‖ + 1)), w + t • v ∈ ball (w + t0 • v) r' := by
    intro t ht
    rw [mem_ball, dist_eq_norm] at ht ⊢
    rw [lt_div_iff₀ hpos] at ht
    have : w + t • v - (w + t0 • v) = (t - t0) • v := by rw [sub_smul]; abel
    rw [this, norm_smul]
    nlinarith [norm_nonneg (t - t0), norm_nonneg v]
  refine ⟨r' / (‖v‖ + 1), div_pos hr' hpos,
    (fun σ t => φ (X.pr (σ (w + t • v)).1)) '' 𝓑, hfin.image _, ?_, ?_⟩
  · rintro f ⟨σ, hσ, rfl⟩ t ht
    have w903681 : (w + t • v, σ (w + t • v)) ∈ S := (hB σ hσ).2 _ (hball t ht)
    have hpr := X.w464246 _ w903681
    have w706694 : AnalyticAt ℂ (fun s : ℂ => w + s • v) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have w634888 : AnalyticAt ℂ σ (w + t • v) := (hB σ hσ).1 _ (hball t ht)
    have hτ : AnalyticAt ℂ (fun s : ℂ => X.pr (σ (w + s • v)).1) t :=
      AnalyticAt.comp (g := X.pr) (f := fun s : ℂ => (σ (w + s • v)).1) hpr.1
        (AnalyticAt.comp (g := Prod.fst) (f := fun s : ℂ => σ (w + s • v)) analyticAt_fst
          (AnalyticAt.comp (g := σ) (f := fun s : ℂ => w + s • v) w634888 w706694))
    refine ⟨?_, w905566.sub _ t hτ hpr.2, ?_⟩
    · exact AnalyticAt.comp (g := φ) (f := fun s : ℂ => X.pr (σ (w + s • v)).1) (w905566.w464246 _ hpr.2)
        (hτ.restrictScalars (𝕜 := ℝ))
    · have hw : MvPolynomial.eval (w + t • v) h ≠ 0 := (hS.mem _ w903681).1
      exact (w705877 w258432 hS w713276 X hφ hw).2 _ ⟨_, w903681, rfl⟩
  · intro t ht
    have h0 := (w705877 w258432 hS w713276 X hφ w846707).1
    rw [hV _ (mem_ball_self hr')] at h0
    obtain ⟨w118748, w732630, -⟩ := h0
    have hw : MvPolynomial.eval (w + t • v) h ≠ 0 :=
      (hS.mem _ ((hB w118748 w732630).2 _ (hball t ht))).1
    have hm := (w705877 w258432 hS w713276 X hφ hw).1
    rw [hV _ (hball t ht)] at hm
    obtain ⟨σ, hσ, w789497⟩ := hm
    exact ⟨_, ⟨σ, hσ, rfl⟩, w789497⟩

private theorem w004600 (w617679 : w957915) (hS : w925139 h S Γ) (X : w949109 S Γ g') {φ : w541248 g' → ℝ}
    (w905566 : w969028 φ) (hφ : ∀ γ : Γ, ∀ v ∈ w624951 g', φ (w177209 (X.π γ) v) = φ v) (F : ℂ → d → ℂ)
    (hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ Real.exp (-(2 * Real.pi)) →
      ∀ x ∈ w171849 X φ (F z), x ≤ C + C * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) := by
  classical
  set f : ℂ → d → ℂ := fun u => F (cexp (2 * Real.pi * I * u)) with w388461
  have hnorm : ∀ u : ℂ, ‖cexp (2 * Real.pi * I * u)‖ = Real.exp (-(2 * Real.pi * u.im)) := by
    intro u
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have w660186 : ∀ u ∈ v017302, 0 < ‖cexp (2 * Real.pi * I * u)‖ ∧ ‖cexp (2 * Real.pi * I * u)‖ < 1 := by
    intro u hu
    have hu' : 0 < u.im := hu
    rw [hnorm]
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    have := Real.pi_pos
    nlinarith
  have hopen : IsOpen v017302 := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ f v017302 := by
    intro u hu
    obtain ⟨h0, h1⟩ := w660186 u hu
    have w354342 : DifferentiableAt ℂ (fun u : ℂ => cexp (2 * Real.pi * I * u)) u :=
      ((differentiableAt_id.const_mul (2 * Real.pi * I)).cexp)
    exact ((hF _ h0 h1).1.comp u w354342).differentiableWithinAt
  have w628694 : AnalyticOnNhd ℂ f v017302 := hdiff.analyticOnNhd hopen
  have hfne : ∀ u ∈ v017302, MvPolynomial.eval (f u) h ≠ 0 := fun u hu =>
    (hF _ (w660186 u hu).1 (w660186 u hu).2).2
  obtain ⟨C, hC⟩ := w617679 g d e h S Γ hS g' X φ w905566 hφ f w628694 hfne
  refine ⟨|C|, abs_nonneg C, fun z w333658 w922698 x hx => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hx
  have hpi := Real.pi_pos
  have hz : z ≠ 0 := norm_pos_iff.mp w333658
  have w463900 : Real.log ‖z‖ ≤ -(2 * Real.pi) := (Real.log_le_iff_le_exp w333658).mpr w922698
  set u : ℂ := ⟨Complex.arg z / (2 * Real.pi), -Real.log ‖z‖ / (2 * Real.pi)⟩ with hu
  have w219420 : cexp (2 * Real.pi * I * u) = z := by
    have : 2 * Real.pi * I * u = Complex.log z := by
      apply Complex.ext
      · simp [hu, Complex.mul_re, Complex.mul_im, Complex.log_re]
        field_simp
      · simp [hu, Complex.mul_re, Complex.mul_im, Complex.log_im]
        field_simp
    rw [this, Complex.exp_log hz]
  have hfu : f u = F z := by simp only [w388461, w219420]
  have w795422 : |u.re| ≤ 1 := by
    have ha := Complex.abs_arg_le_pi z
    simp only [hu]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_one (by positivity)]
    linarith
  have w588651 : 1 ≤ u.im := by
    simp only [hu]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hb := hC u w795422 w588651 q (by rw [hfu]; exact hq)
  have hl : 0 ≤ Real.log u.im := Real.log_nonneg w588651
  have hui : u.im = -Real.log ‖z‖ / (2 * Real.pi) := rfl
  rw [hui] at hb hl
  calc φ (X.pr q.1) ≤ C + C * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) := hb
    _ ≤ |C| + |C| * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) :=
      add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) hl)

private theorem w316199 (C k : ℝ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∀ᶠ L in atTop, M ≤ L ∧ C + C * Real.log ((L + k) / (2 * Real.pi)) ≤ ε * L := by
  have hpi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hc : 0 < ε / (2 * (|C| + 1)) := by positivity
  have w463900 := Real.isLittleO_log_id_atTop.bound hc
  filter_upwards [w463900, eventually_ge_atTop M, eventually_ge_atTop (2 * |C| / ε),
    eventually_ge_atTop (|k| / (2 * Real.pi - 1)), eventually_ge_atTop (2 * Real.pi + |k|)]
    with L hL hM hC w578897 w053627
  refine ⟨hM, ?_⟩
  have hk := le_abs_self k
  have hk' := neg_abs_le k
  have w445726 : 0 < L := by linarith [abs_nonneg k]
  have hy1 : 1 ≤ (L + k) / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have w215903 : |k| ≤ L * (2 * Real.pi - 1) := (div_le_iff₀ (by linarith)).mp w578897
  have hyL : (L + k) / (2 * Real.pi) ≤ L := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have w308160 : 0 ≤ Real.log ((L + k) / (2 * Real.pi)) := Real.log_nonneg hy1
  have w717807 : Real.log ((L + k) / (2 * Real.pi)) ≤ Real.log L := Real.log_le_log (by linarith) hyL
  have hL' : Real.log L ≤ ε / (2 * (|C| + 1)) * L := by
    have := le_abs_self (Real.log L)
    simp only [Real.norm_eq_abs, id, abs_of_pos w445726] at hL
    linarith
  have hC' : 2 * |C| ≤ ε * L := by
    have := (div_le_iff₀ hε).mp hC; linarith
  have w762077 : |C| * (ε / (2 * (|C| + 1)) * L) ≤ ε * L / 2 := by
    have h1 : |C| / (|C| + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : |C| * (ε / (2 * (|C| + 1)) * L) = |C| / (|C| + 1) * (ε * L / 2) := by
      field_simp
    rw [h2]; exact mul_le_of_le_one_left (by positivity) h1
  calc C + C * Real.log ((L + k) / (2 * Real.pi))
      ≤ |C| + |C| * Real.log ((L + k) / (2 * Real.pi)) :=
        add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) w308160)
    _ ≤ |C| + |C| * (ε / (2 * (|C| + 1)) * L) := by
        gcongr; exact w717807.trans hL'
    _ ≤ ε * L := by linarith

private theorem w314050 (w258432 : w106873) (w617679 : w957915) (hS : w925139 h S Γ) (w713276 : S.Nonempty)
    (X : w949109 S Γ g') {φ : w541248 g' → ℝ} (w905566 : w969028 φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ w624951 g', φ (w177209 (X.π γ) v) = φ v) (w w' : d → ℂ) (Z : Finset ℂ)
    (w512847 : ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0) {a : ℂ} {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] a, w522955 X φ (w + t • (w' - w)) ≤ ε * -Real.log ‖t - a‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (Z.erase a).finite_toSet.isClosed.isOpen_compl a (by simp)
  have hoff : ∀ t : ℂ, t ≠ a → dist t a < r →
      MvPolynomial.eval (w + t • (w' - w)) h ≠ 0 := by
    intro t w630299 hdist h0
    have := hball (mem_ball.mpr hdist)
    exact this (by simpa [Finset.mem_erase, w630299] using (w512847 t).2 h0)
  set F : ℂ → d → ℂ := fun z => w + (a + (r : ℂ) * z) • (w' - w) with w517647
  have hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0 := by
    intro z w333658 w922698
    refine ⟨by fun_prop, hoff _ ?_ ?_⟩
    · intro he
      have : (r : ℂ) * z = 0 := by linear_combination he
      rcases mul_eq_zero.mp this with h1 | h1
      · exact hr.ne' (by exact_mod_cast h1)
      · exact w333658.ne' (by simp [h1])
    · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
      nlinarith
  obtain ⟨C, -, hC⟩ := w004600 w617679 hS X w905566 hφ F hF
  have hlim : Tendsto (fun t : ℂ => -Real.log ‖t - a‖) (𝓝[≠] a) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a))
  filter_upwards [hlim.eventually (w316199 C (Real.log r) hε (2 * Real.pi - Real.log r)),
    self_mem_nhdsWithin] with t ⟨hM, hbound⟩ w630299
  have w151823 : t - a ≠ 0 := sub_ne_zero.mpr w630299
  have hn : 0 < ‖t - a‖ := norm_pos_iff.mpr w151823
  set z : ℂ := (t - a) / (r : ℂ) with w080598
  have w045884 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have w164261 : F z = w + t • (w' - w) := by
    simp only [w517647, w080598]; congr 2; field_simp; ring
  have w815141 : ‖z‖ = ‖t - a‖ / r := by
    rw [w080598, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have w333658 : 0 < ‖z‖ := by rw [w815141]; positivity
  have w475613 : -Real.log ‖z‖ = -Real.log ‖t - a‖ + Real.log r := by
    rw [w815141, Real.log_div hn.ne' hr.ne']; ring
  have hzs : ‖z‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [← Real.log_le_iff_le_exp w333658]; linarith
  have w922698 : ‖z‖ < 1 := hzs.trans_lt (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have w281603 := (hF z w333658 w922698).2
  rw [w164261] at w281603
  have hmem := (w705877 w258432 hS w713276 X hφ w281603).1
  rw [← w164261] at hmem
  have := hC z w333658 hzs _ hmem
  rw [w164261, w475613] at this
  linarith

private theorem w412345 (w258432 : w106873) (w617679 : w957915) (hS : w925139 h S Γ) (w713276 : S.Nonempty)
    (X : w949109 S Γ g') {φ : w541248 g' → ℝ} (w905566 : w969028 φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ w624951 g', φ (w177209 (X.π γ) v) = φ v) (w w' : d → ℂ) (Z : Finset ℂ)
    (w512847 : ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Bornology.cobounded ℂ, w522955 X φ (w + t • (w' - w)) ≤ ε * Real.log ‖t‖ := by
  obtain ⟨R, hR, w751257⟩ := (Z.finite_toSet.isBounded).exists_pos_norm_lt
  have hoff : ∀ t : ℂ, R < ‖t‖ → MvPolynomial.eval (w + t • (w' - w)) h ≠ 0 := by
    intro t ht h0
    exact absurd (w751257 t ((w512847 t).2 h0)) (not_lt.mpr ht.le)
  set F : ℂ → d → ℂ := fun z => w + ((R : ℂ) / z) • (w' - w) with w517647
  have hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0 := by
    intro z w333658 w922698
    have hz : z ≠ 0 := norm_pos_iff.mp w333658
    refine ⟨?_, hoff _ ?_⟩
    · exact (((differentiableAt_const _).div differentiableAt_id hz).smul_const _).const_add _
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, lt_div_iff₀ w333658]
      nlinarith
  obtain ⟨C, -, hC⟩ := w004600 w617679 hS X w905566 hφ F hF
  have hlim : Tendsto (fun t : ℂ => Real.log ‖t‖) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop
  filter_upwards [hlim.eventually (w316199 C (-Real.log R) hε (2 * Real.pi + Real.log R)),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with t ⟨hM, hbound⟩ w038255
  have hn : 0 < ‖t‖ := by linarith
  have w846707 : t ≠ 0 := norm_pos_iff.mp hn
  set z : ℂ := (R : ℂ) / t with w080598
  have w911481 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have w164261 : F z = w + t • (w' - w) := by
    simp only [w517647, w080598]; congr 2; field_simp
  have w815141 : ‖z‖ = R / ‖t‖ := by
    rw [w080598, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have w333658 : 0 < ‖z‖ := by rw [w815141]; positivity
  have w475613 : -Real.log ‖z‖ = Real.log ‖t‖ + -Real.log R := by
    rw [w815141, Real.log_div hR.ne' hn.ne']; ring
  have hzs : ‖z‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [← Real.log_le_iff_le_exp w333658]; linarith
  have w922698 : ‖z‖ < 1 := hzs.trans_lt (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have w281603 := (hF z w333658 w922698).2
  rw [w164261] at w281603
  have hmem := (w705877 w258432 hS w713276 X hφ w281603).1
  rw [← w164261] at hmem
  have := hC z w333658 hzs _ hmem
  rw [w164261, w475613] at this
  linarith

private theorem w379386 (w258432 : w106873) (w475049 : v952115) (w617679 : w957915) (hS : w925139 h S Γ)
    (w713276 : S.Nonempty) (X : w949109 S Γ g') {φ : w541248 g' → ℝ} (w905566 : w969028 φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ w624951 g', φ (w177209 (X.π γ) v) = φ v) {w w' : d → ℂ}
    (hw : MvPolynomial.eval w h ≠ 0) (hw' : MvPolynomial.eval w' h ≠ 0) :
    w522955 X φ w = w522955 X φ w' := by
  obtain ⟨Z, w512847⟩ := w367418 w' hw
  have key := w475049 Z (fun t => w522955 X φ (w + t • (w' - w)))
    (fun t0 w846707 => w160521 w258432 hS w713276 X w905566 hφ w w' (mt (w512847 t0).2 w846707))
    (fun _ _ _ hε => w314050 w258432 w617679 hS w713276 X w905566 hφ w w' Z w512847 hε)
    (fun ε hε => w412345 w258432 w617679 hS w713276 X w905566 hφ w w' Z w512847 hε)
    0 (fun h0 => hw (by simpa using (w512847 0).1 h0)) 1 (fun h1 => hw' (by simpa using (w512847 1).1 h1))
  simpa using key

end w299683

theorem w307467 : w724658 := by
  intro w258432 w475049 w617679 g d e _ _ h S Γ hS w713276 g' X φ w905566 hφ
  by_cases hex : ∃ w579066, MvPolynomial.eval w579066 h ≠ 0
  · obtain ⟨w579066, hw0⟩ := hex
    refine ⟨w522955 X φ w579066, fun w hw => ?_⟩
    obtain ⟨⟨q, hq, hqv⟩, -⟩ := w705877 w258432 hS w713276 X hφ hw
    exact ⟨q, hq, hqv.trans (w379386 w258432 w475049 w617679 hS w713276 X w905566 hφ hw hw0)⟩
  · exact ⟨0, fun w hw => absurd ⟨w, hw⟩ hex⟩

end w810138.w468798
