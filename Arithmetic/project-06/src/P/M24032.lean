module

public import P.M37672
public import P.M53852

@[expose] public section

open w387988 w351061 UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open Function.Periodic ModularForm
open scoped MatrixGroups Classical Manifold

namespace w461327.B
noncomputable section

theorem w247101 {H : ℂ → ℂ} {z₀ : ℂ} (hH : AnalyticAt ℂ H z₀) (μ : ℕ) : ∀ (F : ℕ → ℂ → ℂ) (G : ℂ → ℂ),
    (∀ ν, F (ν + 1) =ᶠ[𝓝 z₀] fun z => H z * deriv (F ν) z) → AnalyticAt ℂ G z₀ →
    (F 0 =ᶠ[𝓝 z₀] fun z => (z - z₀) ^ μ * G z) →
    F μ z₀ = μ.factorial * (H z₀ ^ μ * G z₀) ∧ ∀ ν < μ, F ν z₀ = 0 := by
  induction μ with
  | zero => exact fun F G _ _ e => ⟨by simpa using e.self_of_nhds, by simp⟩
  | succ μ ih =>
    intro F G h hG e
    have hG' := hG.deriv
    obtain ⟨a, b⟩ := ih (fun ν => F (ν + 1)) (fun z => H z * ((μ + 1) * G z + (z - z₀) * deriv G z))
      (fun ν => h _) (by fun_prop) (by
        filter_upwards [h 0, e.deriv, hG.eventually_analyticAt] with z a b c
        rw [a, b, ((((hasDerivAt_id' z).sub_const z₀).fun_pow (μ + 1)).fun_mul
          c.differentiableAt.hasDerivAt).deriv]
        simp only [Nat.add_sub_cancel]
        push_cast; ring)
    refine ⟨by rw [a, Nat.factorial_succ]; push_cast; ring, ?_⟩
    rintro (_ | ν) l
    · simpa using e.self_of_nhds
    · exact b ν (by omega)

variable {p A : ℕ} {f : ℍ → ℂ} {τ : ℍ}

def w956954 (τ : ℍ) : ℂ := E₄ τ * E₆ τ * (discriminant τ)⁻¹
def w258098 (p : ℕ) (τ : ℍ) : ℂ := p * (2 * π * Complex.I)⁻¹ * w956954 τ
def w044916 (p : ℕ) (f : ℍ → ℂ) (τ : ℍ) : ℂ := w258098 p τ * deriv (fun z => f (ofComplex z)) τ
def w521249 (τ : ℍ) : ℂ := w949631 τ * (w949631 τ - 1728)
def w932599 {R : Type} [CommRing R] (c : ℕ → ℤ) (A : ℕ) (β : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), ((i : R) - A) * β i * c (n - i)

theorem w885751 (h : MDiff f) (τ : ℍ) : AnalyticAt ℂ (fun z => f (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.1 h).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

theorem w033930 (hp : 0 < p) : ∃ c : ℕ → ℤ, w935909 p p w956954 fun n => c n := by
  obtain ⟨a, ha⟩ := w567237 p hp
  obtain ⟨b, hb⟩ := w748881 p hp
  obtain ⟨d, -, hd⟩ := w131095 p hp
  have := (ha.mul hp hb).mul hp hd
  rw [← map_mul, ← map_mul] at this
  refine ⟨fun n => PowerSeries.coeff n (a * b * d), ?_, fun τ => by
    simpa only [PowerSeries.coeff_map, eq_intCast, zero_add, w956954] using this τ⟩
  have h4 := UpperHalfPlane.mdifferentiable_iff.1 E₄.holo'
  have w911673 := UpperHalfPlane.mdifferentiable_iff.1 E₆.holo'
  refine UpperHalfPlane.mdifferentiable_iff.2 ((h4.mul w911673).mul (DifferentiableOn.inv
    ((((h4.pow 3).sub (w911673.pow 2)).div_const 1728).congr fun z _ => ?_) fun z _ => discriminant_ne_zero _))
  exact discriminant_eq_E₄_cube_sub_E₆_sq _

theorem w750625 : MDiff w956954 := (w033930 one_pos).elim fun _ h => h.1

theorem w719520 (p : ℕ) (τ : ℍ) : w258098 p τ * deriv (fun z => w949631 (ofComplex z)) τ = -p * w521249 τ := by
  have := Complex.two_pi_I_ne_zero
  have := discriminant_ne_zero τ
  rw [(w103145 τ).deriv, w521249, w535463, w949631, w258098, w956954]
  generalize 2 * π * Complex.I = w at *
  field_simp

theorem w412198 (h : w521249 τ = 0) : w956954 τ = 0 := by
  have := discriminant_ne_zero τ
  rw [w521249, w535463, w949631] at h
  simpa [w956954, this] using h

theorem w377058 (hp : 0 < p) {b : ℕ → ℂ} (hb : w935909 p A f b) :
    w935909 p A (fun τ => p * (2 * π * Complex.I)⁻¹ * deriv (fun z => f (ofComplex z)) τ)
      fun k => ((k : ℂ) - A) * b k := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have p1 : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · refine UpperHalfPlane.mdifferentiable_iff.2 ((((UpperHalfPlane.mdifferentiable_iff.1 hb.1).deriv
      isOpen_upperHalfPlaneSet).const_mul (p * (2 * π * Complex.I)⁻¹)).congr fun z hz => ?_)
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz]
    rfl
  intro τ
  set F : ℂ → ℂ := fun z => f (ofComplex z) with hf
  have hq : ∀ (k : ℕ) (z : ℂ), HasDerivAt (fun w => qParam p w ^ k)
      (2 * π * Complex.I * k / p * qParam p z ^ k) z := fun k z => by
    have e : ∀ w : ℂ, qParam p w ^ k = Complex.exp (2 * π * Complex.I * k / p * w) := fun w => by
      rw [qParam, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp only [e]
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (2 * π * Complex.I * k / p)).cexp
  let τ' : ℍ := ⟨((τ.im / 2 : ℝ) : ℂ) * Complex.I, by simpa using τ.im_pos⟩
  have hτ' : (τ' : ℂ).im = τ.im / 2 := by simp [τ']
  have h1 := Complex.hasSum_deriv_of_summable_norm (F := fun k w => b k * qParam p w ^ k)
    (hb.2 τ').summable.norm
    (fun k w _ => ((hq k w).const_mul (b k)).differentiableAt.differentiableWithinAt)
    (isOpen_lt (continuous_const (y := τ.im / 2)) Complex.continuous_im)
    (fun k w hw => by
      simp only [norm_mul, norm_pow, norm_qParam, hτ']
      have hw' : τ.im / 2 < w.im := hw
      gcongr _ * Real.exp (?_ / _) ^ k
      nlinarith [Real.pi_pos]) (z := τ) (half_lt_self τ.im_pos)
  have w000881 : (fun w => ∑' k, b k * qParam p w ^ k) =ᶠ[𝓝 (τ : ℂ)] fun w => qParam p w ^ A * F w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simpa only [hf, ofComplex_apply_of_im_pos hz] using (hb.2 ⟨z, hz⟩).tsum_eq
  rw [w000881.deriv_eq, ((hq A τ).fun_mul (w885751 hb.1 τ).differentiableAt.hasDerivAt).deriv] at h1
  simp only [((hq _ (τ : ℂ)).const_mul _).deriv] at h1
  have hπ := Complex.two_pi_I_ne_zero
  generalize 2 * π * Complex.I = w at *
  convert (h1.mul_left (p * w⁻¹)).sub ((hb.2 τ).mul_left (A : ℂ)) using 1
  · funext k
    field_simp
  · simp only [← hf, ofComplex_apply]
    field_simp
    ring

theorem w795353 (hp : 0 < p) {c : ℕ → ℤ} (hc : w935909 p p w956954 fun n => c n) {b : ℕ → ℂ}
    (hb : w935909 p A f b) : w935909 p (A + p) (w044916 p f) (w932599 c A b) := by
  have : NeZero p := ⟨hp.ne'⟩
  have := (w377058 hp hb).mul hc
  rwa [show (_ * w956954 : ℍ → ℂ) = w044916 p f from funext fun τ => mul_right_comm _ _ _] at this

theorem w589868 (h : MDiff f) : MDiff (w044916 p f) := by
  refine UpperHalfPlane.mdifferentiable_iff.2 ((((UpperHalfPlane.mdifferentiable_iff.1 w750625).const_mul
    (p * (2 * π * Complex.I)⁻¹)).mul ((UpperHalfPlane.mdifferentiable_iff.1 h).deriv
      isOpen_upperHalfPlaneSet)).congr fun z hz => ?_)
  simp only [Function.comp_apply, Pi.mul_apply, w044916, w258098, ofComplex_apply_of_im_pos hz]
  rfl

theorem w750278 (h : MDiff f) (ν : ℕ) : MDiff ((w044916 p)^[ν] f) := by
  induction ν with
  | zero => exact h
  | succ ν ih => rw [Function.iterate_succ_apply']; exact w589868 ih

theorem w492813 (g : SL(2, ℤ)) (τ : ℍ) : ((g 1 0 : ℂ) * τ + g 1 1 ≠ 0 ∧
    ((g • τ : ℍ) : ℂ) = (g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1)) ∧ w891620 g.1 τ (g • τ) := by
  have e : ((g • τ : ℍ) : ℂ) = (g 0 0 * τ + g 0 1) / (g 1 0 * τ + g 1 1) := by
    simpa using coe_specialLinearGroup_apply g τ
  have d : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := fun z => (g • τ).ne_zero (by rw [e, z, div_zero])
  exact ⟨⟨d, e⟩, by simp, by rw [e, mul_div_cancel₀ _ d]⟩

theorem w301754 (g : SL(2, ℤ)) (τ : ℍ) : ∃ d : ℂ, ∀ f : ℍ → ℂ,
    DifferentiableAt ℂ (fun z => f (ofComplex z)) (g • τ : ℍ) →
    deriv (fun z => f (g • ofComplex z)) τ = deriv (fun z => f (ofComplex z)) (g • τ : ℍ) * d := by
  have a := (((hasDerivAt_id' (τ : ℂ)).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)).fun_div
    (((hasDerivAt_id' (τ : ℂ)).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)) (w492813 g τ).1.1
  refine ⟨_, fun f h => Eq.trans (EventuallyEq.deriv_eq ?_)
    (h.hasDerivAt.comp_of_eq (τ : ℂ) a (w492813 g τ).1.2).deriv⟩
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
  rw [ofComplex_apply_of_im_pos hz, ← ofComplex_apply (g • (⟨z, hz⟩ : ℍ)), (w492813 g _).1.2]
  rfl

theorem w214160 (g : SL(2, ℤ)) (τ : ℍ) : w521249 (g • τ) = w521249 τ := by simp only [w521249, w340991]

theorem w583388 (hp : 0 < p) (h : MDiff f) (g : SL(2, ℤ)) :
    w044916 p (fun τ => f (g • τ)) = fun τ => w044916 p f (g • τ) := by
  funext τ
  obtain ⟨d, hd⟩ := w301754 g τ
  have a := hd w949631 (w103145 _).differentiableAt
  simp only [w340991] at a
  have b := w719520 p τ
  have c := w719520 p (g • τ)
  rw [w044916, w044916, hd f (w885751 h _).differentiableAt, mul_left_comm, mul_comm]
  congr 1
  by_cases z : w521249 τ = 0
  · rw [w258098, w258098, w412198 z, w412198 ((w214160 g τ).trans z), mul_zero, zero_mul]
  · rw [w214160] at c
    refine mul_right_cancel₀ (right_ne_zero_of_mul (c ▸ mul_ne_zero (by simpa using hp.ne') z)) ?_
    rw [c, ← b, a]; ring

theorem w443817 (hp : 0 < p) (h : MDiff f) (g : SL(2, ℤ)) (ν : ℕ) :
    (w044916 p)^[ν] (fun τ => f (g • τ)) = fun τ => (w044916 p)^[ν] f (g • τ) := by
  induction ν with
  | zero => rfl
  | succ ν ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, w583388 hp (w750278 h ν)]

theorem w491079 {κ : Type} [Fintype κ] (c : κ → ℂ) {b : κ → ℍ → ℂ} (h : ∀ k, MDiff (b k)) (ν : ℕ) :
    (w044916 p)^[ν] (fun τ => ∑ k, c k * b k τ) = fun τ => ∑ k, c k * (w044916 p)^[ν] (b k) τ := by
  induction ν with
  | zero => rfl
  | succ ν ih =>
    funext τ
    simp only [Function.iterate_succ_apply', ih]
    rw [w044916, deriv_fun_sum fun k _ => (w885751 (w750278 (h k) ν) τ).differentiableAt.const_mul _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [deriv_const_mul_field, mul_left_comm, w044916]

theorem w800016 (c : ℂ) (h : MDiff f) (ν : ℕ) :
    (w044916 p)^[ν] (fun τ => c * f τ) = fun τ => c * (w044916 p)^[ν] f τ := by
  simpa using w491079 (p := p) (κ := Unit) (fun _ => c) (fun _ => h) ν

theorem w320401 (p : ℕ) (h : MDiff f) {μ : ℕ} (o : v121985 f τ = μ) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G τ ∧ G τ ≠ 0 ∧
    ((fun z => f (ofComplex z)) =ᶠ[𝓝 (τ : ℂ)] fun z => (z - τ) ^ μ * G z) ∧
    (w044916 p)^[μ] f τ = μ.factorial * (w258098 p τ ^ μ * G τ) ∧ ∀ ν < μ, (w044916 p)^[ν] f τ = 0 := by
  obtain ⟨G, a, b, c⟩ := (w885751 h τ).analyticOrderAt_eq_natCast.1 o
  refine ⟨G, a, b, c, ?_⟩
  have := w247101 (H := fun z => w258098 p (ofComplex z)) (analyticAt_const.mul (w885751 w750625 τ)) μ
    (fun ν z => (w044916 p)^[ν] f (ofComplex z)) G (fun ν => by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
      rw [Function.iterate_succ_apply', w044916, ofComplex_apply_of_im_pos hz]) a c
  simpa only [ofComplex_apply] using this

theorem w057365 (hp : 0 < p) (h : MDiff f) {μ : ℕ} (o : v121985 f τ = μ) (j : w521249 τ ≠ 0) : ∃ ρ : ℂ, ρ ≠ 0 ∧
    Tendsto (fun t => f t / (w949631 t - w949631 τ) ^ μ) (𝓝[≠] τ) (𝓝 ρ) ∧
    (w044916 p)^[μ] f τ = μ.factorial * ((-p) ^ μ * (ρ * w521249 τ ^ μ)) := by
  obtain ⟨G, a, b, c, d, -⟩ := w320401 p h o
  have e := w719520 p τ
  have n := right_ne_zero_of_mul (e ▸ mul_ne_zero (by simpa using hp.ne') j)
  have t : Tendsto ((↑) : ℍ → ℂ) (𝓝[≠] τ) (𝓝[≠] τ) :=
    continuous_coe.continuousWithinAt.tendsto_nhdsWithin fun z hz q => hz (UpperHalfPlane.ext q)
  have s := hasDerivAt_iff_tendsto_slope.1 (w103145 τ).differentiableAt.hasDerivAt
  refine ⟨_, div_ne_zero b (pow_ne_zero μ n), (((a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div
    (s.pow μ) (pow_ne_zero μ n)).comp t).congr' ?_, ?_⟩
  · filter_upwards [t.eventually (c.filter_mono nhdsWithin_le_nhds)] with z hz
    simp only [ofComplex_apply] at hz
    simp only [Function.comp, Pi.div_apply, slope_def_field, ofComplex_apply, hz, div_pow, div_div_eq_mul_div,
      mul_comm]
  · rw [d, mul_left_comm ((-p : ℂ) ^ μ), ← mul_pow, ← e, mul_pow]
    field_simp

theorem w295003 (τ : ℍ) (h : 1 / 2 ≤ τ.im) : ‖(discriminant τ)⁻¹‖ ≤ 4 * exp (2 * π * τ.im) := by
  rw [norm_inv]
  refine (inv_anti₀ (by positivity) (w552559 τ h)).trans (le_of_eq ?_)
  rw [neg_mul, neg_mul, exp_neg]; field_simp

theorem w386278 (hp : 0 < p) (h : MDiff f) (fd : τ ∈ ModularGroup.fd) {μ μ' : ℕ} (o : v121985 f τ = μ') (j : w521249 τ ≠ 0)
    {ξ : ℂ} (e : (w044916 p)^[μ] f τ = μ.factorial * ξ) (w988070 : ξ ≠ 0) (z : ∀ ν < μ, (w044916 p)^[ν] f τ = 0) {K l : ℝ}
    (K0 : 0 ≤ K) (s : ∀ t, log ‖f t‖ ≤ K * (log⁺ ‖w949631 t‖ + l)) :
    log ‖ξ‖ ≤ μ * (log p + 10 ^ 5 + log⁺ ‖w949631 τ‖) + K * (log⁺ ‖w949631 τ‖ + 110000 + l) := by
  obtain ⟨G, a, b, c, d, d'⟩ := w320401 p h o
  have w085608 : ∀ n : ℕ, (n.factorial : ℂ) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  have n := left_ne_zero_of_mul (w719520 p τ ▸ mul_ne_zero (by simpa using hp.ne') j)
  obtain rfl : μ = μ' := le_antisymm (not_lt.1 fun l => mul_ne_zero (w085608 _) (mul_ne_zero (pow_ne_zero _ n) b)
    (d.symm.trans (z _ l))) (not_lt.1 fun l => mul_ne_zero (w085608 _) w988070 (e.symm.trans (d' _ l)))
  obtain rfl := mul_left_cancel₀ (w085608 _) (e.symm.trans d)
  have pi := pi_lt_four
  have pi' := pi_gt_three
  have i : 3 / 4 ≤ τ.im := by
    have := ModularGroup.three_le_four_mul_im_sq_of_mem_fd fd
    nlinarith [τ.im_pos]
  have w541482 := (abs_le.1 (w793698.2.2.1 τ fd)).1
  have w283160 : ∀ w ∈ Metric.closedBall (τ : ℂ) (1 / 4), 1 / 2 ≤ w.im ∧ w.im ≤ τ.im + 1 / 4 := fun w hw => by
    have := abs_le.1 ((Complex.abs_im_le_norm (w - τ)).trans (mem_closedBall_iff_norm.1 hw))
    rw [Complex.sub_im, coe_im] at this
    constructor <;> linarith
  have c1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := fun z => f (ofComplex z))
    (c := τ) (R := 1 / 4) (C := exp (K * (log⁺ ‖w949631 τ‖ + 110000 + l))) μ (by norm_num)
    (DifferentiableOn.diffContOnCl_ball (UpperHalfPlane.mdifferentiable_iff.1 h) fun w hw =>
      lt_of_lt_of_le (by norm_num) (w283160 w hw).1) fun w hw => by
      obtain ⟨w247127, w187560⟩ := w283160 w (Metric.sphere_subset_closedBall hw)
      rw [ofComplex_apply_of_im_pos (show 0 < w.im by linarith)]
      generalize w573381 : (⟨w, _⟩ : ℍ) = v
      rw [show w.im = v.im by rw [← w573381]; rfl] at w247127 w187560
      refine (le_exp_log _).trans (exp_le_exp.2 ((s v).trans ?_))
      gcongr
      have : ‖w949631 v‖ ≤ exp (108000 + 2 * π * v.im) := by
        rw [w949631, div_eq_mul_inv, norm_mul, norm_pow, exp_add]
        refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (w233091 v w247127) 3) (w295003 v w247127) (norm_nonneg _)
          (by norm_num)).trans ?_
        rw [← mul_assoc]
        gcongr
        linarith [add_one_le_exp 108000]
      refine (posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) this).trans ?_
      rw [posLog_apply, log_exp]
      exact max_le (by linarith [posLog_nonneg (x := ‖w949631 τ‖)]) (by nlinarith)
  rw [(w247101 (H := fun _ => 1) analyticAt_const μ (fun ν => iteratedDeriv ν fun z => f (ofComplex z)) G
    (fun ν => by simp [iteratedDeriv_succ]) a (by simpa using c)).1, one_pow, one_mul, norm_mul,
    Complex.norm_natCast, mul_div_assoc, mul_le_mul_iff_right₀ (by positivity), one_div, inv_pow,
    div_inv_eq_mul] at c1
  have w727708 : ‖E₆ τ‖ ≤ 200 := by
    have a1 : E₆ τ ^ 2 = E₄ τ ^ 3 - 1728 * discriminant τ := by
      rw [discriminant_eq_E₄_cube_sub_E₆_sq]; ring
    have a2 := norm_sub_le (E₄ τ ^ 3) (1728 * discriminant τ)
    have a3 := pow_le_pow_left₀ (norm_nonneg _) (w233091 τ (by linarith)) 3
    have w560602 := w496973 τ (by linarith)
    have w531508 : exp (-2 * π * τ.im) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    rw [← a1, norm_pow, norm_pow, norm_mul, Complex.norm_ofNat] at a2
    nlinarith
  have c2 : ‖w258098 p τ‖ * 4 ≤ exp (log p + 10 ^ 5 + log⁺ ‖w949631 τ‖) := by
    have a1 : ‖(2 * π * Complex.I)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, norm_of_nonneg pi_pos.le]
      linarith
    rw [w258098, w956954, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
    calc _ ≤ p * 1 * (30 * 200 * (4 * exp (2 * π * τ.im))) * 4 := by
          gcongr
          exacts [w233091 τ (by linarith), w295003 τ (by linarith)]
      _ = p * (96000 * exp (2 * π * τ.im)) := by ring
      _ ≤ p * (exp 96000 * exp (2 * π * τ.im)) := by gcongr; linarith [add_one_le_exp 96000]
      _ ≤ _ := by
          rw [add_assoc, exp_add (log p), exp_log (by positivity), ← exp_add]
          gcongr _ * exp ?_
          linarith
  rw [log_le_iff_le_exp (norm_pos_iff.2 w988070), exp_add, exp_nat_mul, norm_mul, norm_pow]
  calc _ ≤ ‖w258098 p τ‖ ^ μ * (exp (K * (log⁺ ‖w949631 τ‖ + 110000 + l)) * 4 ^ μ) := by gcongr
    _ = (‖w258098 p τ‖ * 4) ^ μ * exp (K * (log⁺ ‖w949631 τ‖ + 110000 + l)) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

theorem w354877 {X : w935529} {τ' : ℍ} (c : w192991 τ) (h : w891620 X τ τ') : w192991 τ' := by
  intro Y hY
  obtain ⟨k, e⟩ := c _ (H.w528651 (H.w633604 h) (H.w528651 hY h))
  have e2 : X.det • X.det • Y = X.det • k • (1 : w935529) := by
    have := congrArg (fun Z => X * Z * X.adjugate) e
    simp only [← Matrix.mul_assoc, mul_adjugate] at this
    simp only [Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one] at this
    rw [this, smul_comm]
  have w694113 := smul_right_injective _ h.1.ne' e2
  have a := fun i j => congrFun (congrFun w694113 i) j
  have a0 := a 0 0
  refine ⟨Y 0 0, smul_right_injective _ h.1.ne' (w694113.trans ?_)⟩
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at a0
  simp only [smul_smul, a0]

theorem w331106 (c : w192991 τ) : w521249 τ ≠ 0 := by
  intro h
  rcases mul_eq_zero.1 h with h | h
  · obtain ⟨g, e⟩ := w972590 (h.trans w002640.symm)
    obtain ⟨k, e⟩ := w354877 c (e ▸ (w492813 g τ).2) !![0, -1; 1, 1] ⟨by simp, by simp; linear_combination -ρ_sq⟩
    simpa using congrFun (congrFun e 1) 0
  · obtain ⟨g, e⟩ := w972590 ((sub_eq_zero.1 h).trans w308344.symm)
    obtain ⟨k, e⟩ := w354877 c (e ▸ (w492813 g τ).2) !![0, -1; 1, 0] ⟨by simp, by simp⟩
    simpa using congrFun (congrFun e 1) 0

end
end w461327.B
