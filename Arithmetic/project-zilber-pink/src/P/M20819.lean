import P.M24072
import P.M17385

set_option autoImplicit false
noncomputable section
namespace w581521.v783488.w712746
open Complex Filter Topology Metric Set w810138.w468798 w228282.w468798

lemma w955998 : IsOpen v017302 := isOpen_lt continuous_const continuous_im
lemma w967722 : I ∈ v017302 := by simp [v017302]
lemma w142498 (u : ℂ) : ‖u + I‖ ^ 2 = u.re ^ 2 + (u.im + 1) ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]; simp; ring
lemma v207317 {u : ℂ} (h : u ∈ v017302) : 1 ≤ w927159 u := by
  have : 0 < u.im := h
  rw [w927159, le_div_iff₀ this, w142498]; nlinarith [sq_nonneg u.re]
lemma w002612 {u : ℂ} (a : |u.re| ≤ 1) (b : 1 / 2 ≤ u.im) : w927159 u ≤ 13 * u.im := by
  rw [w927159, div_le_iff₀ (by linarith), w142498]; nlinarith [abs_le.1 a]

theorem w719083 (w303567 : w946119) : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F v017302 → (∀ u ∈ v017302, F u ≠ 0) →
    (∃ (C : ℝ) (c : ℕ), ∀ u ∈ v017302, ‖F u‖ ≤ C * w927159 u ^ c) →
      ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖⁻¹ ≤ C * Real.exp (C * u.im) := by
  rintro F hF h0 ⟨C, c, hC⟩
  have sh : ∀ w ∈ v017302, w + I / 2 ∈ v017302 := fun w (h : 0 < w.im) => by
    change 0 < (w + I / 2).im
    simp; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |C| * 2 ^ c + 1 := ⟨_, rfl⟩
  have A1 : 1 ≤ A := by rw [hA]; exact le_add_of_nonneg_left (by positivity)
  have n1 : ∀ u ∈ v017302, 1 ≤ (‖u + I‖ ^ 2) ^ c := fun u (h : 0 < u.im) =>
    one_le_pow₀ (by rw [w142498]; nlinarith [sq_nonneg u.re])
  have nd : ∀ u : ℂ, ‖A * ((u + I) ^ 2) ^ c‖ = A * (‖u + I‖ ^ 2) ^ c := fun u => by
    rw [norm_mul, norm_pow, norm_pow, norm_real, Real.norm_of_nonneg (by linarith)]
  have d1 : ∀ u ∈ v017302, 1 ≤ ‖A * ((u + I) ^ 2) ^ c‖ := fun u h => by rw [nd]; exact one_le_mul_of_one_le_of_one_le A1 (n1 u h)
  have d0 : ∀ u ∈ v017302, A * ((u + I) ^ 2) ^ c ≠ 0 := fun u h => norm_pos_iff.1 (one_pos.trans_le (d1 u h))
  let G : ℂ → ℂ := fun w => F (w + I / 2) / (A * ((w + I / 2 + I) ^ 2) ^ c)
  have w327731 : DifferentiableOn ℂ G v017302 := (hF.comp (by fun_prop) sh).div (by fun_prop) fun w h => d0 _ (sh w h)
  have w979360 : ∀ w ∈ v017302, ‖G w‖ < 1 := fun w h => by
    have k : w927159 (w + I / 2) ≤ 2 * ‖w + I / 2 + I‖ ^ 2 := by
      have : 0 < w.im := h
      rw [w927159, div_le_iff₀ (sh w h), show (w + I / 2).im = w.im + 1 / 2 by simp]
      nlinarith [sq_nonneg ‖w + I / 2 + I‖]
    have p := pow_le_pow_left₀ (zero_le_one.trans (v207317 (sh w h))) k c
    rw [norm_div, div_lt_one (one_pos.trans_le (d1 _ (sh w h))), nd, hA, add_mul, mul_assoc, ← mul_pow]
    refine ((hC _ (sh w h)).trans (mul_le_mul (le_abs_self C) p (pow_nonneg (zero_le_one.trans (v207317 (sh w h))) c)
      (abs_nonneg C))).trans_lt (lt_add_of_pos_right _ ?_)
    linarith [n1 _ (sh w h)]
  haveI := (convex_halfSpace_im_gt 0).contractibleSpace ⟨I, w967722⟩
  obtain ⟨l, cl, el⟩ := exists_continuousOn_eqOn_exp_comp (U := v017302)
    (inferInstanceAs (SimplyConnectedSpace {c : ℂ | 0 < c.im})) w955998 w327731.continuousOn (by
      rintro ⟨w, h, e⟩
      exact div_ne_zero (h0 _ (sh w h)) (d0 _ (sh w h)) e)
  have dl : DifferentiableOn ℂ l v017302 := fun w h => (HasDerivAt.of_comp_left (cl.continuousAt (w955998.mem_nhds h))
    (hasDerivAt_exp _) (w327731.differentiableAt (w955998.mem_nhds h)).hasDerivAt (exp_ne_zero _)
      (el.eventuallyEq_of_mem (w955998.mem_nhds h))).differentiableAt.differentiableWithinAt
  have w110838 : ∀ w ∈ v017302, ‖G w‖ = Real.exp (l w).re := fun w h => by rw [← el h]; exact norm_exp _
  have w571971 : ∀ w ∈ v017302, (l w).re < 0 := fun w h => Real.exp_lt_one_iff.1 (w110838 w h ▸ w979360 w h)
  have im : ∀ z : ℂ, (-I * z).im = -z.re := fun z => by simp
  refine ⟨13 * -(l I).re + 1, fun u a b => ?_⟩
  have w674330 : (u - I / 2).im = u.im - 1 / 2 := by simp
  have w : u - I / 2 ∈ v017302 := by change 0 < (u - I / 2).im; linarith
  have k := (w303567 (fun w => -I * l w) (dl.const_mul _) (fun w h => by
    change 0 < (-I * l w).im; rw [im]; exact neg_pos.2 (w571971 w h)) _ w).2
  have w456038 := (im_le_norm _).trans k
  have w475049 := w002612 (u := u - I / 2) (by simpa using a) (by linarith)
  rw [sub_im, conj_im, im, im] at w456038
  have p := neg_pos.2 (w571971 I w967722)
  have e := w110838 _ w
  simp only [G, sub_add_cancel] at e
  rw [norm_div, div_eq_iff (norm_ne_zero_iff.2 (d0 u (one_pos.trans_le b)))] at e
  calc ‖F u‖⁻¹ ≤ (Real.exp (l (u - I / 2)).re)⁻¹ := inv_anti₀ (Real.exp_pos _)
        (e ▸ le_mul_of_one_le_right (Real.exp_pos _).le (d1 u (one_pos.trans_le b)))
    _ ≤ Real.exp ((13 * -(l I).re + 1) * u.im) := by
        rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by nlinarith)
    _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)

lemma w986759 {F : ℂ → ℂ} (h : ∃ (C : ℝ) (c : ℕ), ∀ u ∈ v017302, ‖F u‖ ≤ C * w927159 u ^ c) : w623612 F := by
  obtain ⟨C, c, h⟩ := h
  refine ⟨|C| + 13 * c, fun u a b => (h u (one_pos.trans_le b)).trans ?_⟩
  have w450000 := zero_le_one.trans (v207317 (u := u) (one_pos.trans_le b))
  refine mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_right (by positivity))) ?_ (pow_nonneg w450000 c) (by positivity)
  refine (pow_le_pow_left₀ w450000 ((w002612 a (by linarith)).trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _))) c).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by nlinarith [abs_nonneg C])

lemma w738112 {F G : ℂ → ℂ} (h : w623612 F)
    (k : ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖G u‖⁻¹ ≤ C * Real.exp (C * u.im)) : w623612 fun u => F u / G u := by
  obtain ⟨A, h⟩ := h
  obtain ⟨B, k⟩ := k
  refine ⟨|A| * |B| + (|A| + |B|), fun u a b => ?_⟩
  have p := abs_nonneg A
  have q := abs_nonneg B
  rw [norm_div, div_eq_mul_inv]
  refine (mul_le_mul (h u a b) (k u a b) (by positivity) ((norm_nonneg _).trans (h u a b))).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  refine mul_le_mul (((le_abs_self _).trans (abs_mul A B).le).trans (le_add_of_nonneg_right (by positivity)))
    (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self A, le_abs_self B, mul_nonneg p q]) (by linarith)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}

theorem w870350 (w303567 : w946119) (w321856 : Convex ℝ Ω) (o : IsOpen Ω) {β : ℂ → E} (hβ : DifferentiableOn ℂ β v017302) (m : MapsTo β v017302 Ω)
    {r : ℝ} (h : ball (β I) r ⊆ Ω) {u : ℂ} (hu : u ∈ v017302) : ball (β u) (r / w927159 u) ⊆ Ω := fun x hx => by_contra fun n => by
  obtain ⟨f, hf⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) w321856 o n
  have hf : ∀ a ∈ Ω, (f a).re < (f x).re := hf
  have w450000 := one_pos.trans_le (v207317 hu)
  have im : ∀ a, (I * (f x - f a)).im = (f x).re - (f a).re := fun a => by simp
  have k := (w303567 (fun w => I * (f x - f (β w))) (((f.differentiable.comp_differentiableOn hβ).const_sub _).const_mul _)
    (fun w h => by change 0 < (I * _).im; rw [im]; exact sub_pos.2 (hf _ (m h))) u hu).1
  have := hf (β I + (w927159 u : ℂ) • (x - β u)) (h (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_real, Real.norm_of_nonneg w450000.le, ← lt_div_iff₀' w450000]
    exact mem_ball_iff_norm.1 hx))
  rw [map_add, map_smul, map_sub, add_re, smul_eq_mul, re_ofReal_mul, sub_re] at this
  rw [im, im, div_le_iff₀' w450000] at k
  linarith

def w463224 (Ω : Set E) (φ : E → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ v r, 0 < r → r ≤ 1 → ball v r ⊆ Ω → φ v ≤ C * r⁻¹ ^ k

section
omit [NormedSpace ℂ E]
variable {φ ψ : E → ℝ}
lemma w463224.mono (h : w463224 Ω ψ) (k : ∀ v ∈ Ω, φ v ≤ ψ v) : w463224 Ω φ :=
  let ⟨C, n, a, b⟩ := h
  ⟨C, n, a, fun v r p q s => (k v (s (mem_ball_self p))).trans (b v r p q s)⟩
lemma w463224.const (a : ℝ) : w463224 Ω fun _ => a := ⟨|a|, 0, abs_nonneg a, fun _ _ _ _ _ => by simpa using le_abs_self a⟩
lemma w463224.add (h : w463224 Ω φ) (k : w463224 Ω ψ) : w463224 Ω fun v => φ v + ψ v := by
  obtain ⟨A, m, a, h⟩ := h
  obtain ⟨B, n, b, k⟩ := k
  refine ⟨A + B, m + n, add_nonneg a b, fun v r p q s => ?_⟩
  have i := (one_le_inv₀ p).2 q
  rw [add_mul]
  exact add_le_add ((h v r p q s).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ i (by omega)) a))
    ((k v r p q s).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ i (by omega)) b))
lemma w463224.mul (h : w463224 Ω φ) (k : w463224 Ω ψ) (z : ∀ v, 0 ≤ ψ v) : w463224 Ω fun v => φ v * ψ v := by
  obtain ⟨A, m, a, h⟩ := h
  obtain ⟨B, n, b, k⟩ := k
  refine ⟨A * B, m + n, mul_nonneg a b, fun v r p q s => ?_⟩
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h v r p q s) (k v r p q s) (z v) (by positivity)
lemma w463224.pow (h : w463224 Ω φ) (z : ∀ v, 0 ≤ φ v) (n : ℕ) : w463224 Ω fun v => φ v ^ n := by
  induction n with
  | zero => exact w463224.const 1
  | succ n ih => exact ih.mul h z
end

theorem w463224.w578634 (w303567 : w946119) (w321856 : Convex ℝ Ω) (o : IsOpen Ω) {β : ℂ → E} (hβ : DifferentiableOn ℂ β v017302)
    (m : MapsTo β v017302 Ω) {φ : E → ℝ} (h : w463224 Ω φ) : ∃ (C : ℝ) (c : ℕ), ∀ u ∈ v017302, φ (β u) ≤ C * w927159 u ^ c := by
  obtain ⟨C, k, -, h⟩ := h
  obtain ⟨r, w575353, s⟩ := Metric.isOpen_iff.1 o _ (m w967722)
  have p := lt_min w575353 one_pos
  refine ⟨C * (min r 1)⁻¹ ^ k, k, fun u hu => ?_⟩
  have w456038 := v207317 hu
  have := h _ _ (div_pos p (one_pos.trans_le w456038)) ((div_le_self p.le w456038).trans (min_le_right _ _))
    (w870350 w303567 w321856 o hβ m ((ball_subset_ball (min_le_left _ _)).trans s) hu)
  rwa [inv_div, div_eq_mul_inv, mul_comm (w927159 u), mul_pow, ← mul_assoc] at this

theorem w463224.v187407 {F : E → ℂ} (o : IsOpen Ω) (d : DifferentiableOn ℂ F Ω) (h : w463224 Ω fun v => ‖F v‖) (z : E) :
    w463224 Ω fun v => ‖fderiv ℂ F v z‖ := by
  obtain ⟨C, k, a, h⟩ := h
  refine ⟨C * 2 ^ k * (2 * (‖z‖ + 1)), k + 1, by positivity, fun v r p q s => ?_⟩
  have n := norm_nonneg z
  have b : ∀ t ∈ closedBall (0 : ℂ) (r / (2 * (‖z‖ + 1))), ball (v + t • z) (r / 2) ⊆ Ω := fun t ht =>
    (ball_subset_ball' (by
      rw [mem_closedBall_zero_iff, le_div_iff₀ (by positivity)] at ht
      rw [dist_self_add_left, norm_smul]
      nlinarith [norm_nonneg t])).trans s
  have w269440 : ∀ t ∈ closedBall (0 : ℂ) (r / (2 * (‖z‖ + 1))),
      HasDerivAt (fun t : ℂ => F (v + t • z)) (fderiv ℂ F (v + t • z) ((1 : ℂ) • z)) t := fun t ht =>
    (d.differentiableAt (o.mem_nhds (b t ht (mem_ball_self (half_pos p))))).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const z).const_add v)
  have := norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) (DifferentiableOn.diffContOnCl_ball
    (fun t ht => (w269440 t ht).differentiableAt.differentiableWithinAt) subset_rfl)
    fun t ht => h _ _ (half_pos p) (by linarith) (b t (sphere_subset_closedBall ht))
  rw [(w269440 0 (mem_closedBall_self (by positivity))).deriv, zero_smul, add_zero, one_smul] at this
  refine this.trans (le_of_eq ?_)
  rw [inv_div, div_eq_mul_inv 2, mul_pow, pow_succ]
  field_simp

end w581521.v783488.w712746
