import P.M39482
import P.M82821
import P.M98138

section
open w403962.w730371
open Module Matrix
noncomputable section
namespace w403962.w732699.w418408.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w756685 (u : v384566 g) : (w681049 u).IsSymm :=
  IsSymm.ext fun i j => by simp [w681049, Sym2.eq_swap]

theorem w116463 {u : v384566 g} :
    w021954 (w681049 u) ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
    0 < x ⬝ᵥ (w681049 u).map Complex.im *ᵥ x :=
  ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨w756685 u,
    .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => by
      simp [w681049, Sym2.eq_swap]) fun x hx => by
      simpa using h x hx⟩⟩

theorem w325661 (i j : Fin g) :
    Differentiable ℂ fun u : v384566 g => w681049 u i j := by
  simp only [w681049, of_apply]; fun_prop

theorem w809811 (h : Ω.IsSymm) (c : ℂ) :
    ∃ u : v384566 g, u.1 = c ∧ w681049 u = Ω :=
  ⟨(c, Sym2.lift ⟨fun i j => Ω i j, fun i j => (h.apply i j).symm⟩), rfl, by
    ext i j; simp [w681049]⟩

theorem w209297 :
    IsOpen {u : v384566 g | w021954 (w681049 u)} ∧
    IsPreconnected {u : v384566 g | w021954 (w681049 u)} ∧
    {u : v384566 g | w021954 (w681049 u)}.Nonempty := by
  refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_, Convex.isPreconnected fun u hu v w573381 a b a0 w277002 w085426 =>
    ?_, ?_⟩
  · obtain ⟨c, c0, hc⟩ := w141359 hu.2
    have h1 : ∀ᶠ x in nhds u, ∀ i j,
      |((w681049 x).map Complex.im - (w681049 u).map Complex.im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((Complex.continuous_im.comp (w325661 i j).continuous).tendsto u)
          (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    filter_upwards [h1] with v w573381
    refine w116463.2 fun x hx => ?_
    have h2 : |x ⬝ᵥ ((w681049 v).map Complex.im - (w681049 u).map Complex.im) *ᵥ x| ≤ c /
      2 * (∑ i, |x i|) * ∑ i, |x i| := by
      refine w646072 _ _ fun i => ?_
      change |((w681049 v).map Complex.im - (w681049 u).map Complex.im) i ⬝ᵥ x| ≤ _
      rw [dotProduct_comm]
      exact w646072 _ _ fun j => w573381 i j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have s : 0 < ∑ i, |x i| := (abs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sub_mulVec, dotProduct_sub] at h2
    have := hc x
    have := mul_pos c0 (mul_pos s s)
    nlinarith [neg_abs_le (x ⬝ᵥ (w681049 v).map Complex.im *ᵥ x - x ⬝ᵥ
      (w681049 u).map Complex.im *ᵥ x)]
  · refine w116463.2 fun x hx => ?_
    have e : (w681049 (a • u + b • v)).map Complex.im = a • (w681049 u).map Complex.im +
      b • (w681049 v).map Complex.im := by
      ext i j; simp [w681049]
    have h1 := w116463.1 hu x hx
    have h2 := w116463.1 w573381 x hx
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul,
      smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · positivity
  · obtain ⟨u, -, hu⟩ :=
      w809811 (Ω := diagonal fun _ : Fin g => Complex.I) (isSymm_diagonal _) 0
    refine ⟨u, w756685 u, ?_⟩
    rw [hu, diagonal_map (by simp)]
    simpa using PosDef.one

theorem w495572 :
    w650741 r '' {u : v384566 g | w021954 (w681049 u)} = w845944 g r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, _, hu, Complex.exp_ne_zero _, rfl⟩
  · rintro ⟨W, c, h, c0, rfl⟩
    obtain ⟨u, h1, rfl⟩ := w809811 h.1 (Complex.log c)
    exact ⟨u, h, by rw [w650741, h1, Complex.exp_log c0]⟩

theorem w844319 :
    AnalyticOnNhd ℂ (w650741 r) {u : v384566 g | w021954 (w681049 u)} := by
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, Differentiable ℂ fun u : v384566 g =>
    w635763 (w681049 u) (w940000 (w560311 b)) i := by
    intro i
    simp only [w635763, dotProduct, mulVec, Pi.add_apply]
    exact (Differentiable.fun_sum fun j _ =>
      (w325661 i j).mul_const _).add_const _
  simp only [w650741, w271768, w498431, Pi.smul_apply, smul_eq_mul]
  refine AnalyticOnNhd.mul
    (w261537 w209297.1 (by fun_prop))
    (AnalyticOnNhd.mul
      (w261537 w209297.1 ?_)
      (w196187 w209297.1
      (fun i j => (w325661 i j).differentiableOn)
        (differentiable_pi.2 hp).differentiableOn fun _ h => h))
  refine w230902.comp_differentiableOn ?_
  simp only [dotProduct]
  exact (Differentiable.fun_sum fun i _ => (hp i).const_mul _).differentiableOn

theorem w600152 {m : ℕ} (b : v892385 (Fin g) m) :
    m • w560311 b ∈ w429632 (Fin g) := by
  refine w184472.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [w560311, w817458]; field_simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [w560311, w817458]; field_simp

theorem w255219 {θ : ℂ → w882018 (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0,
    w530511 (fun t : ℚ => w244397 t) (θ s)) {j : ℕ}
    (h : ∀ a, 2 ^ (j + 2) • a ∈ w429632 _ →
      HasDerivAt (θ · a) 0 0) {x e : w882018 (Fin g)} (hx : 2 ^ (j + 3) • x ∈ w429632 _)
    (he : 2 • e ∈ w429632 _) : HasDerivAt (fun s => θ s x * θ s (x + e) ^ 3) 0 0 := by
  let a : Fin 4 → w882018 (Fin g) :=
    ![(2 : ℚ) • x + (3 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e]
  have m : ∀ i (b : v892385 (Fin g) 2),
    2 ^ (j + 2) • (a i + w560311 b) ∈ w429632 _ := fun i b => by
    have w456038 : 2 ^ (j + 2) • w560311 b ∈ w429632 _ := by
      rw [pow_succ, mul_smul]; exact nsmul_mem (w600152 b) _
    have w475049 : 2 ^ (j + 2) • (1 / 2 : ℚ) • e ∈ w429632 _ := by
      convert nsmul_mem he (2 ^ j) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; module
    rw [smul_add]
    refine add_mem ?_ w456038
    fin_cases i
    · convert add_mem hx (nsmul_mem w475049 3) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ, a]; simp; module
    all_goals exact w475049
  have d : HasDerivAt (fun s => ((2 : ℂ) ^ g)⁻¹ * ∑ b : v892385 (Fin g) 2,
    w244397 (w126535 (w560311 b) (∑ j, a j) : ℚ) *
      ∏ i, θ s (a i + w560311 b)) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (b : v892385 (Fin g) 2) _ =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h _ (m i b)).const_mul
        (w244397 (w126535 (w560311 b) (∑ j, a j) : ℚ))).const_mul ((2 : ℂ) ^ g)⁻¹
    simpa using this
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [t] with s hs
  have e0 : a 0 - (2 : ℚ)⁻¹ • ∑ j, a j = x := by simp [a, Fin.sum_univ_four]; module
  have e1 : (1 / 2 : ℚ) • e - (2 : ℚ)⁻¹ • ∑ j, a j = -(x + e) := by
    simp [a, Fin.sum_univ_four]; module
  rw [← hs.w833144 a, Fin.prod_univ_four, e0]
  change _ = _ * (_ * (_ * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _) * θ s
    ((1 / 2 : ℚ) • e - _)))
  rw [e1, hs.w178655.even, Fintype.card_fin]
  field_simp

theorem w249941 {θ : ℂ → w882018 (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0,
    w530511 (fun t : ℚ => w244397 t) (θ s))
    (p : w388622 2 (θ 0)) (a : ∀ a, DifferentiableAt ℂ (θ · a) 0)
    (h : ∀ a, 4 • a ∈ w429632 _ → deriv (θ · a) 0 = 0) :
      ∀ a, w566220 a → deriv (θ · a) 0 = 0 := by
  have key : ∀ (j : ℕ) x, 2 ^ (j + 2) • x ∈ w429632 _ → HasDerivAt (θ · x) 0 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => (a x).hasDerivAt.congr_deriv (h x hx)
    | succ j ih =>
      intro x hx
      obtain ⟨e, he, ne⟩ := p x
      have hy : 2 ^ (j + 3) • (x + e) ∈ w429632 _ := by
        rw [smul_add, pow_succ 2 (j + 2), mul_smul _ _ e]
        exact add_mem hx (nsmul_mem he _)
      have d1 := w255219 t ih hy (e := 0) (by simp)
      have d2 := w255219 t ih hx he
      simp only [add_zero] at d1
      have u1 := (((a (x + e)).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d1
      have w617143 : deriv (θ · (x + e)) 0 = 0 := by
        have : 4 * θ 0 (x + e) ^ 3 * deriv (θ · (x + e)) 0 = 0 := by
          refine Eq.trans ?_ u1; push_cast; ring
        simpa [ne] using this
      have w780697 := (((a x).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d2
      have w020316 : deriv (θ · x) 0 = 0 := by simpa [w617143, ne] using w780697
      exact (a x).hasDerivAt.congr_deriv w020316
  rintro x ⟨j, hj⟩
  refine (key j x ?_).deriv
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem hj _

end w403962.w732699.w418408.Cone

end

end

section
open Module Matrix
noncomputable section
namespace w403962.w732699.w418408.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w579648 {m k : ℕ} (d : m ∣ k) {a : w882018 (Fin g)}
    (h : m • a ∈ w429632 _) : k • a ∈ w429632 _ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem w886023 (s : w021954 Ω) (x : w340506 (Fin g)) (l) :
    ‖w498431 Ω (x + w099752 l)‖ = ‖w498431 Ω x‖ := by
  rw [w250723 s, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
    w050453, one_mul]

theorem w656527 (d : 2 ∣ r) (z : r ≠ 0) (s : w021954 Ω) :
    w351299 (w271768 r Ω · ≠ 0) := by
  intro b
  obtain ⟨c, hc⟩ :=
    Function.ne_iff.1 (s.w023966 even_two two_ne_zero ((2 : ℝ)⁻¹ • w940000
    (w560311 b)))
  have h1 : w498431 Ω (w940000 (w560311 b + w560311 c)) ≠ 0 := by
    simp only [w456002, w360844, Pi.zero_apply, Nat.cast_ofNat] at hc
    rw [smul_inv_smul₀ two_ne_zero] at hc
    rw [w146870, w859355 c]
    exact right_ne_zero_of_mul hc
  obtain ⟨i, l, e⟩ :=
    w685466 z (b := w560311 b + w560311 c) (by
    rw [smul_add]; exact add_mem (w600152 b) (w579648 d
      (w600152 c)))
  refine ⟨i, ?_, ?_⟩
  · rw [show w560311 i - w560311 b = w560311 c - w817458 l by
      rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm], smul_sub]
    exact sub_mem (w579648 (by
      norm_num) (w600152 c))
        (nsmul_mem (w184472.2 ⟨l, rfl⟩) _)
  · rw [e, w146870, w241873, ← norm_ne_zero_iff,
      w886023 s, norm_ne_zero_iff] at h1
    exact h1

theorem w108690 (z : r ≠ 0) (s : w021954 Ω) {a : w882018 (Fin g)}
    (h : r • a ∈ w429632 _) : ‖w498431 Ω (w940000 a)‖ ≤ ‖w271768 r Ω‖ := by
  obtain ⟨i, l, rfl⟩ := w685466 z h
  rw [w146870, w241873, w886023 s]
  exact norm_le_pi_norm (w271768 r Ω) i

theorem w576838 (s : w021954 Ω) :
    ∃ x, 1 ≤ ‖w498431 Ω x‖ ∧ ∀ y, ‖w498431 Ω y‖ ≤ ‖w498431 Ω x‖ := by
  obtain ⟨K, w456038, w475049⟩ := w946982 (n := Fin g)
  obtain ⟨x, -, hx⟩ := w456038.exists_isMaxOn ((w475049 0).imp fun _ h => h.1)
    s.w515119.v887515.norm.continuousOn
  have all : ∀ y, ‖w498431 Ω y‖ ≤ ‖w498431 Ω x‖ := fun y => by
    obtain ⟨u, hu, l, rfl⟩ := w475049 y
    rw [w886023 s]
    exact hx hu
  refine ⟨x, ?_, all⟩
  have h := w224492 s 0
  have z : w111764 (0 : Fin g → ℤ) = 0 := funext fun i => by simp [w111764]
  simp only [w579731, w433723, z, zero_dotProduct, mul_zero, add_zero,
    neg_zero, w922061,
    one_mul] at h
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := w848755 (0 : Fin g → ℝ)) (f := fun y => w498431 Ω (0, y)) (C := ‖w498431 Ω x‖)
    (by rw [w272460]; simp) fun y _ => all _
  rw [h] at this
  simpa [MeasureTheory.measureReal_def, w272460] using this

theorem w105193 (d : 2 ∣ r) (z : r ≠ 0) (s : w021954 Ω) :
    1 ≤ 2 ^ g * ‖w271768 r Ω‖ := by
  obtain ⟨x, x1, hx⟩ := w576838 s
  obtain ⟨c, hc⟩ := (w280147 s two_ne_zero).w833144
  have w314287 := norm_nonneg (w271768 r Ω)
  set N := ‖w271768 r Ω‖ with hN
  set S := ‖w498431 Ω x‖
  have key : ∀ a : w882018 (Fin g), 2 ^ g * ‖w498431 Ω (w940000 a)‖ ^ 4 ≤ 2 ^ g *
    (2 ^ g * (N ^ 3 * S)) := fun a => by
    have h := congrArg norm (hc ![0, (2 : ℚ) • a, 0, 0])
    have e : ((2 : ℕ) : ℚ)⁻¹ • ∑ j : Fin (2 * 2), ![0, (2 : ℚ) • a, 0, 0] j = a := by
      simp [Fin.sum_univ_four, smul_smul]
    have ev := (w280147 s two_ne_zero).even a
    rw [e, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val, zero_sub, two_smul, add_sub_cancel_right, ev, norm_mul, norm_pow,
      Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat] at h
    refine (le_of_eq (by rw [← h]; ring)).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (N ^ 3 * S) fun b _ => ?_).trans (le_of_eq ?_)))
    · have t := w108690 z s (w579648 d
        (w600152 b))
      rw [norm_mul, ← Complex.ofReal_ratCast, w050453, one_mul, Fin.prod_univ_four]
      simp only [Matrix.cons_val, zero_add, norm_mul]
      have := hx (w940000 (a + a + w560311 b))
      calc _ ≤ N * S * N * N := by gcongr
        _ = _ := by ring
    · simp [mul_assoc]
  have cl : IsClosed {y : w340506 (Fin g) | 2 ^ g * ‖w498431 Ω y‖ ^ 4 ≤ 2 ^ g *
    (2 ^ g * (N ^ 3 * S))} :=
    isClosed_le (continuous_const.mul (s.w515119.v887515.norm.pow 4))
      continuous_const
  have h1 : 2 ^ g * S ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) :=
    (cl.closure_subset_iff.2 (by rintro _ ⟨a, -, rfl⟩; exact key a)) (w659865 le_rfl x)
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← mul_assoc, pow_succ] at h2
  have h3 := (one_le_pow₀ x1).trans (le_of_mul_le_mul_right h2 (by positivity))
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  by_contra! H
  have : N ≤ 1 := by nlinarith
  have : N ^ 3 ≤ N := pow_le_of_le_one w314287 this (by norm_num)
  nlinarith

end w403962.w732699.w418408.Cone

end

end

section
open w403962.w730371
open Module Matrix
noncomputable section
namespace w403962.w732699.w418408.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w208835 (s : w021954 Ω) (c : ℂ) :
    w530511 (fun t : ℚ => w244397 t) fun a => c * w498431 Ω (w940000 a) := by
  have t := w280147 s (r := 2) two_ne_zero
  have k : ∀ a : Fin 4 → w882018 (Fin g),
      2 ^ Fintype.card (Fin g) * ∏ i, c * w498431 Ω (w940000 (a i - (2 : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : v892385 (Fin g) 2, w244397 (w126535 (w560311 b) (∑ j, a j) : ℚ) * ∏ i,
        c * w498431 Ω (w940000 (a i + w560311 b)) := fun a => by
    have e : 2 • (2 : ℚ)⁻¹ • ∑ j, a j = ∑ j, a j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
    have := w281313 s (r := 2) (m := 4) two_ne_zero (fun _ => 1)
      (by simp) (fun _ => by simp) a ((2 : ℚ)⁻¹ • ∑ j, a j)
      (by simp only [w384830, e])
    simp only [w384830, e, Nat.cast_ofNat] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, this]
  refine ⟨⟨t.add, t.one, fun a => congrArg _ (t.even a), fun a l h => ?_, 0, fun a => ?_⟩, k⟩
  · exact (congrArg _ (t.w443008 a l h)).trans (mul_left_comm _ _ _)
  · simpa only [Pi.zero_apply, zero_add, Nat.cast_ofNat] using k a

theorem w645516 (s : w021954 Ω) {c : ℂ} (h : c ≠ 0) :
    w388622 2 fun a => c * w498431 Ω (w940000 a) := fun a => by
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (s.w023966 even_two two_ne_zero ((2 : ℝ)⁻¹ • w940000 a))
  refine ⟨w560311 b, w184472.2 ⟨(fun i => (b.1 i : ℕ),
    fun i => (b.2 i : ℕ)), ?_⟩, mul_ne_zero h ?_⟩
  · ext i <;> simp [w560311, w817458] <;> ring
  · rw [w456002, w360844, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    rw [w146870, w859355]
    exact right_ne_zero_of_mul hb

theorem w165418 {U : Set ℂ} (hU : IsOpen U) {W : ℂ →
    Matrix (Fin g) (Fin g) ℂ}
    (hW : ∀ i j, Differentiable ℂ fun u => W u i j) (h : ∀ u ∈ U, w021954 (W u)) {τ : ℂ}
      (hτ : τ ∈ U) :
    ∃ D : w340506 (Fin g) → ℂ, Continuous D ∧ ∀ a, HasDerivAt (fun u =>
      w498431 (W u) a) (D a) τ := by
  let Φ : ℂ × (Fin g → ℂ) × (Fin g → ℂ) → ℂ := fun z =>
    w244397 (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * w798998 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((Fin g → ℂ) × (Fin g → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 i j)
      (U ×ˢ Set.univ) := ((hW i j).comp differentiable_fst).differentiableOn
  have w617143 : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have w464246 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (w261537 o (w230902.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 w617143 j)))).mul (w196187 o w w617143 fun z hz => h _ hz.1)
  exact ⟨fun a => fderiv ℂ Φ (τ, w903786 a.1, w903786 a.2) (1, 0),
    (w592955 w464246).comp_continuous
    (f := fun a : w340506 (Fin g) => (τ, w903786 a.1, w903786 a.2)) (by
      fun_prop) fun _ => ⟨hτ, trivial⟩,
    fun a => w033299 w464246 hτ (w903786 a.1, w903786 a.2)⟩

theorem w580758 (d : 4 ∣ r) (z : r ≠ 0) {u : v384566 g}
    (s : w021954 (w681049 u)) :
    Function.Injective (fderiv ℂ (w650741 r) u) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let W : ℂ → Matrix (Fin g) (Fin g) ℂ := fun x => w681049 (u + x • t)
  have w492572 : W 0 = w681049 u := by simp [W]
  have w371869 (i j) (x : ℂ) : HasDerivAt (fun x => W x i j) (t.2 s(i, j)) x := by
    simpa [W, w681049] using ((hasDerivAt_id x).mul_const (t.2 s(i, j))).const_add (u.2 s(i, j))
  have hW (i j) : Differentiable ℂ fun x => W x i j := fun x => (w371869 i j x).differentiableAt
  have o : IsOpen {x : ℂ | w021954 (W x)} :=
    w209297.1.preimage (f := fun x : ℂ => u + x • t) (by fun_prop)
  have m : (0 : ℂ) ∈ {x : ℂ | w021954 (W x)} := show w021954 (W 0) from w492572 ▸ s
  obtain ⟨D, c, hD⟩ := w165418 o hW (fun _ => id) m
  have w950310 (a) : HasDerivAt (fun x : ℂ => Complex.exp (u.1 + x * t.1) * w498431 (W x) a)
      (Complex.exp u.1 * (t.1 * w498431 (w681049 u) a + D a)) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).mul_const t.1).const_add u.1).cexp.fun_mul (hD a)).congr_deriv
      ?_
    simp only [id, zero_mul, add_zero, w492572]
    ring
  have l : HasDerivAt (fun x : ℂ => w650741 r (u + x • t)) 0 0 :=
    ht ▸ (w844319 u s).differentiableAt.hasFDerivAt.hasLineDerivAt t
  have k := w249941 (θ := fun x a =>
    Complex.exp (u.1 + x * t.1) * w498431 (W x) (w940000 a))
    (Filter.mem_of_superset (o.mem_nhds m) fun x hx => w208835 hx _)
    (w645516 m (Complex.exp_ne_zero _)) (fun a =>
      (w950310 _).differentiableAt) fun a ha => by
      obtain ⟨q, rfl⟩ := d
      obtain ⟨b, y, rfl⟩ := w685466 z (b := a) (by
        rw [mul_comm, mul_smul]; exact nsmul_mem ha _)
      have := (hasDerivAt_pi.1 l b).const_mul (w244397 ((y.1 ⬝ᵥ y.2 : ℤ) - w040172
        (w099752 y) (w940000 (w560311 b))))
      rw [Pi.zero_apply, mul_zero] at this
      refine (this.congr_of_eventuallyEq (Filter.mem_of_superset (o.mem_nhds m) fun x hx =>
        ?_)).deriv
      simp only [Set.mem_ofPred_eq]
      rw [w146870, w241873, w250723 hx, mul_left_comm]
      rfl
  have e : (fun a => t.1 * w498431 (w681049 u) a + D a) = fun _ => 0 :=
    Continuous.ext_on (w659865 le_rfl)
      ((s.w515119.v887515.const_mul _).add c) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      exact (mul_eq_zero.1 ((w950310 _).deriv.symm.trans (k a ha))).resolve_left (Complex.exp_ne_zero _))
  have t2 : t.2 = 0 := funext fun i => Sym2.inductionOn i fun i j => (w371869 i j 0).deriv.symm.trans
    (w492968 (c := -t.1) o (fun i j => (hW i j).differentiableOn) (fun _ =>
      id) m
      (fun a _ => by rw [(hD a).deriv, w492572]; linear_combination congrFun e a) i j)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 s.w071314
  have w464435 : W = fun _ => w681049 u := by
    funext x
    ext i j
    simp [W, w681049, t2]
  have w109557 : D a = 0 := by
    have := hD a
    rw [w464435] at this
    exact this.unique (hasDerivAt_const _ _)
  have := congrFun e a
  rw [w109557, add_zero] at this
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right ha) t2

end w403962.w732699.w418408.Cone

end

end
