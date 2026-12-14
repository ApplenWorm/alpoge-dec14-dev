import P.M16529

section

open w403962.w732699
namespace w595962

open MvPolynomial Matrix

theorem w080072 {σ : Type} [Fintype σ] {x : ℝ → σ → ℂ} {x' : σ → ℂ} {t : ℝ}
    (hx : ∀ v, HasDerivAt (fun s => x s v) (x' v) t) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (∑ v, eval (x t) (pderiv v Q) * x' v) t := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p v hp =>
    simp only [map_mul, eval_X]
    convert hp.fun_mul (hx v) using 1
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib,
      Finset.sum_mul]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu.symm]) (by simp), add_comm]
    simp only [Pi.single_eq_same, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun u _ => by ring)

theorem w310208 {σ : Type} {k : ℕ} {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (c : ℂ)
    (x : σ → ℂ) : eval (c • x) Q = c ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ v ∈ d.support, d v = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, e]
  ring

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem w234976 (h : w021954 Ω) (a : w340506 ν) (i : ν) :
    HasDerivAt (fun s : ℂ => ∑' l : ν → ℤ, w244397 ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i =>
      (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ w903786 a.2 + 2 * ((l i : ℂ) + a.1 i) * s))
      (2 * Real.pi * Complex.I * w767398 Ω a (some i)) 0 := by
  obtain ⟨c, c₀, hc⟩ := w141359 h.2
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun s => w244397 (w903786 a.1 ⬝ᵥ w635763 Ω a + 2 * a.1 i * s))
    (w230902.continuous.comp (by fun_prop)).continuousOn
  set f : (ν → ℤ) → ℂ → ℂ :=
    fun l s => w244397 ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ w903786 a.2 + 2 * ((l i : ℂ) + a.1 i) * s) with hf
  have d : ∀ l s, HasDerivAt (f l) (Real.pi * Complex.I * (2 * ((l i : ℂ) + a.1 i) * 1) * f l s)
    s := fun l s =>
    w642243 (((hasDerivAt_id s).const_mul _).const_add _)
  have hu := (w685938 (n := ν)).mul_left
    (B * Real.exp (Real.pi * ((2 * (‖w635763 Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))))
  have bound : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f l s‖ ≤ B * Real.exp (Real.pi *
      ((2 * (‖w635763 Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) * Real.exp (-∑ i, |(l i : ℝ)|) :=
        fun l s hs => by
    have e : f l s = w244397 (w903786 a.1 ⬝ᵥ w635763 Ω a + 2 * a.1 i * s) *
        w244397 ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i =>
          (l i : ℂ)) + 2 • (w635763 Ω a + Pi.single i s))) := by
      rw [hf, ← w928827]
      simp only [w268921 h.1 a fun i => l i, two_smul, dotProduct_add, dotProduct_single]
      congr 1
      ring
    have hs' := hB s (Metric.ball_subset_closedBall hs)
    rw [e, norm_mul, mul_assoc B]
    refine mul_le_mul hs' (w658486 (Y := Ω.map Complex.im) (by
      positivity) (fun y => ?_) (fun u v => ?_)
      (fun u => ?_) l) (norm_nonneg _) ((norm_nonneg _).trans hs')
    · rw [show 2 * (c / 2) = c by ring]
      exact hc y
    · simpa using (half_pos c₀).le
    · refine (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ u).trans
        ((norm_add_le _ _).trans ?_))
      rw [Pi.norm_single]
      exact add_le_add_right (mem_ball_zero_iff.1 hs).le _
  have d' : ∀ l, DifferentiableOn ℂ (f l) (Metric.ball 0 1) := fun l s _ =>
    (d l s).differentiableAt.differentiableWithinAt
  have m : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  convert ((Complex.differentiableOn_tsum_of_summable_norm hu d' Metric.isOpen_ball
    bound).differentiableAt
    (Metric.isOpen_ball.mem_nhds m)).hasDerivAt using 1
  rw [← (Complex.hasSum_deriv_of_summable_norm hu d' Metric.isOpen_ball bound m).tsum_eq, w767398,
    ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [(d l 0).deriv, hf]
  simp only [Option.elim, mul_zero, add_zero]
  ring

theorem w973904 (h : w021954 Ω) (N : ℕ) (a : w340506 ν) (j : Option ν) :
    ∃ (κ : ℂ) (c : ℝ → ℂ) (γ : ℝ → w340506 ν), κ ≠ 0 ∧
    c 0 = 1 ∧ γ 0 = a ∧ ∀ b, HasDerivAt (fun s =>
      c s * v779970 N Ω (γ s) b) (κ * v761929 N Ω a b j) 0 := by
  obtain _ | i := j
  · exact ⟨1, fun s => 1 + s, fun _ => a, one_ne_zero, by simp, rfl, fun b =>
      ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const _⟩
  refine ⟨2 * Real.pi * Complex.I, fun s => w244397 (a.1 i * s), fun s => a + (0, Pi.single i s),
    Complex.two_pi_I_ne_zero, by simp [w922061], by simp, fun b => ?_⟩
  have d := w234976 h (a + w680086 b) i
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal.const_mul (w244397 (w040172 (w680086 b) a)) using 1
  · funext s
    have e : w903786 (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [w903786, Pi.single_apply]
      split_ifs <;> simp
    simp only [v779970, v761929, of_apply, w767398, Option.elim, one_mul, ← tsum_mul_left,
      ← w928827]
    refine tsum_congr fun l => congrArg w244397 ?_
    simp only [w040172, Prod.fst_add, Prod.snd_add, add_zero, w897630, e,
      dotProduct_add, dotProduct_single,
      Pi.add_apply]
    push_cast
    ring
  · simp only [v761929, of_apply]
    ring

theorem w602587 : w628571 := by
  intro g N k Ω Q h hQ Q₀ a j
  obtain ⟨κ, c, γ, w568087, c₀, γ₀, d⟩ := w973904 h N a j
  have e := w080072 (x := fun s => c s • v779970 N Ω (γ s)) d Q
  simp only [w310208 hQ, Q₀, mul_zero, c₀, γ₀, one_smul] at e
  refine mul_left_cancel₀ w568087 ?_
  rw [mul_zero, ← e.unique (hasDerivAt_const _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Height

theorem w637250 {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem w262027 (n : ℤ) (t : ℂ) : w244397 (n * t) = w244397 t ^ n := by
  rw [w244397, w244397, ← Complex.exp_int_mul, mul_left_comm]

theorem w480518 {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}
    (h : w021954 Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : v892385 ν N) :
    ∃ (n : ℤ) (r : v892385 ν M),
      v779970 N Ω (v422919 M l) b = w244397 (1 / M ^ 2) ^ n * w071700 M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, w680086 b = (M : ℝ)⁻¹ • w099752 u :=
    ⟨(j : ℤ) • w881019 b, by
    rw [w881204, w896139, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := w158364 (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show w881019 (0 : v892385 ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : v422919 M l + w680086 b = w680086 r + w099752 q := by
    rw [v422919, hu, ← smul_add, ← w340534, hq, w340534, w896139,
      smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← w881204]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (w881019 r).2 - q.2 ⬝ᵥ
    (w881019 r).1), r, ?_⟩
  rw [w944069 h, w360844, e, w510129 h,
    ← w667545, ← w928827, ← mul_assoc, ← w928827, ← w262027, w071700]
  congr 2
  rw [hu, w881204 r, v422919, w478646,
    w844390, w844390, w699023,
    w699023]
  push_cast
  field_simp
  ring

theorem w692273 : w028547 := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, w568087, hκ⟩ := z.w799957
  choose n r hr using w480518 z.w499241 M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← w262027, w205253 (t := 0) 1 (by
      push_cast; field_simp; ring),
      w922061])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, w568087, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (w637250 fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end w595962

end
