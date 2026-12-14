import P.M80123
import P.M21610

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.J
open Matrix Complex Filter Topology Metric w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.w624951.P
open w581521.W (v592540 v426578 Int v658437 v699051 w748115 w137743 w053045 v200799 w225675 w739545 w056596 w409063 w945785 w278384 w039537 w093127 w921278)
open w581521.v783488 (w122178)
open w581521.w234091.w801962 (w636601 w047497)
open w581521.N.w019269 (w356276)
open MvPolynomial (eval aeval IsHomogeneous)
open w810138.w250134
open w810138 (ex)
variable {D : w063846} {M k : ℕ} {f : w295602 D.n ℝ → ℂ} {x y : w295602 D.n ℝ}

theorem w032414 {g g' J : ℝ} (p : 0 ≤ J) (e : g' * J ^ 2 = g) : √(g ^ k) = J ^ k * √(g' ^ k) := by
  rw [← e, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity), mul_comm]
theorem w191001 (cn : w731612) (h : D.w387038 M k f) {γ} (i : γ ∈ D.w499190 M) (m : y ∈ D.X) : w225675 D k f (v089970 γ y) = w225675 D k f y := by
  rw [W.w225675, W.w225675, h.2 γ i y m, w032414 (norm_nonneg _) (w733844 cn (v783488.w851393.w206181 i) m).2.2, norm_mul, norm_pow, mul_left_comm, mul_assoc]; rfl
theorem w870648 {Z Z' : ℕ} (h : w739545 D Z y) (l : Z ≤ Z') : w739545 D Z' y := ⟨h.1, fun a n => (h.2 a n).trans
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) ((v286093.w716345 h.1).posSemidef.dotProduct_mulVec_nonneg _))⟩
theorem w402969 (ch : N.w722121) (cn : w731612) (w541791 : w383603) (h : D.w387038 3 k f) (u : w854751 D k f) (a : D.w498032) : ∃ C : ℝ, ∀ y ∈ a.set, ‖f y‖ ≤ C := by
  obtain ⟨η, w512593, O, -, o', -, H⟩ := w541791 D 3 a a.K three_pos a.w115587.1 a.w115587.2
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  have cS := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).prod (a.w115587.1.image_of_continuousOn (((ch D).1 _ w350410).1.mono a.w115587.2))
  have w582664 := Set.prod_mono (v715206.v121055 (m := a.m) three_pos w512593) o'
  obtain ⟨C, hC⟩ := cS.exists_bound_of_continuousOn (a1.continuousOn.mono w582664)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cS (f := Θ) fun p hp =>
    let ⟨K, t, ht, l⟩ := (a1 p (w582664 hp)).contDiffAt.exists_lipschitzOnWith
    ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, l⟩
  obtain ⟨C₂, p₂, g2⟩ := w477889 (D := D) cn
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ j, ‖fun i => (a.N j i : ℂ)‖ := ⟨_, rfl⟩
  have w160042 : 0 ≤ A := hA ▸ by positivity
  refine ⟨(|C| + K) * (C₂ * (1 + A) ^ (D.n * 2)) ^ k * ((D.n * 2 * k).factorial * Real.exp 1), fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have z : ∀ j, 0 ≤ (I * t j).im := fun j => by simp [t0 j]
  have b : ‖a.w366591 fun j => I * t j‖ ≤ ‖t‖ * A := by
    rw [hA, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_smul, norm_mul, norm_I, one_mul, norm_real]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm t j) (norm_nonneg _)
  have w570428 := (g2 _ x (a.w115587.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖a.w366591 fun j => I * t j‖ ≤ (1 + A) * (1 + ‖t‖) by nlinarith [norm_nonneg t]) _) p₂)
  have e := a2 x (a.w115587.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => (neg_lt_zero.2 w512593).trans_le (z j)) tr
  have m := v715206.w451526 three_pos z
  have w087246 : ∀ j, ‖(fun j => ex (I * t j / (2 * (3 : ℕ)))) j‖ ≤ Real.exp (-t j) := fun j => by
    rw [show (fun j => ex (I * t j / (2 * (3 : ℕ)))) j = exp (-(Real.pi * t j / 3) : ℝ) from congrArg exp (by
      push_cast; linear_combination Real.pi * t j / 3 * I_mul_I), norm_exp_ofReal]
    exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (t0 j)])
  generalize (fun j => ex (I * t j / (2 * (3 : ℕ)))) = q at e m w087246
  have n1 : ‖Θ (q, D.co D.y₀ x)‖ ≤ (|C| + K) * Real.exp (-‖t‖) := by
    rcases isEmpty_or_nonempty (Fin a.m) with _ | _
    · rw [Subsingleton.elim t 0, norm_zero, neg_zero, Real.exp_zero, mul_one]
      exact (hC _ ⟨m, x, hx, rfl⟩).trans ((le_abs_self C).trans (le_add_of_nonneg_right K.2))
    obtain ⟨j, hj⟩ := Finite.exists_max t
    have m' : (Function.update q j 0, D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
      ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 (w215508 (‖·‖ ≤ 1)
        (fun i => (norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 m)) (by simp) j)), x, hx, rfl⟩
    have d : dist q (Function.update q j 0) ≤ ‖q j‖ := (dist_pi_le_iff (norm_nonneg _)).2 fun i => by
      rcases eq_or_ne i j with rfl | n
      exacts [by simp, by simp [Function.update_of_ne n]]
    have := hK.dist_le_mul (q, D.co D.y₀ x) ⟨m, x, hx, rfl⟩ _ m'
    rw [a3 u _ (w582664 m') ⟨j, Function.update_self ..⟩, dist_zero_right, dist_prod_same_right] at this
    exact this.trans (mul_le_mul (le_add_of_nonneg_left (abs_nonneg C)) (d.trans ((w087246 j).trans (Real.exp_le_exp.2 (neg_le_neg
      ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i => (Real.norm_of_nonneg (t0 i)).trans_le (hj i)))))) dist_nonneg (by positivity))
  have w074350 := mul_le_mul_of_nonneg_right ((div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (1 + ‖t‖) (by positivity)
    (D.n * 2 * k))) (Real.exp_pos (-‖t‖)).le
  rw [mul_assoc (_ : ℝ), ← Real.exp_add, add_neg_cancel_right] at w074350
  rw [← e, norm_mul, norm_pow]
  refine (mul_le_mul n1 (pow_le_pow_left₀ (norm_nonneg _) w570428 k) (by positivity) (by positivity)).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_left w074350 (by positivity)))
  generalize 1 + A = u, 1 + ‖t‖ = v, |C| + K = w
  ring
theorem w541395 (ch : N.w722121) (cn : w731612) (w541791 : w383603) (w321856 : v715206.w546966) (h : D.w387038 3 k f) (u : w854751 D k f) :
    BddAbove (w225675 D k f '' D.X) := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨𝒞, f1, f2, -⟩ := w321856 D 3 three_pos dvd_rfl
  choose C hC using w402969 ch cn w541791 h u
  obtain ⟨C', hC'⟩ := (f1.image C).bddAbove
  refine ⟨C', Set.forall_mem_image.2 fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  rw [← w191001 cn h i m]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (norm_nonneg _)
    (c0 _ (w893910 (v783488.w851393.w206181 i) m)).2.1))).trans ((hC a _ q).trans (hC' ⟨a, ha, rfl⟩))

theorem w497739 (W : Submodule ℝ (w295602 D.n ℝ)) (h : ∀ x ∈ W, x ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp D.y₀, ad D.L ℝ v *ᵥ x ∈ W) : W = ⊥ := by
  let S : Submodule ℝ (w295602 D.n ℝ) := ⨅ x ∈ W, W.comap (ad D.L ℝ x).mulVecLin
  have ms : ∀ v, v ∈ S ↔ ∀ x ∈ W, ad D.L ℝ v *ᵥ x ∈ W := fun v => by
    simp only [S, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, w605519 v, neg_mem_iff]
  have u : IsUnit (w825663 D.L ℝ).det := (w084195 D.mem).isUnit
  have w253539 := (ms _).1 ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S D.y₀).1 fun φ q => by
    obtain ⟨z, hz⟩ : ∃ z, ∀ v, φ v = z ⬝ᵥ w825663 D.L ℝ *ᵥ v := ⟨(fun i => φ (Pi.single i 1)) ᵥ* (w825663 D.L ℝ)⁻¹, fun v => by
      rw [dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ u, vecMul_one]
      conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (mul_comm _ _)⟩
    have sk : ∀ a b c, a ⬝ᵥ w825663 D.L ℝ *ᵥ ad D.L ℝ b *ᵥ c = -((ad D.L ℝ b *ᵥ a) ⬝ᵥ w825663 D.L ℝ *ᵥ c) := fun a b c => by
      rw [mulVec_mulVec, eq_neg_of_add_eq_zero_right (w650301 b), neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose]
    have w419095 : ∀ a b, a ⬝ᵥ w825663 D.L ℝ *ᵥ b = b ⬝ᵥ w825663 D.L ℝ *ᵥ a := fun a b => by rw [w891079, w891079, trace_mul_comm]
    have e : w825663 D.L ℝ * (ad D.L ℝ D.y₀ * ad D.L ℝ z * ad D.L ℝ D.y₀) = 0 := w307637 fun a b => by
      have := (Submodule.mem_dualAnnihilator φ).1 q _ ((ms (ad D.L ℝ (ad D.L ℝ D.y₀ *ᵥ b) *ᵥ ad D.L ℝ D.y₀ *ᵥ a)).2 fun x m => by
        rw [w343292, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
        exact sub_mem ((h _ ((h x m).2 _ ⟨a, rfl⟩)).2 _ ⟨b, rfl⟩) ((h _ ((h x m).2 _ ⟨b, rfl⟩)).2 _ ⟨a, rfl⟩))
      rw [hz, sk, neg_eq_zero, w419095] at this
      simp only [← mulVec_mulVec, zero_mulVec, dotProduct_zero]
      rw [sk, w605519 z, mulVec_neg, dotProduct_neg, this, neg_neg]
    rw [((isUnit_iff_isUnit_det _).2 u).mul_right_eq_zero] at e
    rw [hz, w891079, ← neg_eq_zero, ← trace_neg, ← mul_neg, ← D.mem.1, pow_succ, ← mul_assoc, trace_mul_comm, pow_two, ← mul_assoc,
      ← mul_assoc, e, zero_mul, trace_zero])
  refine eq_bot_iff.2 fun x m => by_contra fun n => ((v286093.w716345 (w350410 (D := D))).dotProduct_mulVec_pos n).ne' ?_
  have m' : L.w178655 D.L D.y₀ *ᵥ x ∈ W := by
    rw [L.w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem m (W.smul_mem _ (w253539 _ (w253539 x m)))
  have := (h _ (add_mem m m')).1
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, (h _ m).1, (h _ m').1, w891079, trace_mul_comm, ← w891079] at this
  rw [star_trivial, v286093.w928618]
  linarith
theorem w139522 (cn : w731612) (tr : w975152) (w379032 : w584338) (nd : w278384) {D₀ : w063846} (s₀ : v699051 D₀) (n : ℕ) : ∃ c : ℕ, ∀ (D : w063846) ι (X Z k : ℕ) f, v699051 D →
    D.n ≤ n → w748115 D₀ D ι X X → 0 < k → f ∈ D.w414667 → (∀ y ∈ D.X, w225675 D k f y ≤ 1) → ∀ x, w739545 D Z x →
      ∃ y, w739545 D ((X + 2) ^ c) y ∧ w225675 D k f x ≤ (X + Z + 2) ^ (c * k) * w225675 D k f y := by
  suffices H : ∀ m, ∃ c : ℕ, ∀ (D : w063846) ι (X Z k : ℕ) f, v699051 D → D.n = m → w748115 D₀ D ι X X → 0 < k → f ∈ D.w414667 →
      (∀ y ∈ D.X, w225675 D k f y ≤ 1) → ∀ x, w739545 D Z x →
        ∃ y, w739545 D ((X + 2) ^ c) y ∧ w225675 D k f x ≤ (X + Z + 2) ^ (c * k) * w225675 D k f y by
    choose c hc using H
    obtain ⟨e, he⟩ := Finite.exists_le fun m : Fin (n + 1) => c m
    refine ⟨e, fun D ι X Z k f a b d p q r x t => (hc _ D ι X Z k f a rfl d p q r x t).imp fun y o => ?_⟩
    have l : c D.n ≤ e := he ⟨_, Nat.lt_succ_of_le b⟩
    exact ⟨w870648 o.1 (Nat.pow_le_pow_right (by omega) l), o.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_cast; omega) (Nat.mul_le_mul_right _ l)) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))⟩
  intro m
  by_cases q : ∃ (D₁ : w063846) (ι₁ : _) (X₁ : ℕ), v699051 D₁ ∧ D₁.n = m ∧ w748115 D₀ D₁ ι₁ X₁ X₁
  swap
  · exact ⟨0, fun D ι X _ _ _ a b d => (q ⟨D, ι, X, a, b, d⟩).elim⟩
  obtain ⟨D₁, ι₁, X₁, s₁, rfl, b₁⟩ := q
  have fx : w409063 D₁ 1 = D₁.X := Set.ext fun y => and_iff_left (one_mulVec y)
  obtain ⟨c, hc⟩ := nd D₁ 1 1 ⟨⟨by simp, by simp⟩, by simp⟩ (mul_one _) (one_mulVec _) (fun W h => w497739 W fun x m =>
    ⟨(h x m).2.1, fun v p => (h x m).2.2 v p (one_mulVec v)⟩) (fun z => s₁.1 (by rw [← one_mulVec D₁.y₀, z, zero_mulVec]))
    (mul_one _) (by simp)
  refine ⟨c, fun D ι X Z k f a b d p o r x t => ?_⟩
  obtain ⟨g, w344810, -⟩ := w379032 D₀ D₁ ι₁ D ι _ _ _ _ s₀ s₁ a b₁ d b.symm
  obtain ⟨t1, -, -, t2, j, w630743, -, w367541, -⟩ := tr D₁ D g w344810
  obtain ⟨_, _, c0, -⟩ := (cn D₁).2.2.2.2
  have w271445 : ∀ y ∈ D₁.X, j y ≠ 0 := fun y m z => (c0 y m).1.ne' (by rw [← (w367541 y m).1, z]; simp)
  have e : ∀ y ∈ D₁.X, w225675 D₁ k (fun y => f (g *ᵥ y) / j y ^ k) y = w225675 D k f (g *ᵥ y) := fun y m => by
    rw [W.w225675, W.w225675, w032414 (norm_nonneg _) ((mul_comm _ _).trans (w367541 y m).1), norm_div, norm_pow, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 (w271445 y m)))]
  obtain ⟨x, m, rfl⟩ := t1.surjOn t.1
  rw [fx] at hc
  obtain ⟨y, m', w087246, w105579⟩ := hc D g X Z k _ a w344810 (fun ω q => Submodule.subset_span ⟨1, by simp [w137743], ext_iff_mulVec.2 fun v => by
    obtain ⟨v, rfl⟩ := (Submodule.eq_top_of_finrank_eq (S := LinearMap.range g.mulVecLin)
      (w344810.1.trans (w344810.2.1.trans (Module.finrank_fin_fun ℝ).symm))).ge (Submodule.mem_top (x := v))
    rw [w093127, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec, mulVecLin_apply, mulVec_mulVec, q, Matrix.mul_one]⟩)
    d.2.2.2.2.1 p (w065635 ((t2 f).1 o.1) w630743.1 w271445 k) (fun y m => (e y m).trans_le (r _ (t1.mapsTo m))) x m t
  exact ⟨_, w087246, e x m ▸ e y m' ▸ w105579⟩

theorem w623496 (w142267 : w810138.w456837) (n : ℕ) : ∃ C : ℕ, ∀ e ≤ n, ∀ m : ℕ, ∃ E : Finset (Fin e → ℂ), ↑E ⊆ ball (0 : Fin e → ℂ) 1 ∧
    E.card ≤ C * (m + 1) ^ e ∧ ∀ (f : (Fin e → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f (ball 0 1) → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ ball 0 1, ‖f x‖ ≤ s) → ∀ x, ‖x‖ ≤ 1 / 4 → ‖f x‖ ≤ s * (1 / 2) ^ m := by
  choose C hC using fun e => w142267 e (ball 0 1) (closedBall 0 (1 / 2)) (fun x => max (1 / 2) (2 * ‖x‖)) isOpen_ball
    (isCompact_closedBall _ _) (closedBall_subset_ball one_half_lt_one) (by fun_prop) fun _ _ => lt_max_of_lt_left one_half_pos
  obtain ⟨c, hc⟩ := Finite.exists_le fun e : Fin (n + 1) => C e
  refine ⟨c, fun e l m => (hC e m).imp fun E ⟨a, b, h⟩ => ⟨a, b.trans (Nat.mul_le_mul_right _ (hc ⟨e, Nat.lt_succ_of_le l⟩)),
    fun f s d z q x p => ?_⟩⟩
  have s0 := (norm_nonneg _).trans (q 0 (mem_ball_self one_pos))
  have : ∀ j : ℕ, (∀ x ∈ ball 0 1, ‖f x‖ ≤ s * 2 ^ j * max (1 / 2) (2 * ‖x‖) ^ m) →
      ‖f x‖ ≤ s * 2 ^ 0 * max (1 / 2) (2 * ‖x‖) ^ m := fun j => by
    induction j with
    | zero => exact fun h => h x (mem_ball_zero_iff.2 (by linarith))
    | succ j ih => exact fun r => ih fun y o => (le_total ‖y‖ (1 / 2)).elim (fun l => (h f _ d z r y
        (mem_closedBall_zero_iff.2 l)).trans_eq (by ring)) fun l => (q y o).trans (by
          rw [mul_assoc]
          exact le_mul_of_one_le_right s0 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
            (one_le_pow₀ (le_max_of_le_right (by linarith)))))
  have := this m fun y o => (q y o).trans (by
    rw [mul_assoc, ← mul_pow]
    exact le_mul_of_one_le_right s0 (one_le_pow₀ (by linarith [le_max_left (1 / 2) (2 * ‖y‖)])))
  rwa [pow_zero, mul_one, max_eq_left (by linarith)] at this
theorem w181628 (N l : ℕ) : l ^ N ≤ (N + 1) ^ N * 2 ^ l :=
  (Nat.pow_le_pow_left ((Nat.lt_mul_div_succ l N.succ_pos).le.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)) N).trans (by
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ N.le_succ).trans (Nat.div_mul_le_self _ _))))
theorem w773538 (cn : w731612) (w193343 : w738794) (m : x ∈ D.X) (m' : y ∈ D.X) : w225675 D k f x = ‖w321856 D k f y x‖ * √(w687699 D x y ^ k) := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have a := (c0 y m').1
  have b := norm_pos_iff.2 ((w193343 D y m').2.2.1 x m).2.1
  have := w032414 (k := k) b.le (div_mul_cancel₀ (v376252 D x * v376252 D y) (pow_pos b 2).ne')
  rw [mul_pow, Real.sqrt_mul' _ (by positivity)] at this
  rw [W.w225675, w321856, norm_div, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_mul_eq_mul_div, mul_assoc, w687699,
    ← this, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
theorem v807956 (cn : w731612) (w193343 : w738794) {c c' m : ℕ} (nu : ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < w687699 D x y ∧ w687699 D x y * (1 + v974390 D y x / c) ≤ 1 ∧
    1 ≤ w687699 D x y * (1 + v974390 D y x) ^ c) {β χ} (h : w151962 c' D 1 y (d := v426578 D) β χ) (o : f ∈ D.w414667) (b : ∀ x ∈ D.X, w225675 D k f x ≤ 1)
    (g : ∀ s : ℝ, DifferentiableOn ℂ (fun a => w321856 D k f y (χ a)) (ball 0 1) → (∀ a ∈ ball 0 1, ‖w321856 D k f y (χ a)‖ ≤ s) →
      ∀ a, ‖a‖ ≤ 1 / 4 → ‖w321856 D k f y (χ a)‖ ≤ s * (1 / 2) ^ m) (hx : x ∈ D.X) (q : c' * v974390 D x y ≤ 1 / 16) :
    w225675 D k f x ≤ (2 ^ c) ^ k * (1 / 2) ^ m := by
  have z := mem_ball_self (x := (0 : Fin (v426578 D) → ℂ)) one_pos
  have hy : y ∈ D.X := h.w069986.1 ▸ (h.pt 0 z).1.1
  have d0 : ∀ x, 0 ≤ v974390 D y x := fun x => (v286093.w716345 hy).posSemidef.dotProduct_mulVec_nonneg _
  have r1 : ∀ x ∈ D.X, w687699 D x y ^ k ≤ 1 := fun x m => pow_le_one₀ (nu x m y hy).1.le ((le_mul_of_one_le_right (nu x m y hy).1.le
    (le_add_of_nonneg_right (div_nonneg (d0 x) c.cast_nonneg))).trans (nu x m y hy).2.1)
  obtain ⟨a, ha, rfl⟩ := h.w069986.2 x ⟨hx, one_mulVec x⟩ (by rw [((w193343 D y hy).2.2.1 x hx).2.2.1]; linarith)
  have n := ((h.pt a ha).2.2 0 z).1
  rw [sub_zero, h.w069986.1] at n
  obtain ⟨φ, p1, p2⟩ := ((w193343 D y hy).1 _).1 ((w902096 D).mul_mem o ((w902096 D).pow_mem (w006277 cn (w595371 D y)) k)).1
  rw [w773538 cn w193343 hx hy]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (r1 _ hx))).trans (g _ (((p1.comp β.differentiableOn fun a m =>
    ⟨_, (h.pt a m).1.1, (h.pt a m).2.1⟩).mul_const _).congr fun a m => (div_eq_mul_inv _ _).trans (congrArg (· * _)
      ((p2 _ (h.pt a m).1.1).trans (congrArg φ (h.pt a m).2.1)))) (fun a m => ?_) a (abs_le_of_sq_le_sq' (by linarith) (by norm_num)).2)
  have m' := (h.pt a m).1.1
  have d1 := ((h.pt 0 z).2.2 a m).2
  rw [h.w069986.1, zero_sub, norm_neg] at d1
  have e := (w773538 cn w193343 m' hy).symm.trans_le (b _ m')
  have w575353 := (nu _ m' y hy).1
  have r2 := one_le_pow₀ ((nu _ m' y hy).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg zero_le_one (d0 _))
    (show _ ≤ (2 : ℝ) by nlinarith [mem_ball_zero_iff.1 m, norm_nonneg a]) c) w575353.le)) (n := k)
  refine (le_mul_of_one_le_right (norm_nonneg _) r2).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
    (pow_le_of_le_one (by positivity) (r1 _ m') two_ne_zero)) (norm_nonneg _)).trans e)
theorem w218992 (cn : w731612) (h : D.w387038 3 k f) (b : BddAbove (w225675 D k f '' D.X)) (m : x ∈ D.X) (n : f x ≠ 0) : ∃ a : ℂ,
    D.w387038 3 k (a • f) ∧ (∀ y ∈ D.X, w225675 D k (a • f) y ≤ 1) ∧ ∃ y ∈ D.X, 1 / 2 < w225675 D k (a • f) y := by
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have l := fun y m => le_csSup b ⟨y, m, rfl⟩
  have p := (mul_pos (norm_pos_iff.2 n) (Real.sqrt_pos.2 (pow_pos (c0 x m).1 k))).trans_le (l x m)
  obtain ⟨_, ⟨y, q, rfl⟩, r⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨x, m⟩) (half_lt_self p)
  generalize sSup (w225675 D k f '' D.X) = S at l p r
  have e : ∀ y, w225675 D k ((S : ℂ)⁻¹ • f) y = w225675 D k f y / S := fun y => by
    rw [W.w225675, W.w225675, Pi.smul_apply, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg p.le, mul_assoc, div_eq_inv_mul]
  exact ⟨(S : ℂ)⁻¹, ⟨(w902096 D).smul_mem h.1 _, fun γ i y m => by simp only [Pi.smul_apply, smul_eq_mul, h.2 γ i y m]; ring⟩,
    fun y m => (e y).trans_le ((div_le_one p).2 (l y m)), y, q, ((lt_div_iff₀ p).2 (by linarith)).trans_eq (e y).symm⟩
theorem w408740 {A : ℝ} {a b c K : ℕ} (p : 0 ≤ A) (h : A ≤ 2 ^ a) (q : 0 < K) :
    A ^ (c * K) * ((2 ^ b) ^ K * (1 / 2) ^ ((a * c + b + 1) * K)) ≤ 1 / 2 := by
  have : A ^ c * (2 ^ b * (1 / 2) ^ (a * c + b + 1)) ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p h c)
    (by positivity)).trans_eq (by rw [← pow_mul, ← mul_assoc, ← pow_add, pow_succ, ← mul_assoc, ← mul_pow]; norm_num)
  rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  exact (pow_le_of_le_one (by positivity) (this.trans one_half_lt_one.le) q.ne').trans this
theorem w615611 {j S c m e n l k V : ℕ} (a : e ≤ n) (b : j ≤ S * (m + 1) ^ e) (d : m + 1 ≤ c * l * (k + 1)) (h : 2 ^ l ≤ V * (k + 1)) :
    j ^ 2 ≤ S ^ 2 * (c * (2 * n + 1)) ^ (2 * n) * V * (k + 1) ^ (2 * e + 1) :=
  calc j ^ 2 ≤ (S * ((c * l) ^ n * (k + 1) ^ e)) ^ 2 := Nat.pow_le_pow_left (b.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left d e).trans
        ((mul_pow _ _ _).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero fun z => by simp [z] at d) a)))))) 2
    _ = S ^ 2 * c ^ (2 * n) * (k + 1) ^ (2 * e) * l ^ (2 * n) := by generalize k + 1 = u; ring
    _ ≤ _ := (Nat.mul_le_mul_left _ ((w181628 _ _).trans (Nat.mul_le_mul_left _ h))).trans_eq (by
      generalize k + 1 = u, 2 * n + 1 = v; ring)

theorem w468044 (ch : N.w722121) (lv : F.w249175) (w924829 : F.w311857) (cn : w731612) (w541791 : w383603) (w236842 : w671498) (co : v715206.w546966) (w142267 : w810138.w456837) : w530621 := by
  intro tr w193343 _ nu hl w379032 w456816 w685942 nd w794211 w130284 D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := w139522 cn tr w379032 nd s₀ n
  obtain ⟨c₂, -, H₂⟩ := nu n
  obtain ⟨c₃, p₃, H₃⟩ := hl n
  obtain ⟨c₄, H₄⟩ := w456816 n
  obtain ⟨w319233, w914293⟩ := w685942 n
  obtain ⟨c₆, w143460⟩ := w794211 n
  obtain ⟨w114470, w715908⟩ := w130284 n
  obtain ⟨w509120, w474947⟩ := w623496 w142267 n
  obtain ⟨w268302, w519930⟩ : w497977 fun W => W + (W + 3) ^ w319233 := by pb
  obtain ⟨e, he⟩ : w497977 fun V => ((V + 1 + (V ^ c₁ + 4 * c₃)) ^ w114470 * w509120) ^ 2 * ((w268302 * c₁ + c₂ + 2) * ((V + (V + 1) ^ c₄) ^ c₆ + 1) *
    (2 * n + 1)) ^ (2 * n) * (2 * (V + ((V + (V + 1) ^ c₄) ^ c₆ + 1))) := by pb
  refine ⟨e, fun D ι X k j f w233073 hn w910061 a li => le_trans ?_ (Nat.mul_le_mul_right _ (he (X + 2) (by omega)))⟩
  have dt := w910061.2.2.2.2.1
  have w674330 : D.v463352 D 1 := (show w430843 (1 : w473129 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one) ▸
    (lv D 3).2 1 (v783488.w851393.w206181 (D.w499190 3).one_mem)
  have w807418 : ∀ B, 0 < B → w921278 B (1 : w427199 D.n ℚ) := fun B p => ⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> simp⟩
  have l1 : w816164 D (D.w499190 3) 1 := ⟨le_rfl, by simp, by simp⟩
  obtain ⟨y₁, -, t₁, -⟩ := H₄ D X hn w233073 dt 1 1 _ w674330 (w807418 1 one_pos) (w035235.ge w350410)
  beta_reduce
  obtain ⟨u₀, u1, w780697, w991243⟩ := w143460 D X hn w233073 dt _ ((X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1) y₁ 1 0 t₁
    (le_add_right (congrArg (· ^ c₆) (add_right_comm _ _ _)).le) (by simp) (by simp)
  have w456038 : 1 < (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 := Nat.succ_lt_succ (by positivity)
  generalize (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 = k₀ at u1 w780697 w991243 w456038 ⊢
  have u4 : u₀ y₁ ≠ 0 := fun z => by
    have := w991243 y₁ ⟨t₁.1, by rw [sub_self, zero_dotProduct]; positivity⟩
    have q := one_lt_pow₀ ((Nat.one_lt_cast (α := ℝ)).2 w456038) three_ne_zero
    simp only [z, zero_mul, zero_div, ContinuousLinearMap.zero_apply, sub_zero, zero_sub, norm_neg, norm_one] at this
    exact this.not_gt ((div_lt_one (one_pos.trans q)).2 q)
  have w801816 := w236842 D k₀ u₀ (by omega) ⟨c₆ ^ 2, fun y m => by
    rw [← Real.sq_sqrt (show 0 ≤ v376252 D y ^ k₀ from pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (w780697 y m) 2⟩
  obtain ⟨s, s1, s2⟩ := w715908 D X hn w233073 dt _ 1 ((X + 2) ^ c₁ + 4 * c₃) l1
  have : ∀ p ∈ D.X, ∃ β χ, w151962 c₃ D 1 p (d := v426578 D) β χ := fun p m => by
    obtain ⟨d, -, e, h⟩ := H₃ D hn 1 p ⟨⟨⟨by simp, by simp⟩, by simp⟩, mul_one _, one_mulVec _, m⟩
    obtain rfl := e rfl
    exact h
  choose! β χ hc using this
  have en : v426578 D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  have w247127 := Nat.lt_pow_succ_log_self one_lt_two (X + (k + k₀) + 2)
  have w187560 := Nat.pow_log_le_self 2 (X + (k + k₀) + 1).succ_ne_zero
  generalize Nat.log 2 (X + (k + k₀) + 2) = l at w247127 w187560
  have K0 : 0 < k + k₀ := by omega
  obtain ⟨E, -, e2, w694113⟩ := w474947 _ en (((l + 1) * w268302 * c₁ + c₂ + 1) * (k + k₀))
  refine w615611 (l := l + 1) en (le_trans (not_lt.1 fun lt => ?_) ((Nat.mul_le_mul (s1.trans_eq (congrArg (· ^ w114470) (by ring))) e2).trans_eq
    (mul_assoc _ _ _).symm)) (((Nat.add_le_add_left K0 _).trans_eq (add_one_mul _ _).symm).trans ((Nat.mul_le_mul
      (show _ ≤ (w268302 * c₁ + c₂ + 2) * (l + 1) by nlinarith [Nat.zero_le (c₂ * l)]) (show _ ≤ k₀ * (k + 1) by nlinarith)).trans_eq
        (by ring))) (by rw [pow_succ]; nlinarith [Nat.zero_le (X * k), Nat.zero_le (k₀ * k)])
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent ℂ fun i (p : s × E) => f i (χ p.1.1.2 p.2) =>
    lt.not_ge (by simpa using q.fintype_card_le_finrank)
  have g : D.w387038 3 k fun x => ∑ i, u i * f i x := w484330.1 (w724403 (fun i => w430874 le_rfl (a i)) u)
  obtain ⟨x₀, m₀, n₀⟩ : ∃ x ∈ D.X, (∑ i, u i * f i x) * u₀ x ≠ 0 := by
    by_contra! z
    exact (w403806 w924829 _ g.1 _ u1.1 z).elim (fun q => hi (Fintype.linearIndependent_iff.1 li u (funext fun x =>
      (Finset.sum_apply _ _ _).trans (q _ x.2)) i)) fun q => u4 (q _ t₁.1)
  obtain ⟨z, f1, f2, x, m, w207706⟩ := w218992 cn (w186267 g u1) (w541395 ch cn w541791 co (w186267 g u1) (v715206.w565299 w541791 three_pos g w801816)) m₀ n₀
  have v0 : ∀ p ∈ s, ∀ a ∈ E, (z • fun x => (∑ i, u i * f i x) * u₀ x) (χ p.2 a) = 0 := fun p o a o' => mul_eq_zero_of_right _
    (mul_eq_zero_of_left ((Finset.sum_apply _ _ _).symm.trans (congrFun hu (⟨p, o⟩, ⟨a, o'⟩))) _)
  generalize (z • fun x => (∑ i, u i * f i x) * u₀ x) = F at f1 f2 w207706 v0
  obtain ⟨y, t, q⟩ := H₁ D ι X _ _ F w233073 hn w910061 K0 f1.1 f2 x (by_contra fun w408590 => (w207706.trans_le (w914293 D X hn w233073 dt _ 1 1 1 _ 1 F l1 w674330
    (mul_one _) (w807418 1 one_pos) K0 (w430874 le_rfl f1) (fun y m => f2 y m.1) x (w035235.ge m) w408590)).not_gt (by
      rw [Nat.cast_one]; linarith [Real.exp_neg_one_lt_d9]))
  obtain ⟨γ, i, p, hp, -, -, cl⟩ := s2 1 y w674330 (w807418 _ (by omega)) (w035235.ge t.1).2 (w870648 t (Nat.le_add_right _ _))
  have := v807956 cn w193343 (fun x m y m' => let h := H₂ D hn x m y m'; ⟨h.1, h.2.1, h.2.2.1⟩) (hc _ cl.1) f1.1 f2 (fun r d => w694113 _ r d
    fun a o => by rw [w321856, v0 p hp a o, zero_mul, zero_div]) (w893910 (v783488.w851393.w206181 i) t.1)
      ((mul_le_mul_of_nonneg_left cl.2 c₃.cast_nonneg).trans (by
        have : (1 : ℝ) ≤ c₃ := Nat.one_le_cast.2 p₃
        have := Nat.cast_nonneg (α := ℝ) ((X + 2) ^ c₁)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith))
  rw [w191001 cn f1 i t.1] at this
  refine (w207706.trans_le (q.trans (mul_le_mul_of_nonneg_left this (by positivity)))).not_ge (w408740 (by positivity) ?_ K0)
  rw [pow_mul]
  exact_mod_cast le_trans (by beta_reduce; rw [show X + (k + k₀) + 2 + 3 = X + 1 + 1 + (k + k₀) + 1 + 2 by ring]; omega)
    ((w519930 (X + (k + k₀) + 2) (by omega)).trans (Nat.pow_le_pow_left w247127.le _))

end w581521.w926680.J
