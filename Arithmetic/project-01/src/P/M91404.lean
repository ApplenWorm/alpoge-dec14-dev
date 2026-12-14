import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M12958
import P.M18569
import P.M29018
import P.M13168
import P.M44975
import P.M96908

namespace w309431.B.G

open Filter Topology Metric MvPolynomial Asymptotics
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem w860470 {A : Finset E} {r : E → ℝ} {q : E → E → ℂ} {T : Set E} (w575353 : ∀ a, 0 < r a)
    (w464246 : ∀ a, ∀ w ∈ closedBall a (3 * r a), AnalyticAt ℂ (q a) w ∧ ∃ᶠ z in 𝓝 w, q a z ≠ 0)
    (w511153 : ∀ z, ∃ l ∈ T, ∃ a ∈ A, z + l ∈ ball a (r a)) :
    ∃ L : ℕ, ∀ (D : ℕ) (H : E → ℂ) (G : E → E → ℂ), (∀ l ∈ T, ∀ w, H (w + l) = H w) →
      (∀ a, ∀ w ∈ closedBall a (3 * r a), AnalyticAt ℂ (G a) w ∧ (q a w ≠ 0 → G a w = q a w ^ D * H w)) →
      (∀ a ∈ A, (fun y => G a (a + y)) =O[𝓝 0] fun y => ‖y‖ ^ (L * D + 1)) →
        ∀ a ∈ A, ∀ w ∈ closedBall a (r a), G a w = 0 := by
  have := FiniteDimensional.proper ℂ E
  have s₁ (a) : closedBall a (r a) ⊆ closedBall a (3 * r a) :=
    closedBall_subset_closedBall (by linarith [w575353 a])
  have s₂ (a) : closedBall a (2 * r a) ⊆ ball a (3 * r a) := closedBall_subset_ball (by linarith [w575353 a])
  have key : ∀ a ∈ A, ∀ᶠ δ : ℝ in 𝓝 0, ∀ w ∈ closedBall a (2 * r a), 0 ≤ δ → ∀ (D : ℕ) (H : E → ℂ)
      (G : E → E → ℂ) (m : ℝ), (∀ l ∈ T, ∀ w, H (w + l) = H w) → (∀ a, ∀ w ∈ closedBall a (3 * r a),
        AnalyticAt ℂ (G a) w ∧ (q a w ≠ 0 → G a w = q a w ^ D * H w)) →
      (∀ b ∈ A, ∀ w ∈ closedBall b (r b), ‖G b w‖ ≤ m) → δ ^ D * ‖G a w‖ ≤ m := fun a _ => by
    refine (isCompact_closedBall a _).eventually_forall_of_forall_eventually fun w hw => ?_
    obtain ⟨l, t, b, m, o⟩ := w511153 w
    obtain ⟨a₁, a₂⟩ := w464246 a w (ball_subset_closedBall (s₂ a hw))
    obtain ⟨b₁, b₂⟩ := w464246 b _ (s₁ b (ball_subset_closedBall o))
    have w344057 : AnalyticAt ℂ (· + l) w := analyticAt_id.add analyticAt_const
    have b₃ : AnalyticAt ℂ (fun z => q b (z + l)) w := b₁.comp (f := (· + l)) w344057
    have b₄ : ∃ᶠ z in 𝓝 w, q b (z + l) ≠ 0 := by
      rwa [← map_add_right_nhds, frequently_map] at b₂
    obtain ⟨c, c₁, c₂⟩ : ∃ c : ℂ, ‖c * q a w ^ 2‖ < 1 ∧ c ≠ 0 :=
      ((((continuous_mul_const _).norm.tendsto' 0 0 (by simp)).eventually_lt_const one_pos).filter_mono
        (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin |>.exists
    obtain ⟨δ, d₀, d⟩ := w146405 (analyticAt_const.mul (a₁.mul b₃))
      ((w679348 a₁ b₃ a₂ b₄).mono fun z h => mul_ne_zero c₂ h)
      (U := {z | z ∈ ball a (3 * r a) ∧ z + l ∈ ball b (r b) ∧ ‖c * q a z ^ 2‖ < 1})
      (Eventually.and (isOpen_ball.mem_nhds (s₂ a hw)) ((w344057.continuousAt.eventually (isOpen_ball.mem_nhds o)).and
        (((a₁.continuousAt.tendsto.pow 2).const_mul c).norm.eventually_lt_const c₁)))
    rw [nhds_prod_eq]
    refine ((eventually_le_nhds d₀).prod_mk d).mono fun x h x₀ D H G n p g k => ?_
    refine le_trans (by gcongr; exact h.1) (h.2 (G a) D n
      (fun z u => (g a z (ball_subset_closedBall u.1)).1) fun z u y => ?_)
    have y' := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 y).2
    have e := k b m _ (ball_subset_closedBall u.2.1)
    rw [(g b _ (s₁ b (ball_subset_closedBall u.2.1))).2 y'.2, p l t] at e
    rw [(g a z (ball_subset_closedBall u.1)).2 y'.1]
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (n := D) (norm_nonneg _) u.2.2.le)).trans e)
    simp only [Pi.mul_apply, norm_mul, norm_pow]
    ring
  obtain ⟨L, hL⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).eventually ((eventually_all_finset A).2 key)).exists
  refine ⟨L, fun D H G p g o b hb => ?_⟩
  choose z z₁ z₂ using fun a => (isCompact_closedBall a (r a)).exists_isMaxOn (f := fun w => ‖G a w‖)
    (nonempty_closedBall.2 (w575353 a).le) fun w h => (g a w (s₁ a h)).1.continuousAt.norm.continuousWithinAt
  obtain ⟨a, ha, w382937⟩ := A.exists_max_image (fun a => ‖G a (z a)‖) ⟨b, hb⟩
  have w236842 : ∀ b ∈ A, ∀ w ∈ closedBall b (r b), ‖G b w‖ ≤ ‖G a (z a)‖ := fun b m w h =>
    le_trans (z₂ b h) (w382937 b m)
  have H' : G a =O[𝓝 a] fun w => ‖w - a‖ ^ (L * D + 1) := by
    have := (o a ha).comp_tendsto (k := fun w => w - a) (l' := 𝓝 a)
      (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have w586492 : G a a = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := G a) (R₁ := 2 * r a)
    (R₂ := ‖G a (z a)‖ / (1 / 2) ^ (L * D)) (n := L * D)
    (fun w hw => (g a w (ball_subset_closedBall (s₂ a (ball_subset_closedBall
      hw)))).1.differentiableAt.differentiableWithinAt)
    (fun w hw => by
      rw [w586492, mem_closedBall_zero_iff, le_div_iff₀' (by positivity), pow_mul]
      exact hL a ha w (ball_subset_closedBall hw) (by positivity) D H G _ p g w236842)
    (by
      simp only [w586492, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow (L * D).lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (closedBall_subset_ball (by linarith [w575353 a]) (z₁ a))
  have d : dist (z a) a / (2 * r a) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith [w575353 a])]
    linarith [mem_closedBall.1 (z₁ a)]
  have := w575353 a
  rw [w586492, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d _)
    (by positivity))
  rw [pow_succ, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at S
  exact fun w h => norm_le_zero_iff.1 (by linarith [w236842 b hb w h])

theorem w038768 {κ : Type} [Fintype κ] (c : Module.finrank ℂ E < Fintype.card κ) {F : E → κ → ℂ}
    (h : ∀ j, w297251 (F · j)) {K : Set E} (k : IsCompact K) (p : ∀ z, ∃ l, z + l ∈ K ∧ ∀ w, F (w + l) = F w) :
    ∃ P : MvPolynomial κ ℂ, P ≠ 0 ∧ ∀ z, ContinuousAt F z → eval (F z) P = 0 := by
  classical
  have := FiniteDimensional.complete ℂ E
  choose s q s₁ q₁ q₂ e using w630824 h
  choose r' w575353 hr using fun a => nhds_basis_closedBall.eventually_iff.1
    (((q₁ a).eventually_analyticAt.and (w659916 (q₁ a) (q₂ a))).and ((s₁ a).eventually_analyticAt.and (e a)))
  obtain ⟨r, rfl⟩ : ∃ r : E → ℝ, r' = fun a => 3 * r a := ⟨fun a => r' a / 3, funext fun a => by ring⟩
  replace w575353 (a) : 0 < r a := by linarith [w575353 a]
  obtain ⟨A, -, hA⟩ := k.elim_nhds_subcover (fun a => ball a (r a)) fun a _ => ball_mem_nhds a (w575353 a)
  have w511153 (z) : ∃ l ∈ {l | ∀ w, F (w + l) = F w}, ∃ a ∈ A, z + l ∈ ball a (r a) :=
    (p z).imp fun l t => ⟨t.2, by simpa using hA t.1⟩
  obtain ⟨L, H⟩ := w860470 w575353 (fun a w m => (hr a m).1) w511153
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card κ = d := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, A.card * (L * d + 1) ^ Module.finrank ℂ E = n := ⟨_, rfl⟩
  let g : E → (κ → Fin (n + 1)) → E → ℂ := fun a β z => ∏ j, q a z ^ (n - β j) * s a z j ^ (β j).1
  have ga (a β) (w) (m : w ∈ closedBall a (3 * r a)) : AnalyticAt ℂ (g a β) w :=
    Finset.analyticAt_fun_prod _ fun j _ => ((hr a m).1.1.pow _).mul
      ((analyticAt_pi_iff.1 (hr a m).2.1 j).pow _)
  choose D hD using fun a => w242173.K.w421579.v393700 (g a) (a := a)
    (fun β => ga a β a (mem_closedBall_self (by linarith [w575353 a]))) (L * (n * d) + 1)
  let T : Matrix (A × (Fin (Module.finrank ℂ E) → Fin (L * (n * d) + 1))) (κ → Fin (n + 1)) ℂ :=
    fun x β => D x.1 x.2 β
  obtain ⟨y, y₁, y₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun]
      calc _ ≤ A.card * ((L * d + 1) * (n + 1)) ^ Module.finrank ℂ E := by
            gcongr
            nlinarith [Nat.zero_le (L * d), Nat.zero_le n]
        _ = n * (n + 1) ^ Module.finrank ℂ E := by rw [mul_pow, ← mul_assoc, hn]
        _ < (n + 1) ^ (Module.finrank ℂ E + 1) := by
            rw [pow_succ']
            exact Nat.mul_lt_mul_of_pos_right n.lt_succ_self (by positivity)
        _ ≤ _ := Nat.pow_le_pow_right n.succ_pos c))
  let x : (κ → Fin (n + 1)) → κ →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have w596062 : Function.Injective x := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (x β) (y β), fun z => y₀ (funext fun β => ?_), fun z hz => ?_⟩
  · simpa [coeff_sum, coeff_monomial, w596062.eq_iff] using congrArg (fun q : MvPolynomial _ _ => q.coeff (x β)) z
  generalize hP : ∑ β, monomial (x β) (y β) = P
  have v (a w) (m : w ∈ closedBall a (3 * r a)) (o : q a w ≠ 0) :
      ∑ β, y β * g a β w = q a w ^ (n * d) * eval (F w) P := by
    simp only [← hP, map_sum, eval_monomial, Finset.mul_sum, g, (hr a m).2.2 o]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_left_comm, Finsupp.prod_fintype _ _ (by simp), pow_mul, ← hd, ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Nat.lt_succ_iff.1 (β j).2)]
    rfl
  have z₀ := H (n * d) (fun w => eval (F w) P) (fun a w => ∑ β, y β * g a β w)
    (fun l t w => by rw [t w]) (fun a w m => ⟨Finset.analyticAt_fun_sum _ fun β _ =>
      analyticAt_const.mul (ga a β w m), v a w m⟩) fun a m => hD a y fun α =>
        (Finset.sum_congr rfl fun β _ => mul_comm _ _).trans
          (congrFun (LinearMap.mem_ker.1 y₁) (⟨a, m⟩, α))
  obtain ⟨l, t, a, m, o⟩ := w511153 z
  have w582664 : ball a (r a) ⊆ closedBall a (3 * r a) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [w575353 a]))
  have f := (hr a (w582664 o)).1.2.and_eventually (isOpen_ball.mem_nhds o)
  rw [← map_add_right_nhds, frequently_map] at f
  by_contra b
  obtain ⟨w, ⟨w₁, w₂⟩, w₃⟩ := (f.and_eventually
    ((P.continuous_eval.continuousAt.comp hz).eventually_ne b)).exists
  have := (v a _ (w582664 w₂) w₁).symm.trans (z₀ a m _ (ball_subset_closedBall w₂))
  rw [t w] at this
  exact mul_ne_zero (pow_ne_zero _ w₁) w₃ this

end w309431.B.G
