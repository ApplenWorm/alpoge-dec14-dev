import P.M63722
import P.M20405
import P.M76317

set_option autoImplicit false
noncomputable section
namespace w581521.Z.A
open MvPolynomial hiding funext
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul map_sub
open Topology
open w810138.F (w340002 w071643)
variable {κ σ : Type} {η y : κ → ℂ} {P : Ideal (MvPolynomial κ ℂ)} {a h : MvPolynomial κ ℂ}

open w439130.w611278 Finset
variable {d : ℕ}
theorem w609506 (G : MvPolynomial (Fin d) ℂ) : ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ s, ‖eval s G‖ ≤ C * (1 + ‖s‖) ^ e := by
  induction G using MvPolynomial.induction_on with
  | C c => exact ⟨‖c‖, 0, norm_nonneg _, by simp⟩
  | add p q u v =>
    obtain ⟨C, e, c, u⟩ := u
    obtain ⟨C', e', c', v⟩ := v
    refine ⟨C + C', e + e', add_nonneg c c', fun s => ?_⟩
    have : 1 ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
    rw [_root_.map_add, add_mul]
    exact norm_add_le_of_le ((u s).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ this (by omega)) c))
      ((v s).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ this (by omega)) c'))
  | mul_X p i u =>
    obtain ⟨C, e, c, u⟩ := u
    refine ⟨C, e + 1, c, fun s => ?_⟩
    rw [map_mul, eval_X, norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (u s) ((norm_le_pi_norm s i).trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _) (by positivity)
theorem w318352 {E : Polynomial (MvPolynomial (Fin d) ℂ)} (m : E.Monic) :
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ s t, w588340 E s t = 0 → ‖t‖ ≤ C * (1 + ‖s‖) ^ e := by
  choose C e C0 h using fun i => w609506 (E.coeff i)
  have S0 := sum_nonneg (s := range E.natDegree) fun i _ => C0 i
  refine ⟨∑ i ∈ range E.natDegree, C i + 1, ∑ i ∈ range E.natDegree, e i, add_nonneg S0 zero_le_one, fun s t z => ?_⟩
  have u : 1 ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
  have c := NNReal.coe_le_coe.2 (Polynomial.IsRoot.norm_lt_cauchyBound (m.map (eval s)).ne_zero z).le
  rw [Polynomial.cauchyBound, (m.map _).leadingCoeff, nnnorm_one, div_one, m.natDegree_map, NNReal.coe_add, NNReal.coe_one,
    coe_nnnorm] at c
  have p := mul_nonneg S0 (pow_nonneg (zero_le_one.trans u) (∑ i ∈ range E.natDegree, e i))
  rw [add_mul, one_mul]
  refine c.trans (add_le_add ((Real.le_toNNReal_iff_coe_le p).1 (Finset.sup_le fun i w =>
    (Real.le_toNNReal_iff_coe_le p).2 ?_)) (one_le_pow₀ u))
  rw [coe_nnnorm, Polynomial.coeff_map]
  exact (h i s).trans (mul_le_mul (single_le_sum (fun i _ => C0 i) w)
    (pow_le_pow_right₀ u (single_le_sum (fun _ _ => Nat.zero_le _) w)) (by positivity) S0)
theorem w190761 {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (E : Polynomial (MvPolynomial (Fin d) ℂ))
    {s : V → Fin d → ℂ} {t : V → ℂ} {x : V} (a : AnalyticAt ℂ s x) (b : AnalyticAt ℂ t x) :
    AnalyticAt ℂ (fun x => w588340 E (s x) (t x)) x := by
  simp only [w588340, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact analyticAt_fun_sum _ fun i _ =>
    (AnalyticAt.aeval_mvPolynomial (f := s) (analyticAt_pi_iff.1 a) (E.coeff i)).fun_mul (b.fun_pow i)
def w025910 (E : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) : Finset ℂ := (E.map (eval s)).roots.toFinset
theorem w891608 [Fintype κ] {𝒢 : w969611 κ d} (g : 𝒢.v381033 P h) (f : (κ → ℂ) → ℂ) (N : ℕ) (C : ℝ)
    (hf : ∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ N ∧
      ∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ x in 𝓝 y, x ∈ zeroLocus ℂ P → f x = F x) :
    ∃ a, ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 →
      eval x a = f x * ∏ t ∈ (w025910 𝒢.eqn (𝒢.v812463 x)).erase (eval x 𝒢.sep), (eval x 𝒢.sep - t) := by
  obtain ⟨g1, -, w731638, -, w120277, w393090, w002667, w817409, w029795⟩ := g
  obtain ⟨p, hp⟩ : ∃ p : (Fin d → ℂ) → ℂ → κ → ℂ, p = fun s t i => w588340 (𝒢.w136368 i) s t / eval s 𝒢.w739387 := ⟨_, rfl⟩
  have p1 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 → p (𝒢.v812463 x) (eval x 𝒢.sep) = x := fun x u v =>
    funext fun i => by rw [hp]; exact div_eq_of_eq_mul v (((w002667 x u v).2 i).symm.trans (mul_comm _ _))
  have w093127 : ∀ s t, t ∈ w025910 𝒢.eqn s ↔ w588340 𝒢.eqn s t = 0 := fun s t =>
    Multiset.mem_toFinset.trans (Polynomial.mem_roots (g1.map _).ne_zero)
  have p2 : ∀ s, eval s 𝒢.w739387 ≠ 0 → ∀ t ∈ w025910 𝒢.eqn s, p s t ∈ zeroLocus ℂ P ∧ 𝒢.v812463 (p s t) = s ∧
      eval (p s t) h ≠ 0 := fun s u t v => by
    obtain ⟨x, c, rfl, rfl⟩ := w817409 s t u ((w093127 s t).1 v)
    rw [p1 x c u]
    exact ⟨c, rfl, (w002667 x c u).1⟩
  have cd : ∀ s, eval s 𝒢.w739387 ≠ 0 → (w025910 𝒢.eqn s).card = 𝒢.eqn.natDegree := fun s u =>
    (Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (w029795 s u))).trans
      ((IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (g1.natDegree_map _))
  obtain ⟨q, hq⟩ : ∃ q : (Fin (d + 1) → ℂ) → ℂ, ∀ w, q w = ∑ t ∈ w025910 𝒢.eqn (w ∘ Fin.succ), f (p (w ∘ Fin.succ) t) *
    ∏ t' ∈ (w025910 𝒢.eqn (w ∘ Fin.succ)).erase t, (w 0 - t') := ⟨_, fun _ => rfl⟩
  have w464246 : ∀ w, eval w (rename Fin.succ 𝒢.w739387) ≠ 0 → AnalyticAt ℂ q w := fun w u => by
    rw [eval_rename] at u
    have pr : ∀ i, AnalyticAt ℂ (fun w : Fin (d + 1) → ℂ => w i) w := analyticAt_pi_iff.1 analyticAt_id
    have w344057 : AnalyticAt ℂ (fun w : Fin (d + 1) → ℂ => w ∘ Fin.succ) w := analyticAt_pi_iff.2 fun i => pr i.succ
    choose r r1 r2 w080042 _ using fun t : w025910 𝒢.eqn (w ∘ Fin.succ) => w810138.w468798.w204557 _ 𝒢.eqn (w ∘ Fin.succ) t ((w093127 _ _).1 t.2) (by
      rw [w810138.w468798.w634623, ← Polynomial.derivative_map]
      exact (w029795 _ u).eval₂_derivative_ne_zero (RingHom.id ℂ) ((w093127 _ _).1 t.2))
    choose F w459039 w367924 using fun t : w025910 𝒢.eqn (w ∘ Fin.succ) => (hf _ (p2 _ u _ t.2).1 (p2 _ u _ t.2).2.2).2
    have a1 : ∀ t, AnalyticAt ℂ (fun x : Fin (d + 1) → ℂ => r t (x ∘ Fin.succ)) w := fun t => (r1 t).fun_comp_of_eq w344057 rfl
    have w338194 : AnalyticAt ℂ (fun x : Fin (d + 1) → ℂ => eval (x ∘ Fin.succ) 𝒢.w739387) w :=
      (AnalyticOnNhd.eval_mvPolynomial 𝒢.w739387 _ trivial).fun_comp_of_eq w344057 rfl
    have a2 : ∀ t, AnalyticAt ℂ (fun x : Fin (d + 1) → ℂ => p (x ∘ Fin.succ) (r t (x ∘ Fin.succ))) w := fun t => by
      rw [hp]; exact analyticAt_pi_iff.2 fun i => (w190761 (𝒢.w136368 i) w344057 (a1 t)).fun_div w338194 u
    have c1 := fun t => (a1 t).continuousAt
    have c2 := fun t => (a2 t).continuousAt
    simp only [ContinuousAt, r2] at c1 c2
    refine (analyticAt_fun_sum univ fun t _ => ((w459039 t).fun_comp_of_eq (a2 t) (by rw [r2])).fun_mul
      (analyticAt_fun_prod (univ.erase t) fun t' _ => (pr 0).fun_sub (a1 t'))).congr ?_
    filter_upwards [w338194.continuousAt.eventually_ne u, eventually_all.2 fun t => w344057.continuousAt.tendsto.eventually (w080042 t),
      eventually_all.2 fun t => (c2 t).eventually (w367924 t), eventually_all.2 fun t => eventually_all.2 fun t' =>
        eventually_all.2 fun c : t ≠ t' => ((c1 t).sub (c1 t')).eventually_ne (sub_ne_zero.2 (Subtype.coe_ne_coe.2 c))]
      with x w747348 w583709 w462446 w810668
    have inj : Function.Injective fun t => r t (x ∘ Fin.succ) := fun t t' c => by_contra fun n => w810668 t t' n (sub_eq_zero.2 c)
    rw [hq, ← eq_of_subset_of_card_le (s := univ.image fun t => r t (x ∘ Fin.succ)) (t := w025910 𝒢.eqn (x ∘ Fin.succ))
      (image_subset_iff.2 fun t _ => (w093127 _ _).2 (w583709 t)) (by
        rw [card_image_of_injective _ inj, cd _ w747348, card_univ, Fintype.card_coe, cd _ u]), sum_image inj.injOn]
    exact sum_congr rfl fun t _ => by
      rw [← image_erase inj, prod_image inj.injOn, w462446 t (p2 _ w747348 _ ((w093127 _ _).2 (w583709 t))).1]
  choose E w926895 E2 using w120277
  obtain ⟨M, e, M0, hM⟩ := w318352 (g1.mul (Polynomial.monic_prod_of_monic univ E fun i _ => w926895 i))
  simp only [w588340, Polynomial.map_mul, Polynomial.map_prod, Polynomial.eval_mul, Polynomial.eval_prod, mul_eq_zero,
    prod_eq_zero_iff] at hM
  obtain ⟨R, hR⟩ := w064038 (d + 1) (rename Fin.succ 𝒢.w739387) q ((e + 1) * (N + 𝒢.eqn.natDegree))
    (𝒢.eqn.natDegree * (|C| * (1 + M) ^ (N + 𝒢.eqn.natDegree)))
    ((map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective d))).2 w731638)
    (fun w u => (w464246 w u).continuousAt.continuousWithinAt) (fun w v u => ((w464246 w u).fun_comp_of_eq
      (f := fun z : ℂ => w + z • v) (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (by simp)).differentiableAt)
    fun w u => by
      rw [eval_rename] at u
      have u1 : 1 ≤ 1 + ‖w‖ := le_add_of_nonneg_right (norm_nonneg w)
      have key : ∀ x y : ℝ, x ≤ 1 + ‖w‖ → y ≤ M * (1 + ‖w ∘ Fin.succ‖) ^ e → x + y ≤ (1 + M) * (1 + ‖w‖) ^ (e + 1) :=
        fun x y hx hy => by
          rw [add_mul, one_mul]
          exact add_le_add (hx.trans (le_self_pow₀ u1 e.succ_ne_zero)) (hy.trans (mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (by positivity) (add_le_add_right ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
              fun i => norm_le_pi_norm w _) 1) e).trans (pow_le_pow_right₀ u1 e.le_succ)) M0))
      rw [hq]
      refine ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ (|C| * ((1 + M) * (1 + ‖w‖) ^ (e + 1)) ^ N *
        ((1 + M) * (1 + ‖w‖) ^ (e + 1)) ^ 𝒢.eqn.natDegree) fun t c => ?_)).trans_eq (by
          rw [cd _ u, nsmul_eq_mul, mul_assoc, ← pow_add, mul_pow, ← pow_mul, mul_assoc, mul_assoc])
      obtain ⟨c1, c2, w915672⟩ := p2 _ u t c
      have w905775 := fun i => E2 i _ c1
      rw [c2] at w905775
      rw [norm_mul, norm_prod]
      exact mul_le_mul ((hf _ c1 w915672).1.trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (key _ _ u1
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => hM _ _ (.inr ⟨i, mem_univ i, w905775 i⟩))) N) (by positivity)
        (abs_nonneg C))) ((prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t' c' => (norm_sub_le _ _).trans (key _ _
          ((norm_le_pi_norm w 0).trans (le_add_of_nonneg_left zero_le_one)) (hM _ _ (.inl ((w093127 _ _).1
            (mem_of_mem_erase c')))))).trans ((prod_const _).trans_le (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
              (le_add_of_nonneg_right M0) (one_le_pow₀ u1)) (card_erase_le.trans_eq (cd _ u)))))
        (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  refine ⟨aeval (Matrix.vecCons 𝒢.sep 𝒢.coord) R, fun x u v => ?_⟩
  have e : (fun i => eval x (Matrix.vecCons 𝒢.sep 𝒢.coord i)) ∘ Fin.succ = 𝒢.v812463 x :=
    funext fun i => congrArg (eval x) (Matrix.cons_val_succ _ _ _)
  have m := (w093127 _ _).2 (w393090 x u)
  refine (comp_aeval_apply _ (aeval x) R).trans ((hR (fun i => eval x (Matrix.vecCons 𝒢.sep 𝒢.coord i))
    (by rwa [eval_rename, e])).symm.trans ?_)
  rw [hq, e, Matrix.cons_val_zero, sum_eq_single_of_mem _ m fun t _ n => mul_eq_zero_of_right _
    (prod_eq_zero (mem_erase.2 ⟨n.symm, m⟩) (sub_self _)), p1 x u v]
theorem w819110 : w521597 := fun κ _ P h f N C hP h0 hf => by
  obtain ⟨d, 𝒢, g⟩ := w300926 κ P hP h h0
  obtain ⟨a, ha⟩ := w891608 g f N C hf
  obtain ⟨b, hb⟩ := w891608 g (fun _ => 1) 0 1 fun y _ _ => ⟨by simp, _, analyticAt_const, .of_forall fun _ _ => rfl⟩
  have e : ∀ x, eval x (aeval 𝒢.coord 𝒢.w739387) = eval (𝒢.v812463 x) 𝒢.w739387 := fun x => comp_aeval_apply _ (aeval x) _
  obtain ⟨x, x1, w838305⟩ := w288256 hP (g.2.2.2.1 _ g.2.2.1)
  refine ⟨aeval 𝒢.coord 𝒢.w739387 * a, aeval 𝒢.coord 𝒢.w739387 * b, fun w =>
    mul_ne_zero w838305 ?_ ((map_mul (eval x) _ b).symm.trans (x1 _ w)), fun y u v => ?_⟩
  · rw [hb x x1 ((e x).symm.trans_ne w838305), one_mul]
    exact prod_ne_zero_iff.2 fun t c => sub_ne_zero.2 (ne_of_mem_erase c).symm
  have c := (e y).symm.trans_ne (left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne v))
  refine ⟨(g.2.2.2.2.2.2.1 y u c).1, eq_div_of_mul_eq v ?_⟩
  rw [map_mul, map_mul, ha y u c, hb y u c]
  ring

end w581521.Z.A
