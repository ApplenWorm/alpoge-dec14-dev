import P.M20449
import P.M81650
set_option autoImplicit false

noncomputable section
namespace w675311.w776185
open MvPolynomial Filter Topology w341306 w781470
namespace w590009
variable {n N a e : ℕ} {J : Type} {G : J → w704041 N} {γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → w704041 N} {p : E n → E N} {y : E n}
def w503246 (e : ℕ) (γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → w704041 N) (p : E n → E N) (y : E n) (ω : ℂ) : Prop :=
  ∀ l S, ω * eval (p y) (γ l S) = p y l ^ e * ∏ t, w544947 p (S t) y
theorem w758238 (h : w487496 n a 0 e (Ideal.span (Set.range G)) γ) (m : p y ∈ v439092 G)
    (t : ∀ w, w327731 G (p y) w = 0 → ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u) :
    (∃ ω ≠ 0, w503246 e γ p y ω) ∧ ∃ l S, eval (p y) (γ l S) ≠ 0 := by
  have z : Ideal.span (Set.range G) ≤ RingHom.ker (eval (p y)) := Ideal.span_le.2 (Set.range_subset_iff.2 m.2)
  obtain ⟨w, c, li, sp, c0, v⟩ := h.2 ℂ (RingHom.id ℂ) (p y) m.1 fun f q => z q
  choose r u hw using fun i => t (w i) (_root_.funext fun j => sp.le (Submodule.subset_span ⟨i, rfl⟩) (G j) (Ideal.subset_span ⟨j, rfl⟩))
  obtain ⟨b, hb⟩ : ∃ b, ∀ S : Fin (n + 1) → Fin N, (Matrix.of fun i j => w i (S j)).det = b * w544947 p S y :=
    ⟨_, fun S => (congrArg Matrix.det (Matrix.ext fun i j => congrFun ((hw i).trans (row (r i) (u i)).symm) (S j))).trans
      (mul (Matrix.of fun i => Fin.cons (r i) (u i)) S)⟩
  have v' : ∀ l S, eval (p y) (γ l S) = c * p y l ^ e * (b ^ a * ∏ t, w544947 p (S t) y) := fun l S => (v l S).trans (by
    rw [Finset.prod_congr rfl fun t _ => hb (S t), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  obtain ⟨S, s0⟩ := w781470.v015178 li
  obtain ⟨l, w702372⟩ := Function.ne_iff.1 m.1
  rw [hb] at s0
  have w747348 := pow_ne_zero a (left_ne_zero_of_mul s0)
  have w277002 := mul_ne_zero c0 w747348
  refine ⟨⟨_, inv_ne_zero w277002, fun l S => ?_⟩, l, fun _ => S, (v' l _).trans_ne (mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ w702372))
    (mul_ne_zero w747348 (Finset.prod_ne_zero_iff.2 fun _ _ => right_ne_zero_of_mul s0)))⟩
  rw [v', inv_mul_eq_iff_eq_mul₀ w277002]
  ring
theorem pull (h : w487496 n a 0 e (Ideal.span (Set.range G)) γ) {p' : E n → E N} {τ : E n → E n} {s : E n → ℂ} {ω : ℂ}
    (b : AnalyticAt ℂ p y) (b' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (d : AnalyticAt ℂ s y)
    (q : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : w503246 e γ p' (τ y) ω) :
    w503246 e γ p y ((v511422 (fderiv ℝ τ y)).det ^ a * ω) := fun l S => by
  have k₀ : ∀ i, (v511422 (fderiv ℝ τ y)).det * w544947 p' (S i) (τ y) = s y ^ (n + 1) * w544947 p (S i) y := fun i =>
    w683317 b.differentiableAt b'.differentiableAt t.differentiableAt d.differentiableAt (q.mono fun _ => And.right) (S i)
  have k := Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ => k₀ i
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at k
  have u := v l S
  rw [q.self_of_nhds.2, v563462 (h.1 _ _), Pi.smul_apply, smul_eq_mul, add_zero] at u
  refine mul_left_cancel₀ (pow_ne_zero (e + a * (n + 1)) q.self_of_nhds.1) ?_
  linear_combination (v511422 (fderiv ℝ τ y)).det ^ a * u + (s y * p y l) ^ e * k
end w590009
open w590009
theorem w033363 : w240972 → w230823 := by
  intro o n N d a e J G Z ε γ a0 pj h
  have pt := o.w778853
  choose P hP using fun x : Z.M => (pj.w499379 _).1 (Z.w499379 x) x (mem_chart_source _ x)
  have k := fun (c : w289150 n Z.M) p x (q : w478944 G ε c p x) => w758238 h q.2.self_of_nhds.2.1 fun w => (q.2.self_of_nhds.2.2.2 w).1
  choose Ω w122350 w976298 using fun x => (k _ _ x (hP x)).1
  have key : ∀ (c : w289150 n Z.M) p y, y ∈ c.target → w478944 G ε c p (c.symm y) → w503246 e γ p y (w377796 a Ω c y) := fun c p y m r => by
    obtain ⟨-, t, s, w398810, w⟩ := (pt n N d J Z.M G ε c _ p (P (c.symm y)) _).2 ((pt n N d J Z.M G ε c c p p _).1 r).1
      ((pt n N d J Z.M G ε _ c _ p _).1 (hP (c.symm y))).1
    have b := r.2.self_of_nhds.1.1
    rw [c.right_inv m] at t w398810 w b
    exact w590009.pull h (τ := chartAt (E n) (c.symm y) ∘ c.symm) b (hP (c.symm y)).2.self_of_nhds.1.1 t w398810 w (w976298 (c.symm y))
  refine ⟨Ω, ⟨a0, fun x => ⟨w122350 x, _, Z.w499379 x, mem_chart_source _ x, ?_⟩⟩, fun c p x _ q =>
    ⟨(k c p x q).2, key c p (c x) (c.map_source q.1) (by rwa [c.left_inv q.1])⟩⟩
  obtain ⟨l, S, n0⟩ := (k _ _ x (hP x)).2
  have q := hP x
  generalize chartAt (E n) x = c at q n0 ⊢
  generalize P x = p at q n0
  have b := q.2.self_of_nhds.1.1
  have g : AnalyticAt ℂ (fun y => eval (p y) (γ l S)) (c x) := (AnalyticOnNhd.eval_mvPolynomial _ _ trivial).comp_of_eq' b rfl
  have f : AnalyticAt ℂ (fun y => p y l ^ e * (∏ t, w544947 p (S t) y) / eval (p y) (γ l S)) (c x) :=
    (((analyticAt_pi_iff.1 b l).fun_pow e).fun_mul (Finset.analyticAt_fun_prod _ fun t _ => w464246 b (S t))).fun_div g n0
  refine (f.congr ?_).eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt
  filter_upwards [((pt n N d J Z.M G ε c c p p x).1 q).2, g.continuousAt.eventually_ne n0,
    c.open_target.mem_nhds (c.map_source q.1)] with y r n1 m
  rw [div_eq_iff n1]
  exact (key c p y m r l S).symm
end w675311.w776185
