import P.M62199
import P.M03592

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Complex MeasureTheory Polynomial
open UniformSpace hiding ball
open scoped ContDiff InnerProductSpace
open w341306 w341306.w776185
namespace w675311.w776185
namespace v999912
section loc
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem w207770 {f g : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (q : DifferentiableAt ℝ g y) (k : Fin n) : v024928 k (fun z => f z - g z) y = v024928 k f y - v024928 k g y := by
  rw [v024928, v024928, v024928, fderiv_fun_sub p q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply]
  module
theorem w559720 (B : V →L[ℂ] V) {f : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (z : ∀ᶠ x in 𝓝 y, B (f x) = 0) (k : Fin n) : B (v024928 k f y) = 0 := by
  have e : ∀ v, B (fderiv ℝ f y v) = 0 := w062483 B p z
  rw [v024928, map_smul, map_add, map_smul, e, e, smul_zero, add_zero, smul_zero]
variable [FiniteDimensional ℂ V] {G : w451715 n V}
theorem w133764 (w731638 : w451153) (k l : Fin n) (v : V) : G.b l (G.b' k v) + G.b' k (G.b l v) = if l = k then v else 0 := by
  have h := DFunLike.congr_fun ((w731638 n V G).1 (w391106 (w833574 l)) (Pi.single k 1)).2.1 v
  have e : (1 / 2 : ℂ) * (w391106 (w833574 l) (Pi.single k 1 : E n) + I * w391106 (w833574 l) (I • (Pi.single k 1 : E n))) = if l = k then 1 else 0 := by
    show (1 / 2 : ℂ) * (starRingEnd ℂ ((Pi.single k 1 : E n) l) + I * starRingEnd ℂ (I * (Pi.single k 1 : E n) l)) = _
    rw [Pi.single_apply]
    split_ifs
    · rw [mul_one, map_one, conj_I, mul_neg, I_mul_I]
      norm_num
    · rw [mul_zero, map_zero, mul_zero, add_zero, mul_zero]
  rw [e] at h
  refine h.trans ?_
  show (if l = k then (1 : ℂ) else 0) • v = _
  rw [ite_smul, one_smul, zero_smul]
theorem w861181 (w731638 : w451153) {f : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (z : ∀ᶠ x in 𝓝 y, ∀ j, G.b' j (f x) = 0) (k : Fin n) : G.b' k (G.w317159 f y) = v024928 k f y := by
  have e : ∀ l, G.b' k (G.b l (v024928 l f y)) = if l = k then v024928 l f y else 0 := fun l => by
    have := w133764 (G := G) w731638 k l (v024928 l f y)
    rwa [w559720 (G.b' k) p (z.mono fun _ h => h k), map_zero, zero_add] at this
  rw [w451715.w317159, map_sum, Finset.sum_congr rfl fun l _ => e l, Finset.sum_ite_eq', if_pos (Finset.mem_univ k)]
variable {Z : w990568 n} (K : v827334 G Z)
def w949345 (x : Z.M) : K.S →ₗ[ℂ] V := LinearMap.proj (R := ℂ) (φ := fun _ => V) x ∘ₗ K.ι
def w723876 (c : w289150 n Z.M) (y : E n) : K.S →ₗ[ℂ] V := (G.Γ (toP c y) : V →ₗ[ℂ] V) ∘ₗ w949345 K (c.symm y)
variable (H : w623878)
include H
theorem v089970 (s : K.S) : K.ι (K.P.N s) = (fun x => G.N (K.ι s x)) ∧ K.ι (K.P.h s) = fun x => G.h (K.ι s x) :=
  ⟨funext ((H.w655658 n V G Z K).1 (fun _ => G.N) ((H.w033410 n V G Z).2.2.2.1 _ List.mem_cons_self) s),
    funext ((H.w655658 n V G Z K).1 (fun _ => G.h) ((H.w033410 n V G Z).2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)) s)⟩
theorem w942729 (s : K.S) {c : w289150 n Z.M} (h : w660551 c) {y : E n} (m : y ∈ c.target) : ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y :=
  (((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c ((H.D1 n Z).1 c h).1 y m).1
theorem w698839 (s : K.S) {c : w289150 n Z.M} (h : w660551 c) {y : E n} (m : y ∈ c.target) (j : Fin n) : G.b' j (G.rep (K.ι (v780494 n 0 (K.P.N - K.P.h) s)) c y) = 0 := by
  obtain ⟨d1, -, d2, -⟩ := (H.w033410 n V G Z).2.1 c ((H.D1 n Z).1 c h).1 y m
  have d3 := ((H.w033410 n V G Z).2.2.1 c h y m).2.2.1
  have e : G.rep (K.ι (v780494 n 0 (K.P.N - K.P.h) s)) c y = v780494 n 0 (G.N - G.h) (G.rep (K.ι s) c y) := (w526941 (w723876 K c y) (X := K.P.N - K.P.h) (Y := G.N - G.h) (fun s => by
    have a1 : G.rep (K.ι (K.P.N s)) c y = G.N (G.rep (K.ι s) c y) := by rw [(v089970 K H s).1, (d1 fun _ => G.N).2.1 (K.ι s), d3]
    have a2 : G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) := by rw [(v089970 K H s).2, (d1 fun _ => G.h).2.1 (K.ι s), d2]
    exact (map_sub (w723876 K c y) (K.P.N s) (K.P.h s)).trans (congrArg₂ (· - ·) a1 a2 :)) (Lagrange.basis (Finset.range (n + 1)) (v272779 n) 0) s :)
  rw [e]
  refine ((H.w914779 n V G).2.2.1 _).1 ?_ j
  have := ((H.A1 _ n (G.N - G.h)).2.2.1 (H.w914779 n V G).1).1 0 0
  rw [if_pos rfl] at this
  exact (DFunLike.congr_fun this (G.rep (K.ι s) c y) :)
theorem shift (s : K.S) : K.P.w199037 (v780494 n 0 (K.P.N - K.P.h) s) = v780494 n 1 (K.P.N - K.P.h) (K.P.w199037 s) := by
  obtain ⟨-, -, -, -, -, -, -, -, w247127, -, w187560, -⟩ := H.w971503 K.S K.P ((H.w254642 n V G Z).2 K).1.1
  have g : w409929 n (v676901 (K.P.N - K.P.h)) := (w989953 _ _).trans (LinearMap.ext fun s => K.inj (funext fun x => by
    have := w526941 (w949345 K x) (X := K.P.N - K.P.h) (Y := G.N - G.h) (fun s => (map_sub (w949345 K x) (K.P.N s) (K.P.h s)).trans
      (congrArg₂ (· - ·) (congrFun (v089970 K H s).1 x) (congrFun (v089970 K H s).2 x) :)) (Lagrange.nodal (Finset.range (n + 1)) (v272779 n)) s
    rw [show aeval (G.N - G.h) (Lagrange.nodal (Finset.range (n + 1)) (v272779 n)) = 0 from (H.w914779 n V G).1] at this
    exact this.trans (congrFun (map_zero K.ι) x).symm))
  have w : w654877 (v676901 (K.P.N - K.P.h)) K.P.w199037 (-2) := by
    show (v676901 K.P.N - v676901 K.P.h) * K.P.w199037 - K.P.w199037 * (v676901 K.P.N - v676901 K.P.h) = _
    rw [sub_mul, mul_sub, sub_sub_sub_comm, show v676901 K.P.N * K.P.w199037 - K.P.w199037 * v676901 K.P.N = _ from w247127, show v676901 K.P.h * K.P.w199037 - K.P.w199037 * v676901 K.P.h = _ from w187560, ← sub_smul]
    exact congrArg (· • K.P.w199037) (by norm_num : (-1 - 1 : ℂ) = -2)
  have := ((((H.A1 _ n _).2.2.1 g).2.2.2.2.2.2.1 _ w).2.1 0).symm
  rw [v780494, v780494, w989953, w989953] at this
  exact (DFunLike.congr_fun this s :)
theorem w305471 {t : ℕ → K.S} {a : K.S} (h1 : Tendsto (fun p : ℕ × ℕ => t p.1 - t p.2) atTop (𝓝 0)) (h2 : Tendsto (fun j => K.P.w199037 (t j) - a) atTop (𝓝 0))
    {c : w289150 n Z.M} (h : w660551 c) (ty : ∀ j, ∀ y ∈ c.target, ∀ k, G.b' k (G.rep (K.ι (t j)) c y) = 0) {y₀ : E n} (m : y₀ ∈ c.target) {f : E n → V}
    (hf : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.w317159 f y = G.rep (K.ι a) c y) :
    ∃ (U : Set (E n)) (F : E n → V), IsOpen U ∧ y₀ ∈ U ∧ U ⊆ c.target ∧ ContDiffOn ℝ ∞ F U ∧ (∀ j, IntegrableOn (fun y => ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) U) ∧
      Tendsto (fun j => ∫ y in U, ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) atTop (𝓝 0) := by
  have ht : ∀ᶠ y in 𝓝 y₀, y ∈ c.target := c.open_target.mem_nhds m
  obtain ⟨r, w575353, hr⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and ht)
  obtain ⟨R, rfl⟩ : ∃ R, r = 3 * R := ⟨r / 3, by ring⟩
  have w669257 : 0 < R := by linarith
  have s2 : closedBall y₀ (2 * R) ⊆ ball y₀ (3 * R) := closedBall_subset_ball (by linarith)
  have s1 : ball y₀ R ⊆ closedBall y₀ (2 * R) := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨C, -, hC⟩ := (H.w119529 n V G Z K).2.2.1 c _ ((H.D1 n Z).1 c h).1 (isCompact_closedBall y₀ (2 * R)) fun y u => (hr _ (s2 u)).2
  have w236842 : ∀ (s : K.S) (g : E n → V) (M : ℝ), (∀ y ∈ ball y₀ (2 * R), ‖g y‖ ≤ M * ‖G.rep (K.ι s) c y‖) → ∫ y in ball y₀ (2 * R), ‖g y‖ ^ 2 ≤ M ^ 2 * C * ‖s‖ ^ 2 := fun s g M l => by
    have co : ContinuousOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) (closedBall y₀ (2 * R)) := fun y u => ((w942729 K H s h (hr _ (s2 u)).2).continuousAt.norm.pow 2).continuousWithinAt
    have i : IntegrableOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) (closedBall y₀ (2 * R)) := co.integrableOn_compact (isCompact_closedBall _ _)
    rw [mul_assoc]
    exact (mono measurableSet_ball (i.mono_set ball_subset_closedBall) l).trans (mul_le_mul_of_nonneg_left
      ((setIntegral_mono_set i (.of_forall fun _ => sq_nonneg _) ball_subset_closedBall.eventuallyLE).trans (hC s).1) (sq_nonneg M))
  have cd : ∀ j, ∀ y ∈ ball y₀ (3 * R), ContDiffAt ℝ ∞ (fun y => G.rep (K.ι (t j)) c y - f y) y := fun j y u => (w942729 K H _ h (hr _ u).2).sub (hr _ u).1.1
  obtain ⟨w, w247127, w187560, M, w850106⟩ := H.E7 n V y₀ R (fun j y => G.rep (K.ι (t j)) c y - f y) w669257 (fun j y u => (cd j y u).contDiffWithinAt)
    (fun ε e => ((w658416 h1 (1 ^ 2 * C)).eventually (eventually_le_nhds e)).mono fun p l => (w236842 (t p.1 - t p.2) _ 1 fun y _ => by
      rw [one_mul, sub_sub_sub_cancel_right]
      exact (congrArg norm (map_sub (w723876 K c y) (t p.1) (t p.2))).ge).trans l)
    fun k => squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => w236842 (K.P.w199037 (t j) - a) _ ‖G.b' k‖ fun y u => by
      have u' := s2 (ball_subset_closedBall u)
      have p := (w942729 K H (t j) h (hr _ u').2).differentiableAt (by simp)
      have q := (hr _ u').1.1.differentiableAt (by simp)
      have nb : ∀ᶠ x in 𝓝 y, x ∈ ball y₀ (3 * R) := isOpen_ball.mem_nhds u'
      rw [w207770 p q, ← w861181 H.w792351 p (nb.mono fun x v => ty j x (hr _ v).2), ← w861181 H.w792351 q (nb.mono fun x v => (hr _ v).1.2.1), (hr _ u').1.2.2,
        ← ((H.w655658 n V G Z K).2.2.2.2.2.2.2.2 c (t j) h y (hr _ u').2).1, ← map_sub]
      exact ((G.b' k).le_opNorm _).trans_eq (congrArg (‖G.b' k‖ * ‖·‖) (map_sub (w723876 K c y) (K.P.w199037 (t j)) a).symm)) (w658416 h2 _)
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have w392929 : ContDiffOn ℝ ∞ w (ball y₀ R) := (H.w160042 (E n) V w _ isOpen_ball w247127).restrict_scalars ℝ
  refine ⟨ball y₀ R, fun y => f y + w y, isOpen_ball, mem_ball_self w669257, fun y u => (hr _ (s2 (s1 u))).2,
    ContDiffOn.add (fun y u => (hr _ (s2 (s1 u))).1.1.contDiffWithinAt) w392929, fun j => ?_, by simpa only [sub_sub] using w187560⟩
  have co : ContinuousOn (fun y => G.rep (K.ι (t j)) c y - f y) (closedBall y₀ (2 * R)) := fun y u => (cd j y (s2 u)).continuousAt.continuousWithinAt
  simp only [← sub_sub]
  exact w591572 (isCompact_closedBall _ _) isOpen_ball s1 co w392929.continuousOn w850106
theorem w189907 {t : ℕ → K.S} {c : w289150 n Z.M} (h : w660551 c) {U A : Set (E n)} {F : E n → V} {χ : E n → ℝ} (o : IsOpen U) (s1 : A ⊆ U) (s2 : U ⊆ c.target) (w684822 : v359570 A χ)
    (d : ContDiffOn ℝ ∞ F U) (i : ∀ j, IntegrableOn (fun y => ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) U)
    (l : Tendsto (fun j => ∫ y in U, ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) atTop (𝓝 0)) : ∃ (τ : ℕ → K.S) (s : K.S), Tendsto τ atTop (𝓝 s) ∧
      ∀ j x, K.ι (τ j) x = c.source.indicator (fun x => χ (c x)) x • K.ι (t j) x := by
  have sc := ((H.D1 n Z).1 c h).1
  have w654577 : ∀ g : E n → V, ContDiffOn ℝ ∞ g U → v359570 A fun y => χ y • g y := fun g u =>
    (H.w799655.2 n V A U g w684822.1 o s1 u).2 ℝ V (ContinuousLinearMap.lsmul ℝ ℝ) χ w684822
  have ex : ∀ g : E n → V, ContDiffOn ℝ ∞ g U → ∃ s, K.ι s = G.ext c fun y => χ y • g y := fun g u =>
    (K.range _).2 ((H.D2 n V G Z).2.2.2 c A _ sc (s1.trans s2) (w654577 g u)).1
  have w732350 : ∀ j, ContDiffOn ℝ ∞ (fun y => G.rep (K.ι (t j)) c y - F y) U := fun j => ContDiffOn.sub (fun y u => (w942729 K H _ h (s2 u)).contDiffWithinAt) d
  obtain ⟨s, hs⟩ := ex F d
  choose τ hτ using fun j => ex _ (w732350 j)
  obtain ⟨C, -, hC⟩ := (H.w119529 n V G Z K).2.2.1 c A sc w684822.1 (s1.trans s2)
  have z : Tendsto τ atTop (𝓝 0) := squeeze_zero_norm (fun j => (hC (τ j)).2 _ (w654577 _ (w732350 j)) (hτ j)) (v036057 w684822.1 o s1 w684822.2.1.continuous w684822.2.2 i l C)
  refine ⟨fun j => τ j + s, s, by simpa only [zero_add] using z.add_const s, fun j x => ?_⟩
  show K.ι (τ j + s) x = _
  rw [map_add, Pi.add_apply, hτ, hs, w451715.ext, w451715.ext]
  by_cases u : x ∈ c.source
  · rw [Set.indicator_of_mem u, Set.indicator_of_mem u, Set.indicator_of_mem u, ← map_add, ← smul_add, sub_add_cancel, ContinuousLinearMap.map_smul_of_tower,
      ← (((H.D2 n V G Z).1 (K.ι (t j)) x).2 c sc u).1]
  · rw [Set.indicator_of_notMem u, Set.indicator_of_notMem u, Set.indicator_of_notMem u, add_zero, zero_smul]
end loc
end v999912
open v999912

theorem w422289 : w623878 → v703907 := fun H n V _ _ _ G Z K u a ⟨s, l1, w079641⟩ e1 e2 hl => by
  have t1 : Tendsto (fun j => ((v780494 n 0 (K.P.N - K.P.h) (s j) : K.S) : Completion K.S)) atTop (𝓝 u) := w619158 _ l1 e1
  have t2 : Tendsto (fun j => K.P.w199037 (v780494 n 0 (K.P.N - K.P.h) (s j))) atTop (𝓝 a) := by
    have := ((v780494 n 1 (K.P.N - K.P.h)).continuous.tendsto a).comp (w578772 w079641)
    rw [e2] at this
    exact this.congr fun j => (shift K H (s j)).symm
  choose c f h m hf using hl
  choose U F o m' w582664 d i l using fun x => w305471 K H (w504888 t1) (tendsto_sub_nhds_zero_iff.2 t2) (h x) (fun j y v k => w698839 K H (s j) (h x) v k) ((c x).map_source (m x)) (hf x)
  obtain ⟨r, x, A, χ, p, q⟩ := H.w799655.1 n Z c U fun x => ⟨h x, m x, (o x).mem_nhds (m' x)⟩
  choose τ w z e using fun k => w189907 K H (h (x k)) (χ := fun y => χ k y ^ 2) (o _) (q k) (w582664 _)
    ⟨(p.test k).1, (p.test k).2.1.pow 2, fun y v => (congrArg (· ^ 2) ((p.test k).2.2 y v)).trans (zero_pow two_ne_zero)⟩ (d _) (i _) (l _)
  have w823203 : Tendsto (fun j => v780494 n 0 (K.P.N - K.P.h) (s j)) atTop (𝓝 (∑ k, w k)) := (w017596 z).congr fun j => K.inj (funext fun y => by
    rw [map_sum, Finset.sum_apply, Finset.sum_congr rfl fun k _ => e k j y, ← Finset.sum_smul, p.sum y, one_smul])
  exact ⟨_, tendsto_nhds_unique (((Completion.continuous_coe K.S).tendsto _).comp w823203) t1, w163803 (H.w971503 K.S K.P ((H.w254642 n V G Z).2 K).1.1).1.adj w823203 t2⟩
end w675311.w776185
