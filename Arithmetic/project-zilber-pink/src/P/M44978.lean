import P.M98672
import P.M45529

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.H
open Matrix Complex Filter Topology w174642.B w581521.v783488.w851393 w581521.v783488.w309628 w581521.v783488.w505966
open v783488 (w122178)
open w964983 (w854751 w383603)
open N (v298013 w165337)
open N.w019269 (w508730 w863079 w356276 w402188 w165106 w617032)
open w964983.Y (w007744 v554185 w754151 w911380 w354353 w650644)
open w810138 (ex)
open scoped N.w931005
variable {D : w063846} {y : w295602 D.n ℝ} {g : w427199 D.n ℂ} {M k : ℕ}

theorem v926915 : Lie.w725101 := L.w764984
theorem v276023 : Lie.w264051 := L.w926741
theorem w541791 : w383603 := w964983.Y.w541791 v157470 w109143 w557745 v990159
theorem w742129 (A : w427199 D.n ℂ) {Y : ℝ → w295602 D.n ℂ} {Y' : w295602 D.n ℂ} (h : HasDerivAt Y Y' 0) : HasDerivAt (fun t => A *ᵥ Y t) (A *ᵥ Y') 0 :=
  ((LinearMap.toContinuousLinearMap A.mulVecLin).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
theorem w367617 {Y W : ℝ → w295602 D.n ℂ} {Y' W' u : w295602 D.n ℂ} (a : HasDerivAt Y Y' 0) (b : HasDerivAt W W' 0) (hy : y ∈ D.X) (z : Y 0 = v337716 y)
    (r : ∀ᶠ t in 𝓝 0, ad D.L ℂ (Y t) *ᵥ W t = I • W t) (e : ad D.L ℂ (v337716 y) *ᵥ u = I • u) : v027078 D u W' = 0 := by
  have d : HasDerivAt (fun t => ad D.L ℂ (Y t) *ᵥ W t) (ad D.L ℂ (Y 0) *ᵥ W' + ad D.L ℂ Y' *ᵥ W 0) 0 := by
    simp only [ad, sum_mulVec, smul_mulVec, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 a i).fun_smul (w742129 _ b)
  have k := congrArg (v027078 D u) (d.unique ((b.fun_const_smul I).congr_of_eventuallyEq r))
  have w575353 := r.self_of_nhds
  rw [z] at w575353 k
  have z' : ad D.L ℂ (W 0) *ᵥ u = 0 := w579066 (E := (D.w046811 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (w778835 (w959996 hy)) (shift w575353) e
  rw [w605519 Y'] at k
  simp only [map_add, map_neg, map_smul, w494863, z', e, LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply] at k
  linear_combination (I / 2) * k + v027078 D u W' * I_mul_I
theorem w646644 {N : ℕ} {x : Fin (N + 1) → ℂ} {l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ} {n : Fin N → ℂ} {μ : ℂ} (z : n ≠ 0)
    (h : ∀ i, l i n = x i * μ) : (v778588 x l).det = 0 :=
  exists_mulVec_eq_zero_iff.1 ⟨Fin.cons (-μ) n, fun e => z (funext fun p => congrFun e p.succ), funext fun i => by
    rw [mulVec, dotProduct, Fin.sum_univ_succ]
    change x i * -μ + ∑ p, l i (Pi.single p 1) * n p = 0
    rw [mul_neg, ← h, neg_add_eq_zero]
    conv_lhs => rw [pi_eq_sum_univ' n, map_sum]
    exact Finset.sum_congr rfl fun p _ => (map_smul _ _ _).trans (mul_comm _ _)⟩

variable (c : w122178 D)
def w464435 (f : Fin (c.N + 1) → w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) : ℂ :=
  (v778588 (fun i => f i y) fun i => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y)).det
theorem w413876 {f : w295602 D.n ℝ → ℂ} (h : D.w750543 f) {v : Fin c.N → ℂ} (m : v ∈ c.Ω) : DifferentiableAt ℂ (fun v => f (c.pt v)) v :=
  ((w964983.P.w733708 c).1 h).differentiableAt (c.op.1.mem_nhds m)
section
variable {v : Fin c.N → ℂ} (h : v ∈ c.Ω) (a : v298013 D g) {φ : (Fin c.N → ℂ) → Fin c.N → ℂ} (d : DifferentiableAt ℂ φ v)
  (t : ∀ᶠ x in 𝓝 v, φ x ∈ c.Ω ∧ w165337 D g (c.pt x) (c.pt (φ x)))
include h a d t
theorem w617427 : D.w825404 g (c.pt v) * (LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap).det = 1 := by
  obtain ⟨m1, t0⟩ := t.self_of_nhds
  generalize hA : LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap = A
  have e2 : ∀ u w, D.w046811 (c.pt (φ v)) *ᵥ u = I • u →
      v027078 D u (v337716 (fderiv ℝ c.pt (φ v) (A *ᵥ w))) = v027078 D u (g *ᵥ v337716 (fderiv ℝ c.pt v w)) := fun u w e => by
    have l : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have x : HasDerivAt (fun t : ℝ => v337716 (c.pt (v + t • w))) (v337716 (fderiv ℝ c.pt v w)) 0 :=
      (LinearMap.toContinuousLinearMap (w228811 D.n)).hasFDerivAt.comp_hasDerivAt 0
        ((c.w464246.1 v h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp))
    have y : HasDerivAt (fun t : ℝ => v337716 (c.pt (φ (v + t • w)))) (v337716 (fderiv ℝ c.pt (φ v) (A *ᵥ w))) 0 := by
      rw [← hA, LinearMap.toMatrix'_mulVec]
      exact (LinearMap.toContinuousLinearMap (w228811 D.n)).hasFDerivAt.comp_hasDerivAt 0
        (((c.w464246.1 _ m1).differentiableAt.hasFDerivAt.comp v (d.hasFDerivAt.restrictScalars ℝ)).comp_hasDerivAt_of_eq 0 l (by simp))
    rw [← sub_eq_zero, ← map_sub]
    refine w367617 y (y.fun_sub (w742129 g x)) t0.1 (by simp) (((show Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) by
      simpa using l.continuousAt.tendsto).eventually t).mono fun s q => ?_) e
    have := w366738 (w959996 q.2.1) (v337716 (c.pt (φ (v + s • w))) - g *ᵥ v337716 (c.pt (v + s • w)))
    rwa [q.2.2] at this
  have w694113 : ∀ η w, D.w046811 D.y₀ *ᵥ η = I • η →
      v027078 D (g *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = v027078 D η (c.B *ᵥ w) := fun η w e => by
    have f := v761929 c v926915 v276023 h e
    have f1 := congrArg (· *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (w964983.P.v481252 (c.bij.1 v h).1 a t0).a
    simp only [← mulVec_mulVec, w617225 f] at f1
    have f2 := w366738 (w959996 t0.1) (g *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η)
    rw [f1] at f2
    have p := v908891 c v926915 v276023 m1 f2 (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := w579066 (E := (D.w046811 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) w096610
      (w778835 D.mem) (shift (w085891 c v)) (w085891 c w)
    have z' : ∀ x, v027078 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← w494863, z, map_zero]
    rw [e2 _ _ f2, w156724, w617032 a, ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((v908891 c v926915 v276023 h f w).symm.trans p)]
    simp only [w063846.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨R, hR⟩ : ∃ R, R = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * R = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := v814383 c v926915 v276023 x
    rw [hR, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : R * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hR, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * R)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.v132842 D.y₀ * g * D.e2 (c.B *ᵥ v) * D.v132842 D.y₀ + (1 - D.v132842 D.y₀))ᵀ * w825663 D.L ℂ *
      (1 + c.B * ((A - 1) * R)) = w825663 D.L ℂ := w307637 fun u x => by
    have b : ∀ s w, v027078 D (D.v132842 D.y₀ *ᵥ s) (c.B *ᵥ w) = v027078 D s (c.B *ᵥ w) := fun s w => by
      rw [← w201046, w669798 (w085891 c w)]
    have a := w694113 _ (R *ᵥ x) (w366738 D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← w156724, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = v027078 D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, w201046, w617225 (w366738 D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [w063846.w825404, w929001 c h]
  exact mul_right_cancel₀ (w084195 D.mem) (this.trans (one_mul _).symm)
theorem w592008 {f : Fin (c.N + 1) → w295602 D.n ℝ → ℂ} (hf : ∀ i, D.w750543 (f i)) {H : Fin (c.N + 1) → (Fin c.N → ℂ) → ℂ}
    {l : Fin (c.N + 1) → (Fin c.N → ℂ) →L[ℂ] ℂ} (b : ∀ i, HasFDerivAt (H i) (l i) v)
    (e : ∀ i, ∀ᶠ x in 𝓝 v, f i (c.pt (φ x)) = D.w825404 g (c.pt x) ^ k * H i x) :
    w464435 c f (c.pt (φ v)) = D.w825404 g (c.pt v) ^ ((c.N + 1) * k + 1) * (v778588 (fun i => H i v) l).det := by
  have m := t.self_of_nhds.1
  have q := w276288 (x := fun i => H i v) (x' := fun i => f i (c.pt (φ v))) (l := l)
    (l' := fun i => fderiv ℂ (fun v => f i (c.pt v)) (φ v)) (μ := fderiv ℂ (fun v => D.w825404 g (c.pt v) ^ k) v)
    (M := LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap) (fun i => (e i).self_of_nhds) fun i w => by
      rw [LinearMap.toMatrix'_mulVec]
      exact congrArg (· w) ((HasFDerivAt.comp (g := fun v => f i (c.pt v)) v (w413876 c (hf i) m).hasFDerivAt d.hasFDerivAt).unique
        ((((w413876 c (w964983.P.w006277 v990159 g).1 h).fun_pow k).hasFDerivAt.mul (b i)).congr_of_eventuallyEq (e i)))
  rw [w464435, (c.bij.1 _ m).2, pow_succ', mul_comm (c.N + 1), pow_mul, mul_assoc, ← q, mul_left_comm, w617427 c h a d t, mul_one]
end
theorem v239065 (a : D.w498032) (j : Fin a.m) : ∃ φ : ℂ × (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ p : ℂ × (Fin c.N → ℂ), 0 ≤ p.1.im → p.2 ∈ c.Ω →
    AnalyticAt ℂ φ p ∧ φ p ∈ c.Ω ∧ w165337 D (G a (Pi.single j 1) p.1) (c.pt p.2) (c.pt (φ p)) := by
  obtain ⟨F, -, hF⟩ := left c
  have a0 : ∀ v, v298013 D (D.e2 (c.B *ᵥ v)) := fun v => (w109143 D).1 _ (((w109143 D).2.2 _ w347119).2.1 _ (w669798 (w085891 c v)))
  refine ⟨fun p => F (D.co D.y₀ (w007744 D.y₀ (G a (Pi.single j 1) p.1 * D.e2 (c.B *ᵥ p.2)))), fun p z m => ?_⟩
  obtain ⟨y, t⟩ := w816584 (c.bij.1 _ m).1 (a := a) (w761881 j) p.1 z
  have t' := (w354353 w109143 w347119 (a0 p.2) (w929001 c m ▸ (((v157470 D).1 _ w347119).2 _ (c.bij.1 _ m).1).2.1) (w667625 _ _ _)).1 t
  refine ⟨((LinearMap.toContinuousLinearMap F).analyticAt _).comp (w754151 w109143 w557745 w347119
    (G := fun p : ℂ × (Fin c.N → ℂ) => G a (Pi.single j 1) p.1 * D.e2 (c.B *ᵥ p.2)) (w508730.mul
      (fun i l => AnalyticAt.comp (g := fun ζ => G a (Pi.single j 1) ζ i l) (w168052 _ _ _ i l) analyticAt_fst)
      (w863079.e2 (w402188.2 (((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt _).comp analyticAt_snd))))
    (fun q => w165106 (w667625 _ _ _) (a0 _)) t').2.2, ?_⟩
  beta_reduce
  rw [w911380 w109143 w347119 (w165106 (w667625 _ _ _) (a0 _)) t', hF y t.1, (c.bij.2 y t.1).2.1]
  exact ⟨(c.bij.2 y t.1).1, t⟩
theorem w875525 {a : D.w498032} {j : Fin a.m} {v : Fin c.N → ℂ} (h : v ∈ c.Ω) {φ : ℂ × (Fin c.N → ℂ) → Fin c.N → ℂ}
    (hφ : ∀ p : ℂ × (Fin c.N → ℂ), 0 ≤ p.1.im → p.2 ∈ c.Ω →
      AnalyticAt ℂ φ p ∧ φ p ∈ c.Ω ∧ w165337 D (G a (Pi.single j 1) p.1) (c.pt p.2) (c.pt (φ p))) :
    φ (0, v) = v ∧ ∃ n, n ≠ 0 ∧ HasDerivAt (fun ζ : ℂ => φ (ζ, v)) n 0 := by
  have hx := (c.bij.1 v h).1
  have r : ∀ u : ℝ, c.pt (φ (u, v)) = w277091 (u • w283547 (a.N j)) *ᵥ c.pt v := fun u => by
    rw [← w115279, ← w911380 w109143 hx (w667625 _ _ _) (w018793 a _ hx u), w911380 w109143 hx (w667625 _ _ _) (hφ (u, v) le_rfl h).2.2]
  have w575353 : φ (0, v) = v := by
    rw [← (c.bij.1 _ (hφ (0, v) le_rfl h).2.1).2, show c.pt (φ (0, v)) = _ from r 0, w221752]
    simp [(c.bij.1 v h).2]
  have n := ((hφ (0, v) le_rfl h).1.comp (f := fun ζ : ℂ => (ζ, v)) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  generalize deriv (φ ∘ fun ζ : ℂ => (ζ, v)) 0 = n' at n
  refine ⟨w575353, n', fun e => w528074 a hx j ?_, n⟩
  have n1 : HasDerivAt (fun u : ℝ => φ (u, v)) n' 0 := hasDerivAt_pi.2 fun l => (hasDerivAt_pi.1 n l).comp_ofReal (z := 0)
  have b := (c.w464246.1 v h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 n1 w575353.symm
  rw [e, map_zero] at b
  simp only [Function.comp_def, r, w221752, smul_lie, lie_smul] at b
  simpa using ((((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add _).fun_add (((hasDerivAt_id' (0 : ℝ)).fun_smul
    ((hasDerivAt_id' (0 : ℝ)).smul_const _)).fun_const_smul _)).unique b
omit c in
theorem w583530 {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Θ : Fin (N + 1) → E → ℂ} {p : ℝ → E} {p₀ : E}
    (A : (Fin N → ℂ) →L[ℂ] E) (a : ∀ i, AnalyticAt ℂ (Θ i) p₀) (l : Tendsto p atTop (𝓝 p₀))
    (z : (v778588 (fun i => Θ i p₀) fun i => (fderiv ℂ (Θ i) p₀).comp A).det = 0) :
    Tendsto (fun t => (v778588 (fun i => Θ i (p t)) fun i => (fderiv ℂ (Θ i) (p t)).comp A).det) atTop (𝓝 0) := by
  rw [← z]
  exact (continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun s => Fin.cases
    ((a i).continuousAt.tendsto.comp l) (fun s => ((a i).fderiv.continuousAt.clm_apply
      (continuousAt_const (y := A (Pi.single s 1)))).tendsto.comp l) s)

set_option maxHeartbeats 800000 in
theorem w144888 (M0 : 0 < M) {f : Fin (c.N + 1) → w295602 D.n ℝ → ℂ} (hf : ∀ i, D.w387038 M k (f i)) : w854751 D ((c.N + 1) * k + 1) (w464435 c f) := by
  intro a x hx j y hy
  obtain ⟨η, w512593, O, w968591, o', -, H⟩ := w541791 D M a {x} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  choose Θ a1 a2 _ using fun i => H k (f i) (hf i)
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x hx).1, (c.bij.2 x hx).2.1⟩
  obtain ⟨φ, hφ⟩ := v239065 c a j
  obtain ⟨B, hB⟩ : ∃ B : (Fin c.N → ℂ) →L[ℂ] w295602 D.n ℂ, ∀ x, B x = c.B *ᵥ x := ⟨LinearMap.toContinuousLinearMap c.B.mulVecLin, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ → Fin a.m → ℂ, ∀ ζ, q ζ = fun l => ex (Pi.single (M := fun _ => ℂ) j ζ l / (2 * M)) := ⟨_, fun _ => rfl⟩
  obtain ⟨q₀, h0⟩ : ∃ q₀ : Fin a.m → ℂ, ∀ l, q₀ l = if l = j then 0 else 1 := ⟨_, fun _ => rfl⟩
  have w370381 : B v ∈ O := o' ⟨_, rfl, (w929001 c h).trans (hB v).symm⟩
  have w846961 : ∀ᶠ x in 𝓝 v, x ∈ c.Ω ∧ B x ∈ O := (c.op.1.eventually_mem h).and ((B.continuous.tendsto v).eventually (w968591.eventually_mem w370381))
  have w233073 : ∀ ζ : ℂ, 0 ≤ ζ.im → ∀ l, -η < (Pi.single (M := fun _ => ℂ) j ζ l).im := fun ζ z l => by
    by_cases e : l = j
    · rw [e, Pi.single_eq_same]; linarith
    · simp [e, w512593]
  replace a2 : ∀ i x, x ∈ c.Ω ∧ B x ∈ O → ∀ ζ y, 0 ≤ ζ.im → w165337 D (G a (Pi.single j 1) ζ) (c.pt x) y →
      f i y = D.w825404 (G a (Pi.single j 1) ζ) (c.pt x) ^ k * Θ i (q ζ, B x) := fun i x m ζ y z t => by
    rw [w648397] at t ⊢
    rw [← a2 i _ (c.bij.1 x m.1).1 (by rw [w929001 c m.1, ← hB]; exact m.2) _ y (w233073 ζ z) t, w929001 c m.1, hq, hB, mul_comm]
  have m0 : q₀ ∈ Metric.ball 0 (Real.exp (Real.pi * η / M)) := Metric.closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity))
    (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => by rw [h0]; split_ifs <;> simp))
  have lq : ∀ u : ℝ, Tendsto (fun t : ℝ => q (I * t + u)) atTop (𝓝 q₀) := fun u => tendsto_pi_nhds.2 fun l => by
    simp only [hq, h0]
    split_ifs with e
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [w650644 M0, e, Pi.single_eq_same, add_im, I_mul_im, ofReal_re, ofReal_im, add_zero]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    · simp [e, ex]
  have w702372 := lq 0
  simp only [ofReal_zero, add_zero] at w702372
  have it : ∀ t : ℝ, 0 ≤ t → 0 ≤ (I * t).im := fun t h => by simpa using h
  have fd : ∀ i, ∀ r ∈ Metric.ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)), HasFDerivAt (fun x => Θ i (r, B x))
      ((fderiv ℂ (Θ i) (r, B v)).comp ((0 : _ →L[ℂ] _).prod B)) v := fun i r m =>
    HasFDerivAt.comp (g := Θ i) v (a1 i _ ⟨m, w370381⟩).differentiableAt.hasFDerivAt ((hasFDerivAt_const r v).prodMk B.hasFDerivAt)
  have z : (v778588 (fun i => Θ i (q₀, B v)) fun i => (fderiv ℂ (Θ i) (q₀, B v)).comp ((0 : _ →L[ℂ] _).prod B)).det = 0 := by
    obtain ⟨w575353, n', n0, n⟩ := w875525 c h hφ
    have μ := ((w253892 a (Pi.single j 1) 1 (c.pt v) 0).differentiableAt.fun_pow k).hasDerivAt
    have n1 := n.continuousAt.tendsto.comp (continuous_ofReal.tendsto 0)
    rw [w575353] at n1
    refine w646644 n0 fun i => ((((fd i _ m0).comp_hasDerivAt_of_eq 0 n w575353.symm).comp_ofReal
      (z := 0)).unique (((μ.const_mul _).comp_ofReal (z := 0)).congr_of_eventuallyEq ((n1.eventually w846961).mono fun u m => ?_)))
    replace m : φ (u, v) ∈ c.Ω ∧ B (φ (u, v)) ∈ O := m
    refine tendsto_nhds_unique_of_eventuallyEq ((a1 i (q₀, B (φ (u, v))) ⟨m0, m.2⟩).continuousAt.tendsto.comp
      (w702372.prodMk_nhds tendsto_const_nhds)) (((a1 i (q₀, B v) ⟨m0, w370381⟩).continuousAt.tendsto.comp
        ((lq u).prodMk_nhds tendsto_const_nhds)).mul_const _) ((eventually_ge_atTop 0).mono fun t t0 => ?_)
    have t1 := (hφ (u, v) le_rfl h).2.2
    have t2 := (hφ (I * t, _) (it t t0) m.1).2.2
    have w823203 := (w354353 w109143 hx (w667625 _ _ _) t1 (w667625 _ _ _)).1 t2
    rw [← w726535] at w823203
    have e := (a2 i _ m _ _ (it t t0) t2).symm.trans (a2 i v ⟨h, w370381⟩ _ _ (by simpa using t0) w823203)
    rw [w726535, w982918 hx t1, mul_pow, mul_assoc] at e
    simpa only [one_mul, mul_comm, Function.comp] using mul_left_cancel₀ (pow_ne_zero _ (w452934 t1.1 t2)) e
  refine (w583530 _ (fun i => a1 i _ ⟨m0, w370381⟩) (w702372.prodMk_nhds tendsto_const_nhds) z).congr' ((eventually_ge_atTop 0).mono fun t t0 => ?_)
  have t1 := hφ (I * t, v) (it t t0) h
  have w := w592008 c h (w667625 a (Pi.single j 1) (I * t)) (φ := fun x => φ (I * t, x)) (k := k)
    (t1.1.comp (f := fun x => (I * t, x)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    (w846961.mono fun x m => (hφ (I * t, x) (it t t0) m.1).2) (fun i => (hf i).1.1) (fun i => fd i _ (hq _ ▸ w964983.Y.w179394 M0 (w233073 _ (it t t0))))
    fun i => w846961.mono fun x m => a2 i x m _ _ (it t t0) (hφ (I * t, x) (it t t0) m.1).2.2
  beta_reduce
  rw [← w911380 w109143 hx (w964983.Y.w038680 w109143 a _) (hy t t0), ← w648397, w911380 w109143 hx (w667625 _ _ _) t1.2.2, w,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (w452934 hx t1.2.2))]

end w581521.w926680.H
