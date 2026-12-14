import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Data.Int.Star
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Algebra.MvPolynomial

namespace w403962.v310521

open MvPolynomial

def w950495 {A Ω J : Type} [CommRing A] [Field Ω] {ι : J → Type} (e : A →+* Ω)
    (S : Finset (MvPolynomial (Σ j, ι j) A)) (P : ∀ j, ι j → Ω) : Prop :=
  ∀ c : J → Ω, ∀ m ∈ S, eval₂ e (fun x => c x.1 * P x.1 x.2) m = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure w213930 {ι : Type} [Fintype ι] (U : Set E) (f : E → ι → ℂ) : Prop where
  isOpen : IsOpen U
  conn : IsPreconnected U
  w464246 : AnalyticOnNhd ℂ f U
  ne : ∀ u ∈ U, f u ≠ 0
  w115587 : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ u ∈ U, ∃ k ∈ K, ∃ c : ℂ, f u = c • f k
  w729444 : ∀ u ∈ U, ∀ (t : E) (c : ℂ), fderiv ℂ f u t = c • f u → t = 0

structure w518533 {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)] (U : Set E)
    (f : ∀ j, E → ι j → ℂ) : Prop where
  isOpen : IsOpen U
  conn : IsPreconnected U
  w464246 : ∀ j, AnalyticOnNhd ℂ (f j) U
  ne : ∀ u ∈ U, ∀ j, f j u ≠ 0
  w115587 : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ u ∈ U, ∃ k ∈ K, ∀ j, ∃ c : ℂ, f j u = c • f j k
  w729444 : ∀ u ∈ U, ∀ t : E, (∀ j, ∃ c : ℂ, fderiv ℂ (f j) u t = c • f j u) → t = 0

end w403962.v310521

namespace w403962.v310521

open MvPolynomial Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι κ : Type} [Fintype ι] [Fintype κ]
  {U : Set E} {f : E → ι → ℂ}

def w326691 (U : Set E) (f : E → ι → ℂ) : Set (ι → ℂ) := {z | ∃ u ∈ U, ∃ c : ℂ, z = c • f u}

theorem w699959 (h : w213930 U f) : IsClosed (w326691 U f) := by
  obtain ⟨K, hK, KU, hc⟩ := h.w115587
  have w130284 : ContinuousOn f K := h.w464246.continuousOn.mono KU
  obtain ⟨m, m0, hm⟩ := hK.exists_forall_le' w130284.norm (a := 0) fun k hk =>
    norm_pos_iff.2 (h.ne k (KU hk))
  refine isClosed_of_closure_subset fun v w573381 => ?_
  have cp : IsCompact ((fun w : ℂ × E => w.1 • f w.2) ''
      Metric.closedBall 0 ((‖v‖ + 1) / m) ×ˢ K) :=
    ((isCompact_closedBall _ _).prod hK).image_of_continuousOn
      (continuousOn_fst.smul (w130284.comp continuousOn_snd fun _ hw => hw.2))
  obtain ⟨w, hw, rfl⟩ := closure_minimal (t := (fun w : ℂ × E => w.1 • f w.2) ''
    Metric.closedBall 0 ((‖v‖ + 1) / m) ×ˢ K) (by
      rintro _ ⟨hz, u, hu, c, rfl⟩
      obtain ⟨k, hk, c', e⟩ := hc u hu
      rw [e, smul_smul] at hz ⊢
      refine ⟨(c * c', k), ⟨?_, hk⟩, rfl⟩
      have := (norm_lt_of_mem_ball hz).le
      rw [norm_smul] at this
      rw [mem_closedBall_zero_iff, le_div_iff₀ m0]
      exact (mul_le_mul_of_nonneg_left (hm k hk) (norm_nonneg _)).trans this) cp.isClosed
    (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, w573381⟩)
  exact ⟨w.2, KU hw.2, w.1, rfl⟩

theorem w006206 (h : w213930 U f) {w : ℂ × E} (hw : w.2 ∈ U) :
    AnalyticAt ℂ (fun w : ℂ × E => w.1 • f w.2) w :=
  analyticAt_fst.smul ((h.w464246 _ hw).comp analyticAt_snd)

theorem w605251 (P : MvPolynomial ι ℂ) (z : ι → ℂ) :
    AnalyticAt ℂ (fun z => eval z P) z :=
  AnalyticOnNhd.eval_mvPolynomial P z trivial

theorem w447680 (h : w213930 U f) {P Q : MvPolynomial ι ℂ}
    (e : ∀ z ∈ w326691 U f, eval z (P * Q) = 0) :
    (∀ z ∈ w326691 U f, eval z P = 0) ∨ ∀ z ∈ w326691 U f, eval z Q = 0 := by
  refine or_iff_not_imp_left.2 fun hP => ?_
  push Not at hP
  obtain ⟨_, ⟨u, hu, c, rfl⟩, hP⟩ := hP
  have w464246 : ∀ P : MvPolynomial ι ℂ, AnalyticOnNhd ℂ (fun w : ℂ × E => eval (w.1 • f w.2) P)
      (Set.univ ×ˢ U) :=
        fun P w hw => (w605251 P _).comp (w006206 h hw.2)
  have := (w464246 Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_univ.prod h.conn)
    (z₀ := (c, u)) ⟨trivial, hu⟩ (by
      filter_upwards [(w464246 P (c, u) ⟨trivial, hu⟩).continuousAt.eventually_ne hP,
        continuousAt_snd.eventually (h.isOpen.mem_nhds hu)] with w h1 h2
      exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (e _ ⟨_, h2, _, rfl⟩))).resolve_left h1)
  rintro _ ⟨u, hu, c, rfl⟩
  exact this (x := (c, u)) ⟨trivial, hu⟩

theorem w320681 (Q : Polynomial (MvPolynomial κ ℂ)) (p : (κ → ℂ) × ℂ) :
    AnalyticAt ℂ (fun p : (κ → ℂ) × ℂ => Q.eval₂ (eval p.1) p.2) p := by
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => simp only [Polynomial.eval₂_add]; exact ha.add hb
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial]
    exact ((w605251 a _).comp analyticAt_fst).mul (analyticAt_snd.pow n)

theorem w716500 (Q : Polynomial (MvPolynomial κ ℂ)) (p : (κ → ℂ) × ℂ) :
    fderiv ℂ (fun p : (κ → ℂ) × ℂ => Q.eval₂ (eval p.1) p.2) p (0, 1) =
      (Q.map (eval p.1)).derivative.eval p.2 := by
  have a := (w320681 Q p).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl
  exact a.unique (((Q.map (eval p.1)).hasDerivAt p.2).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (Polynomial.eval_map _ _).symm))

theorem w963678 [FiniteDimensional ℂ E] (h : w213930 U f)
    (hκ : Fintype.card κ ≤ Module.finrank ℂ E + 1) {u : E} (hu : u ∈ U) {c : ℂ} (hc : c ≠ 0)
    {Ψ : (ι → ℂ) → (κ → ℂ) × ℂ} (hΨ : AnalyticAt ℂ Ψ (c • f u)) {q : (κ → ℂ) × ℂ → ℂ}
    (hq : AnalyticAt ℂ q (Ψ (c • f u))) (hq' : fderiv ℂ q (Ψ (c • f u)) (0, 1) ≠ 0)
    {Φ : (κ → ℂ) × ℂ → ι → ℂ} (hΦ : DifferentiableAt ℂ Φ (Ψ (c • f u)))
    (h₁ : ∀ z ∈ w326691 U f, q (Ψ z) = 0) (h₂ : ∀ᶠ z in 𝓝 (c • f u), z ∈ w326691 U f →
      Φ (Ψ z) = z) :
    ∀ᶠ p in 𝓝 (Ψ (c • f u)), q p = 0 → ∃ z ∈ w326691 U f, Ψ z = p := by
  have := FiniteDimensional.complete ℂ E
  have w020604 := w006206 h (w := (c, u)) hu
  have w576628 : AnalyticAt ℂ (fun w : ℂ × E => Ψ (w.1 • f w.2)) (c, u) := hΨ.comp_of_eq w020604 rfl
  have w614768 := w576628.hasStrictFDerivAt
  generalize fderiv ℂ (fun w : ℂ × E => Ψ (w.1 • f w.2)) (c, u) = Γ' at w614768
  have w535036 : ∀ᶠ w : ℂ × E in 𝓝 (c, u), w.2 ∈ U :=
    continuousAt_snd.eventually (h.isOpen.mem_nhds hu)
  have sq := hq.hasStrictFDerivAt
  generalize fderiv ℂ q (Ψ (c • f u)) = q' at sq hq'
  have lin : ∀ η : ℂ, q' (0, η) = η * q' (0, 1) := fun η => by
    rw [← smul_eq_mul, ← map_smul]
    simp
  have e1 : q'.comp Γ' = 0 := (sq.hasFDerivAt.comp (c, u) w614768.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℂ) (c, u)).congr_of_eventuallyEq
      (w535036.mono fun w hw => h₁ _ ⟨_, hw, _, rfl⟩))
  have w506766 := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, u))).smul
    ((h.w464246 u hu).differentiableAt.hasFDerivAt.comp (c, u) hasFDerivAt_snd)
  have e2 := (hΦ.hasFDerivAt.comp (c, u) w614768.hasFDerivAt).unique (w506766.congr_of_eventuallyEq (by
    filter_upwards [w535036, w020604.continuousAt.eventually h₂] with w a b
    exact b ⟨_, a, _, rfl⟩))
  have inj : Function.Injective ((ContinuousLinearMap.fst ℂ _ _).comp Γ').toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, t⟩ e
    have k : Γ' (a, t) = (0, (Γ' (a, t)).2) := Prod.ext e rfl
    have w456038 := DFunLike.congr_fun e1 (a, t)
    rw [ContinuousLinearMap.comp_apply, k, lin] at w456038
    rw [(mul_eq_zero.1 w456038).resolve_right hq'] at k
    have w475049 := DFunLike.congr_fun e2 (a, t)
    rw [ContinuousLinearMap.comp_apply, k, Prod.mk_zero_zero, map_zero] at w475049
    have w303567 : c • fderiv ℂ f u t + a • f u = 0 := by simpa using w475049.symm
    obtain rfl := h.w729444 u hu t (-(c⁻¹ * a)) (by
      rw [neg_smul, mul_smul, ← smul_neg, eq_inv_smul_iff₀ hc]
      exact eq_neg_of_add_eq_zero_left w303567)
    rw [map_zero, smul_zero, zero_add] at w303567
    rw [(smul_eq_zero.1 w303567).resolve_right (h.ne u hu)]
    rfl
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective inj) (by simpa [add_comm] using hκ))).1 inj
  have op := ((ContinuousLinearMap.fst ℂ _ _).hasStrictFDerivAt.comp (c, u) w614768).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 sj)
  have lo := sq.isLittleO.def (half_pos (norm_pos_iff.2 hq'))
  rw [nhds_prod_eq, eventually_prod_iff] at lo
  obtain ⟨pa, a, pb, b, lo⟩ := lo
  have W := image_mem_map (m := fun w : ℂ × E => (Ψ (w.1 • f w.2)).1)
    (w535036.and (w576628.continuousAt.eventually b))
  filter_upwards [a, continuousAt_fst.eventually (op.ge W)] with p p1 ⟨w, ⟨w247127, w187560⟩, e⟩ p0
  refine ⟨_, ⟨_, w247127, w.1, rfl⟩, ?_⟩
  have k := lo p1 w187560
  have z := h₁ _ ⟨_, w247127, w.1, rfl⟩
  generalize Ψ (w.1 • f w.2) = p' at k e z
  have w456038 : p - p' = (0, p.2 - p'.2) := Prod.ext (sub_eq_zero.2 e.symm) rfl
  simp only [p0, z, w456038] at k
  rw [lin, sub_self, zero_sub, norm_neg, norm_mul, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)] at k
  refine Prod.ext e (sub_eq_zero.1 (norm_le_zero_iff.1 ?_)).symm
  nlinarith [norm_pos_iff.2 hq', norm_nonneg (p.2 - p'.2)]

theorem w472801 {Q : Polynomial (MvPolynomial κ ℂ)} (hm : Q.Monic) (w009972 : κ → ℂ) :
    ∃ C : ℝ, ∀ η ∈ Metric.closedBall w009972 1, ∀ t, Q.eval₂ (eval η) t = 0 → ‖t‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall w009972 1).exists_bound_of_continuousOn
    (f := fun η (k : Fin Q.natDegree) => eval η (Q.coeff k))
    (continuous_pi fun k => MvPolynomial.continuous_eval _).continuousOn
  refine ⟨B + 1, fun η hη t ht => ?_⟩
  have := Polynomial.IsRoot.norm_lt_cauchyBound (hm.map (eval η)).ne_zero
    ((Polynomial.eval_map _ _).trans ht)
  rw [Polynomial.cauchyBound, (hm.map _).leadingCoeff, nnnorm_one, div_one,
    hm.natDegree_map] at this
  have k : (Finset.range Q.natDegree).sup (‖(Q.map (eval η)).coeff ·‖₊) ≤
      ‖fun k : Fin Q.natDegree => eval η (Q.coeff k)‖₊ := Finset.sup_le fun k hk => by
    rw [Polynomial.coeff_map]
    exact nnnorm_le_pi_nnnorm (fun k : Fin Q.natDegree => eval η (Q.coeff k))
      ⟨k, Finset.mem_range.1 hk⟩
  have k' : ‖t‖ ≤ ‖fun k : Fin Q.natDegree => eval η (Q.coeff k)‖ + 1 := by
    exact_mod_cast this.le.trans (add_le_add_left k 1)
  linarith [hB η hη]

theorem w996921 {p : Polynomial ℂ} (hm : p.Monic) {t : ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (h : ‖p.eval t‖ < δ ^ p.natDegree) : ∃ r, p.eval r = 0 ∧ ‖t - r‖ < δ := by
  by_contra c
  push Not at c
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, δ ≤ ‖t - r‖) → δ ^ s.card ≤ ‖(s.map (t - ·)).prod‖ :=
    fun s => Multiset.induction_on s (by simp) fun a s ih hs => by
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
      exact mul_le_mul (hs a (Multiset.mem_cons_self _ _))
        (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)) (by positivity) (norm_nonneg _)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hm,
    (IsAlgClosed.splits p).natDegree_eq_card_roots] at h
  exact h.not_ge (k _ fun r hr => c r (Polynomial.isRoot_of_mem_roots hr))

theorem w834890 {D : MvPolynomial κ ℂ} (h : D ≠ 0) (w009972 : κ → ℂ) :
    ∃ᶠ η in 𝓝 w009972, eval η D ≠ 0 := fun c => h (MvPolynomial.funext fun _ =>
  (AnalyticOnNhd.eval_mvPolynomial D).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (z₀ := w009972) trivial (c.mono fun _ e => not_not.1 e) trivial)

end w403962.v310521

namespace w403962.v310521

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {f : E → ι → ℂ}
section
open Filter Topology Asymptotics Metric

omit [Fintype ι] in
theorem w032387 {Q : MvPolynomial ι ℂ} {l : ℕ} (h : Q.IsHomogeneous l)
    (c : ℂ) (v : ι → ℂ) :
    eval (c • v) Q = c ^ l * eval v Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← h.degree_eq_sum_deg_support hd]
  ring

theorem w032085 {B : Type} [Fintype B] (G : B → E → ℂ) {a : E} (h : ∀ β,
    AnalyticAt ℂ (G β) a)
    (N : ℕ) : ∃ D : (Fin (Module.finrank ℂ E) → Fin N) → B → ℂ, ∀ c : B → ℂ,
      (∀ α, ∑ β, c β * D α β = 0) →
        (fun y => ∑ β, c β * G β (a + y)) =O[𝓝 0] fun y => ‖y‖ ^ N := by
  classical
  let b := Module.finBasis ℂ E
  let τ : (Σ j : Fin N, Fin j → Fin (Module.finrank ℂ E)) → Fin (Module.finrank ℂ E) → Fin N :=
    fun x i => ⟨Fintype.card {k // x.2 k = i},
      ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)).trans_lt x.1.2⟩
  let L : (Σ j : Fin N, Fin j → Fin (Module.finrank ℂ E)) → B → ℂ :=
    fun x β => iteratedFDeriv ℂ x.1 (G β) a fun k => b (x.2 k)
  have key : ∀ x x', τ x = τ x' → L x = L x' := by
    rintro ⟨j, v⟩ ⟨j', v'⟩ e
    let σ : Fin j ≃ Fin j' := Equiv.ofFiberEquiv (f := v) (g := v') fun i =>
      Fintype.equivOfCardEq (congrArg Fin.val (congrFun e i))
    have hσ (k) : v' (σ k) = v k := Equiv.ofFiberEquiv_map (f := v) (g := v') _ k
    obtain rfl : j = j' := Fin.ext (Fin.equiv_iff_eq.1 ⟨σ⟩)
    funext β
    have := (h β).contDiffAt.iteratedFDeriv_comp_perm (fun k => b (v' k)) σ
    simp only [Function.comp_def, hσ] at this
    exact this
  refine ⟨fun α => if e : ∃ x, τ x = α then L e.choose else 0, fun c hc => ?_⟩
  have h1 (x) : ∑ β, c β * L x β = 0 := by
    have e : ∃ x', τ x' = τ x := ⟨x, rfl⟩
    have := hc (τ x)
    beta_reduce at this
    rwa [dite_eq_left e, key _ _ e.choose_spec] at this
  have h2 (j) (hj : j < N) (y : E) : ∑ β, c β * iteratedFDeriv ℂ j (G β) a (fun _ => y) = 0 := by
    have := Module.Basis.ext_multilinear (f := ∑ β,
      c β • (iteratedFDeriv ℂ j (G β) a).toMultilinearMap)
      (g := 0) (fun _ => b) fun v => by simpa using h1 ⟨⟨j, hj⟩, v⟩
    simpa using DFunLike.congr_fun this fun _ => y
  choose p hp using h
  refine (IsBigO.sum (s := Finset.univ) fun β _ =>
    ((hp β).isBigO_sub_partialSum_pow N).const_mul_left (c β)).congr_left fun y => ?_
  simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, FormalMultilinearSeries.partialSum,
    Finset.mul_sum,
    sub_eq_self]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 j.factorial_ne_zero) ?_
  rw [mul_zero, ← h2 j (Finset.mem_range.1 hj) y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  obtain ⟨r, hr⟩ := hp β
  rw [← hr.factorial_smul y j, nsmul_eq_mul]
  ring

omit [FiniteDimensional ℂ E] in
private theorem w947751 (h : w213930 U f) (Q : MvPolynomial ι ℂ) {u : E}
    (hu : u ∈ U) :
    AnalyticAt ℂ (fun x => eval (f x) Q) u :=
  AnalyticAt.aeval_mvPolynomial (fun i => analyticAt_pi_iff.1 (h.w464246 u hu) i) Q

private theorem w415834 (h : w213930 U f) :
    ∃ (A : Finset E) (L : ℕ), ↑A ⊆ U ∧ ∀ (l N : ℕ)
    (Q : MvPolynomial ι ℂ), Q.IsHomogeneous l → L * l ≤ N →
    (∀ a ∈ A, (fun y => eval (f (a + y)) Q) =O[𝓝 0] fun y => ‖y‖ ^ (N + 1)) →
      ∀ u ∈ U, eval (f u) Q = 0 := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, w456038, w475049, w303567⟩ := h.w115587
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨∅, 0, by simp, fun _ _ _ _ _ _ u hu => by simpa using w303567 u hu⟩
  obtain ⟨δ, δ0, hδ⟩ := w456038.exists_cthickening_subset_open h.isOpen w475049
  obtain ⟨A, a1, a2, a3⟩ := w456038.finite_cover_balls (half_pos δ0)
  obtain ⟨M, hM⟩ := (w456038.cthickening (r := δ)).exists_bound_of_continuousOn
    (h.w464246.continuousOn.mono hδ)
  obtain ⟨x₀, x1, w838305⟩ := w456038.exists_isMinOn ne (h.w464246.continuousOn.mono w475049).norm
  have m0 : 0 < ‖f x₀‖ := norm_pos_iff.2 (h.ne _ (w475049 x1))
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (M / ‖f x₀‖) (one_lt_two (α := ℝ))
  refine ⟨a2.toFinset, L, by simpa using a1.trans w475049, fun l N Q hQ hN H => ?_⟩
  have w032096 : ContinuousOn (fun x => eval (f x) Q) U := fun u hu =>
    (w947751 h Q hu).continuousAt.continuousWithinAt
  obtain ⟨z, w617143, w020316⟩ := w456038.exists_isMaxOn ne (w032096.mono w475049).norm
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 (a3 w617143)
  have sub : ball a δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening (a1 ha) δ)
  have H' : (fun w => eval (f w) Q) =O[𝓝 a] fun w => ‖w - a‖ ^ (N + 1) := by
    have := (H a (a2.mem_toFinset.2 ha)).comp_tendsto
      (k := fun w => w - a) (l' := 𝓝 a) (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have w586492 : eval (f a) Q = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := fun w => eval (f w) Q)
    (R₂ := 2 ^ N * ‖eval (f z) Q‖) (n := N)
    (fun w hw => (w947751 h Q (hδ (sub hw))).differentiableAt.differentiableWithinAt)
    (fun w hw => by
      obtain ⟨k, hk, c, e⟩ := w303567 w (hδ (sub hw))
      have c1 : ‖c‖ ≤ 2 ^ L := by
        refine le_trans ?_ hL.le
        rw [le_div_iff₀ m0]
        refine (mul_le_mul_of_nonneg_left (w838305 hk) (norm_nonneg c)).trans ?_
        rw [← norm_smul, ← e]
        exact hM w (sub hw)
      beta_reduce
      rw [w586492, mem_closedBall_zero_iff, e, w032387 hQ, norm_mul, norm_pow]
      refine mul_le_mul ((pow_le_pow_left₀ (norm_nonneg c) c1 l).trans ?_) (w020316 hk) (norm_nonneg _)
        (by positivity)
      rw [← pow_mul]
      exact pow_le_pow_right₀ one_le_two hN)
    (by
      simp only [w586492, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow N.lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (ball_subset_ball (half_le_self δ0.le) hz)
  have d : dist z a / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ δ0]
    linarith [mem_ball.1 hz]
  rw [w586492, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d _)
    (by positivity))
  rw [pow_succ, mul_right_comm, ← mul_assoc, ← mul_pow] at S
  norm_num at S
  intro u hu
  obtain ⟨k, hk, c, e⟩ := w303567 u hu
  have : ‖eval (f k) Q‖ ≤ ‖eval (f z) Q‖ := w020316 hk
  rw [e, w032387 hQ, norm_le_zero_iff.1 (by
    linarith : ‖eval (f k) Q‖ ≤ 0), mul_zero]

end

theorem w213930.w131308 (h : w213930 U f) {κ : Type} [Fintype κ]
    (hκ : Module.finrank ℂ E + 1 < Fintype.card κ) (y : κ → MvPolynomial ι ℂ) :
    ∃ P : MvPolynomial κ ℂ, P ≠ 0 ∧
      ∀ u ∈ U, ∀ c : ℂ, eval (fun j => eval (c • f u) (y j)) P = 0 := by
  classical
  obtain ⟨A, L, hA, H⟩ := w415834 h
  obtain ⟨d, hd⟩ : ∃ d, ∑ j, (y j).totalDegree = d := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, A.card * ((d + 1) * (L * d + 1) ^ Module.finrank ℂ E) = k := ⟨_, rfl⟩
  let m : (κ → Fin (k + 1)) → MvPolynomial ι ℂ := fun β => ∏ j, y j ^ (β j).1
  choose D hD using fun (a : A) (l : Fin (k * d + 1)) =>
    w032085 (fun β x => eval (f x) (homogeneousComponent l (m β)))
      (a := a)
      (fun β => w947751 h _ (hA a.2))
      (L * (k * d) + 1)
  let T : Matrix (A × Fin (k * d + 1) × (Fin (Module.finrank ℂ E) → Fin (L * (k * d) + 1)))
    (κ → Fin (k + 1)) ℂ := fun x β => D x.1 x.2.1 x.2.2 β
  obtain ⟨c, c1, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun]
      calc _ ≤ A.card * ((d + 1) * (k + 1) * ((L * d + 1) * (k + 1)) ^ Module.finrank ℂ E) := by
            gcongr <;> nlinarith [Nat.zero_le (L * d), Nat.zero_le k, Nat.zero_le d]
        _ = k * (k + 1) ^ (Module.finrank ℂ E + 1) := by
            rw [mul_pow, pow_succ]
            linear_combination ((k + 1) ^ Module.finrank ℂ E * (k + 1)) * hk
        _ < (k + 1) ^ (Module.finrank ℂ E + 1 + 1) := by
            rw [pow_succ' _ (_ + 1)]
            exact Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)
        _ ≤ _ := Nat.pow_le_pow_right k.succ_pos hκ))
  let e : (κ → Fin (k + 1)) → κ →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have w070244 : Function.Injective e := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (e β) (c β), fun z => c0 (funext fun β => ?_), fun u hu t => ?_⟩
  · simpa [coeff_sum, coeff_monomial, w070244.eq_iff] using congrArg (fun q : MvPolynomial _ _ =>
      q.coeff (e β)) z
  have e1 : eval (fun j => eval (t • f u) (y j)) (∑ β, monomial (e β) (c β)) =
      eval (t • f u) (∑ β, c β • m β) := by
    simp [eval_monomial, Finsupp.prod_fintype, e, m, smul_eval]
  have dg : (∑ β, c β • m β).totalDegree ≤ k * d := by
    refine totalDegree_finsetSum_le fun β _ => (totalDegree_smul_le _ _).trans
      ((totalDegree_finsetProd _ _).trans ?_)
    rw [← hd, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (β j).2))
  rw [e1, ← sum_homogeneousComponent (∑ β, c β • m β), map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  have l1 : l ≤ k * d := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans dg
  rw [w032387 (homogeneousComponent_isHomogeneous l _),
    H l (L * (k * d)) _
    (homogeneousComponent_isHomogeneous l _) (Nat.mul_le_mul_left _ l1) (fun a ha => ?_) u hu,
    mul_zero]
  refine (hD ⟨a, ha⟩ ⟨l, Nat.lt_succ_of_le l1⟩ c fun α => ?_).congr_left fun w => ?_
  · have := congrFun (LinearMap.mem_ker.1 c1) (⟨a, ha⟩, ⟨l, Nat.lt_succ_of_le l1⟩, α)
    exact (Finset.sum_congr rfl fun β _ => mul_comm _ _).trans this
  · simp [smul_eval]

end w403962.v310521
