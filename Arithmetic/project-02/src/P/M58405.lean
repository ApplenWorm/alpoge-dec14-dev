import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Algebra.MvPolynomial

namespace w277889

open MvPolynomial Filter Topology

private theorem w879835 {h : ℂ → ℂ} {K : ℝ} {e : ℕ} (hK : 0 ≤ K)
    (hd : Differentiable ℂ h)
    (hb : ∀ s, ‖h s‖ ≤ K * (1 + ‖s‖) ^ e) :
      ∃ p : Polynomial ℂ, p.degree < (e + 1 : ℕ) ∧ ∀ s, h s = p.eval s := by
  have zero (n : ℕ) (hn : e < n) : iteratedDeriv n h 0 = 0 := by
    have lim : Tendsto (fun R : ℝ => n.factorial * (K * 2 ^ e) / R) atTop (𝓝 0) :=
      tendsto_id.const_div_atTop _
    refine norm_le_zero_iff.1 (ge_of_tendsto lim ?_)
    filter_upwards [eventually_ge_atTop 1] with R hR
    have w669257 : 0 < R := zero_lt_one.trans_le hR
    refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (C := K * 2 ^ e * R ^ e) n w669257 hd.diffContOnCl
      fun z hz => (hb z).trans ?_).trans ?_
    · rw [mem_sphere_zero_iff_norm.1 hz, mul_assoc, ← mul_pow]
      gcongr
      linarith
    · rw [div_le_div_iff₀ (pow_pos w669257 n) w669257, ← mul_assoc, mul_assoc, ← pow_succ]
      gcongr
      exact hn
  refine ⟨∑ i : Fin (e + 1),
    Polynomial.C ((i.1.factorial : ℂ)⁻¹ * iteratedDeriv i h 0) * Polynomial.X ^ i.1,
    Polynomial.degree_sum_fin_lt _, fun s => ?_⟩
  rw [← Complex.taylorSeries_eq_of_entire' 0 s hd,
    tsum_eq_sum (s := Finset.range (e + 1)) fun n hn => by
    rw [zero n (by simpa using hn), mul_zero, zero_mul], Finset.sum_range]
  simp [Polynomial.eval_finsetSum]

private theorem w196675 {K : ℝ} {e : ℕ} (hK : 0 ≤ K) {S : Set ℂ} (hS : S.Finite)
    {h : ℂ → ℂ}
    (hd : ∀ s ∉ S, DifferentiableAt ℂ h s) (hb : ∀ s ∉ S, ‖h s‖ ≤ K * (1 + ‖s‖) ^ e) :
    ∃ p : Polynomial ℂ, p.degree < (e + 1 : ℕ) ∧ ∀ s ∉ S, h s = p.eval s := by
  induction S, hS using Set.Finite.induction_on generalizing h with
  | empty =>
    obtain ⟨p, hp, eq⟩ := w879835 hK (fun s => hd s id) fun s => hb s id
    exact ⟨p, hp, fun s _ => eq s⟩
  | @insert c S hc hS ih =>
    have w305471 : Sᶜ ∈ 𝓝 c := hS.isClosed.isOpen_compl.mem_nhds hc
    have ball : Sᶜ ∩ Metric.ball c 1 ∈ 𝓝 c := inter_mem w305471 (Metric.ball_mem_nhds c one_pos)
    have off {s : ℂ} (h₁ : s ∉ S) (h₂ : s ≠ c) : s ∉ insert c S := fun q => q.elim h₂ h₁
    have w638289 := (Complex.differentiableOn_update_limUnder_of_bddAbove ball
      (fun s hs => (hd s (off hs.1.1 hs.2)).differentiableWithinAt) ⟨K * (1 + (‖c‖ + 1)) ^ e, by
        rintro - ⟨s, hs, rfl⟩
        refine (hb s (off hs.1.1 hs.2)).trans ?_
        have := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hs.1.2)
        gcongr⟩).differentiableAt ball
    refine (ih (h := Function.update h c (limUnder (𝓝[≠] c) h)) (fun s hs => ?_) fun s hs => ?_).imp
      fun p hp => ⟨hp.1, fun s hs => by
        rw [← hp.2 s fun q => hs (Or.inr q), Function.update_of_ne fun q => hs (Or.inl q)]⟩
    · obtain rfl | ne := eq_or_ne s c
      · exact w638289
      · refine (hd s (off hs ne)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds ne] with t ht using Function.update_of_ne ht ..
    · obtain rfl | ne := eq_or_ne s c
      · have cont : Continuous fun t : ℂ => K * (1 + ‖t‖) ^ e := by fun_prop
        refine le_of_tendsto_of_tendsto (b := 𝓝[≠] s)
          (w638289.continuousAt.norm.mono_left nhdsWithin_le_nhds)
          (cont.continuousAt.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds w305471] with t h₁ h₂
        rw [Function.update_of_ne h₁]
        exact hb t (off h₂ h₁)
      · rw [Function.update_of_ne ne]
        exact hb s (off hs ne)

private theorem w293007 {τ : Type} [Fintype τ] [DecidableEq τ]
    {D : MvPolynomial τ ℂ}
    {a : (τ → ℂ) → ℂ} {K : ℝ} {e : ℕ} (hd : ∀ u, eval u D ≠ 0 → DifferentiableAt ℂ a u)
    (hb : ∀ u, eval u D ≠ 0 → ‖a u‖ ≤ K * (1 + ‖u‖) ^ e) {v : τ → ℂ} (w573381 : eval v D ≠ 0) (i : τ) :
    ∃ p : Polynomial ℂ, p.degree < (e + 1 : ℕ) ∧
      ∀ s, eval (Function.update v i s) D ≠ 0 → a (Function.update v i s) = p.eval s := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb v w573381)) (by positivity)
  let d : Polynomial ℂ := aeval (Function.update (fun k => Polynomial.C (v k)) i Polynomial.X) D
  have value (s : ℂ) : d.eval s = eval (Function.update v i s) D := by
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
    refine congrArg (eval · D) (funext fun k => ?_)
    obtain rfl | ne := eq_or_ne k i
    · simp
    · simp [ne]
  have d0 : d ≠ 0 := fun q => w573381 (by simpa [q] using (value (v i)).symm)
  have fin : {s | eval (Function.update v i s) D = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot d0).subset fun s hs => (value s).trans hs
  refine w196675 (K := K * (1 + ‖v‖) ^ e) (h := fun s =>
    a (Function.update v i s))
    (by positivity) fin (fun s hs => (hd _ hs).comp s (hasDerivAt_update v i s).differentiableAt)
      fun s hs => ?_
  have size : ‖Function.update v i s‖ ≤ ‖v‖ + ‖s‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    obtain rfl | ne := eq_or_ne k i
    · simp
    · rw [Function.update_of_ne ne]
      exact (norm_le_pi_norm v k).trans (le_add_of_nonneg_right (norm_nonneg s))
  refine (hb _ hs).trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg s)]

private theorem w652449 {τ : Type} [Fintype τ] [DecidableEq τ] {T : τ →
    Set ℂ}
    (hT : ∀ i, (T i).Infinite) {a : (τ → ℂ) → ℂ} {n : ℕ} (h : ∀ v, (∀ k, v k ∈ T k) → ∀ i,
      ∃ p : Polynomial ℂ,
      p.degree < n ∧ ∀ s ∈ T i, a (Function.update v i s) = p.eval s) (J : Finset τ) {b : τ → ℂ}
    (hb : ∀ k, b k ∈ T k) :
      ∃ q : MvPolynomial τ ℂ, ∀ u, (∀ k, u k ∈ T k) → a (J.piecewise u b) = eval u q := by
  induction J using Finset.induction_on generalizing b with
  | empty => exact ⟨C (a b), fun u _ => by simp⟩
  | insert i J hi ih =>
    obtain ⟨N, hN, card⟩ := (hT i).exists_subset_card_eq n
    have mem (s : N) (k : τ) : Function.update b i s k ∈ T k := by
      obtain rfl | ne := eq_or_ne k i
      · simpa using hN s.2
      · simpa [ne] using hb k
    choose q hq using fun s : N => ih (mem s)
    refine ⟨∑ s : N, q s * (Lagrange.basis N id s).toMvPolynomial i, fun u hu => ?_⟩
    obtain ⟨p, hp, eq⟩ :=
      h (J.piecewise u b) (fun k => by by_cases c : k ∈ J <;> simp [c, hu k, hb k]) i
    have w148432 := congrArg (Polynomial.eval (u i))
      (Lagrange.eq_interpolate (f := p) (s := N) (v := id) (Set.injOn_id _) (card ▸ hp))
    rw [Finset.piecewise_insert, eq _ (hu i), w148432, Lagrange.interpolate_apply,
      Polynomial.eval_finsetSum,
      ← Finset.sum_coe_sort, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, ← hq s u hu, ← Finset.update_piecewise_of_notMem _ _ _ hi, eq _ (hN s.2)]
    simp

theorem w338453 {τ : Type} [Fintype τ] {D : MvPolynomial τ ℂ} {a : (τ → ℂ) →
    ℂ} {C : ℝ} {e : ℕ}
    (hd : ∀ u, eval u D ≠ 0 → DifferentiableAt ℂ a u) (hb : ∀ u, eval u D ≠ 0 →
      ‖a u‖ ≤ C * (1 + ‖u‖) ^ e)
    {u₀ : τ → ℂ} (h₀ : eval u₀ D ≠ 0) : ∃ q : MvPolynomial τ ℂ, ∀ᶠ u in 𝓝 u₀, a u = eval u q := by
  classical
  obtain ⟨ρ, w873201, sub⟩ :=
    Metric.mem_nhds_iff.1 ((MvPolynomial.continuous_eval D).continuousAt.eventually_ne h₀)
  have good {u : τ → ℂ} (hu : ∀ k, u k ∈ Metric.ball (u₀ k) ρ) : eval u D ≠ 0 :=
    sub ((dist_pi_lt_iff w873201).2 hu)
  obtain ⟨q, hq⟩ :=
    w652449 (T := fun k => Metric.ball (u₀ k) ρ) (a := a) (n := e + 1)
    (fun k => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ w873201)) (fun v w573381 i => by
      obtain ⟨p, hp, eq⟩ := w293007 hd hb (good w573381) i
      refine ⟨p, hp, fun s hs => eq s (good fun k => ?_)⟩
      obtain rfl | ne := eq_or_ne k i
      · simpa using hs
      · simpa [ne] using w573381 k) Finset.univ fun k => Metric.mem_ball_self w873201
  refine ⟨q, ?_⟩
  filter_upwards [Metric.ball_mem_nhds u₀ w873201] with u hu
  simpa using hq u ((dist_pi_lt_iff w873201).1 hu)

end w277889

namespace w277889

open MvPolynomial Filter Topology

variable {τ : Type} [Fintype τ] {Z : Set ((τ → ℂ) × ℂ)} {D : MvPolynomial τ ℂ}
    {P : Polynomial (MvPolynomial τ ℂ)}
  {C : ℝ}

omit [Fintype τ] in
private theorem w533744 {u : τ → ℂ} {b : (τ → ℂ) → ℂ} (hb : ContinuousAt b u)
    (h : P.derivative.eval₂ (eval u) (b u) ≠ 0) : ∀ᶠ z : (τ → ℂ) × ℂ in 𝓝 (u, b u),
      P.eval₂ (eval z.1) z.2 = P.eval₂ (eval z.1) (b z.1) → z.2 = b z.1 := by
  let G (z : (τ → ℂ) × ℂ) : ℂ :=
    ∑ k ∈ P.support, eval z.1 (P.coeff k) * ∑ i ∈ Finset.range k, z.2 ^ i * b z.1 ^ (k - 1 - i)
  have hc : ContinuousAt G (u, b u) := by
    have hb' : ContinuousAt (fun z : (τ → ℂ) × ℂ => b z.1) (u, b u) :=
      ContinuousAt.comp (f := Prod.fst) hb continuousAt_fst
    refine tendsto_finsetSum _ fun k _ => ContinuousAt.mul
      ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousAt
        (tendsto_finsetSum _ fun i _ => ?_)
    exact (continuousAt_snd.pow i).mul (hb'.pow _)
  have h0 : G (u, b u) ≠ 0 := by
    rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum] at h
    simpa only [G, geom_sum₂_self, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      map_mul,
      map_natCast, Polynomial.eval₂_natCast, mul_assoc] using h
  filter_upwards [hc.eventually_ne h0] with z hz e
  refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hz)
  rw [← sub_eq_zero, Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    Polynomial.sum_def,
    ← Finset.sum_sub_distrib] at e
  rw [← e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, geom_sum₂_mul, mul_sub]

private theorem w053601 {u : τ → ℂ} {s : Finset ℂ} {b : ℂ → (τ → ℂ) → ℂ}
    (h : ∀ v ∈ s, DifferentiableAt ℂ (b v) u) (j : ℕ) :
    DifferentiableAt ℂ (fun u => (∏ v ∈ s, (Polynomial.X - Polynomial.C (b v u))).coeff j) u := by
  induction s using Finset.cons_induction generalizing j with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    refine .sub ?_ (h.1.mul (ih h.2 j))
    cases j with
    | zero => simp
    | succ j => simpa only [Polynomial.coeff_X_mul] using ih h.2 j

private theorem w225523 {s : Finset ℂ} {B : ℝ} (h : ∀ v ∈ s, ‖v‖ ≤ B) (j : ℕ) :
    ‖(∏ v ∈ s, (Polynomial.X - Polynomial.C v)).coeff j‖ ≤ (1 + B) ^ s.card := by
  induction s using Finset.cons_induction generalizing j with
  | empty => cases j <;> simp [Polynomial.coeff_one]
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at h
    have hB := (norm_nonneg a).trans h.1
    rw [Finset.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Finset.card_cons,
      pow_succ',
      add_mul, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans
      (mul_le_mul h.1 (ih h.2 j) (norm_nonneg _) hB)))
    cases j with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, norm_zero]
      positivity
    | succ j => simpa only [Polynomial.coeff_X_mul] using ih h.2 j

private theorem w965002 (root : ∀ z ∈ Z, P.eval₂ (eval z.1) z.2 = 0)
    (simple : ∀ z ∈ Z, eval z.1 D ≠ 0 → P.derivative.eval₂ (eval z.1) z.2 ≠ 0)
    (branch : ∀ z ∈ Z, eval z.1 D ≠ 0 → ∃ b : (τ → ℂ) → ℂ, DifferentiableAt ℂ b z.1 ∧ b z.1 = z.2 ∧
      ∀ᶠ u in 𝓝 z.1, (u, b u) ∈ Z)
    (closed : ∀ z ∈ closure Z, eval z.1 D ≠ 0 → z ∈ Z) (bound : ∀ z ∈ Z, ‖z.2‖ ≤ C * ‖z.1‖)
    {V : (τ → ℂ) → Finset ℂ} (hV : ∀ u, eval u D ≠ 0 → ∀ v, v ∈ V u ↔ (u, v) ∈ Z) {u : τ → ℂ}
    (h : eval u D ≠ 0) : ∃ b : ℂ → (τ → ℂ) → ℂ, (∀ v ∈ V u, DifferentiableAt ℂ (b v) u) ∧
      ∀ᶠ w in 𝓝 u, V w = (V u).image (b · w) ∧ Set.InjOn (b · w) (V u) := by
  choose! b w747348 w583709 w462446 using fun v (w573381 : v ∈ V u) => branch (u, v) ((hV u h v).1 w573381) h
  refine ⟨b, w747348, ?_⟩
  have inj : ∀ᶠ w in 𝓝 u, ∀ v ∈ V u, ∀ v' ∈ V u, b v w = b v' w → v = v' := by
    simp only [eventually_all_finset]
    intro v w573381 v' hv'
    rcases eq_or_ne v v' with rfl | w713276
    · exact .of_forall fun _ _ => rfl
    · have := ((w747348 v w573381).continuousAt.sub (w747348 v' hv').continuousAt).eventually_ne (y := 0)
        (by simpa only [Pi.sub_apply, w583709 v w573381, w583709 v' hv', sub_ne_zero] using w713276)
      exact this.mono fun w hw e => absurd (sub_eq_zero.2 e) hw
  have surj : ∀ᶠ w in 𝓝 u, ∀ y ∈ Metric.closedBall (0 : ℂ) (C * ‖u‖ + 1), (w, y) ∈ Z → ∃ v ∈ V u,
    b v w = y := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ => ?_
    by_cases hy : (u, y) ∈ Z
    · have w573381 := (hV u h y).2 hy
      have := w533744 (P := P) (w747348 y w573381).continuousAt (by
        rw [w583709 y w573381]; exact simple _ hy h)
      rw [w583709 y w573381] at this
      filter_upwards [this, (continuousAt_fst (p := (u, y))).eventually (w462446 y w573381)] with z h1 h2 h3
      exact ⟨y, w573381, (h1 ((root _ h3).trans (root _ h2).symm)).symm⟩
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun c =>
        hy (closed _ c h)] with z h1 h2
      exact absurd (subset_closure h2) h1
  have w305471 : ∀ᶠ w in 𝓝 u, C * ‖w‖ < C * ‖u‖ + 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (lt_add_one _)
  filter_upwards [inj, surj, w305471, (eventually_all_finset _).2 w462446,
    (MvPolynomial.continuous_eval D).continuousAt.eventually_ne h] with w h1 h2 h3 h4 h5
  refine ⟨Finset.ext fun y => ?_, fun v w573381 v' hv' => h1 v w573381 v' hv'⟩
  rw [hV w h5, Finset.mem_image]
  exact ⟨fun hy => h2 y (mem_closedBall_zero_iff.2 ((bound _ hy).trans h3.le)) hy,
    fun ⟨v, w573381, e⟩ => e ▸ h4 v w573381⟩

theorem w858941 (root : ∀ z ∈ Z, P.eval₂ (eval z.1) z.2 = 0)
    (simple : ∀ z ∈ Z, eval z.1 D ≠ 0 → P.derivative.eval₂ (eval z.1) z.2 ≠ 0)
    (branch : ∀ z ∈ Z, eval z.1 D ≠ 0 → ∃ b : (τ → ℂ) → ℂ, DifferentiableAt ℂ b z.1 ∧ b z.1 = z.2 ∧
      ∀ᶠ u in 𝓝 z.1, (u, b u) ∈ Z)
    (closed : ∀ z ∈ closure Z, eval z.1 D ≠ 0 → z ∈ Z) (bound : ∀ z ∈ Z, ‖z.2‖ ≤ C * ‖z.1‖)
    {u₀ : τ → ℂ} (h₀ : eval u₀ D ≠ 0) :
      ∃ Q : Polynomial (MvPolynomial τ ℂ), Q.Monic ∧ Q.natDegree ≤ P.natDegree ∧
      ∀ᶠ u in 𝓝 u₀, ∀ v, (u, v) ∈ Z → Q.eval₂ (eval u) v = 0 := by
  classical
  let V (u : τ → ℂ) : Finset ℂ := (P.map (eval u)).roots.toFinset.filter fun v => (u, v) ∈ Z
  have hV (u) (hu : eval u D ≠ 0) (v) : v ∈ V u ↔ (u, v) ∈ Z := by
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h =>
      Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2
      ((Polynomial.mem_roots fun e => simple (u, v) h hu ?_).2 ?_), h⟩⟩
    · rw [← Polynomial.eval_map, ← Polynomial.derivative_map, e, map_zero, Polynomial.eval_zero]
    · rw [Polynomial.IsRoot, Polynomial.eval_map]
      exact root (u, v) h
  have card (u) : (V u).card ≤ P.natDegree := (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  clear_value V
  let R (u : τ → ℂ) : Polynomial ℂ := ∏ v ∈ V u, (Polynomial.X - Polynomial.C v)
  have poly (j : ℕ) : ∃ q : MvPolynomial τ ℂ, ∀ᶠ u in 𝓝 u₀, (R u).coeff j = eval u q := by
    refine w338453 (D := D) (a := fun u =>
      (R u).coeff j) (C := (1 + |C|) ^ P.natDegree)
      (e := P.natDegree) (fun u hu => ?_)
      (fun u hu => ?_) h₀
    · obtain ⟨b, w747348, w583709⟩ := w965002 root simple branch closed bound hV hu
      refine (w053601 w747348 j).congr_of_eventuallyEq (w583709.mono fun w hw => ?_)
      simp only [R]
      rw [hw.1, Finset.prod_image hw.2]
    · refine (w225523 (B := |C| * ‖u‖) (fun v w573381 => (bound _ ((hV u hu v).1 w573381)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) j).trans ?_
      have h1 : 0 ≤ |C| * ‖u‖ := by positivity
      rw [← mul_pow]
      exact (pow_le_pow_right₀ (by linarith) (card u)).trans
        (pow_le_pow_left₀ (by linarith) (by nlinarith [abs_nonneg C, norm_nonneg u]) _)
  choose q hq using poly
  obtain ⟨b, -, w583709⟩ := w965002 root simple branch closed bound hV h₀
  have hd := Polynomial.degree_sum_fin_lt fun j : Fin (V u₀).card => q j
  refine ⟨_, Polynomial.monic_X_pow_add hd, le_trans ?_ (card u₀), ?_⟩
  · exact Polynomial.natDegree_le_iff_degree_le.2
      ((Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_X_pow_le _) hd.le))
  filter_upwards [w583709, eventually_all.2 fun j : Fin (V u₀).card => hq j,
    (MvPolynomial.continuous_eval D).continuousAt.eventually_ne h₀] with u h1 h2 h3 v w573381
  have m : (R u).Monic := Polynomial.monic_prod_of_monic _ _ fun v _ => Polynomial.monic_X_sub_C v
  have d : (R u).natDegree = (V u₀).card := by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, h1.1, Finset.card_image_of_injOn h1.2]
  have e : (R u).eval v = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero ((hV u h3 v).2 w573381) (by simp)
  rw [m.as_sum, d, Finset.sum_range] at e
  simpa [Polynomial.eval₂_finsetSum, Polynomial.eval_finsetSum, h2] using e

end w277889
