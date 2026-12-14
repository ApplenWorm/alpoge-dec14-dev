import Mathlib
import P.M34023
import P.M23203
import P.M30706
import P.M65138
import P.M73298

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821.A

open Filter Topology MvPolynomial w211692

theorem w333840 (y : Fin 4 → ℂ) (hQ : y 2 ≠ 0) (hR : y 3 ≠ 0) (h : y 2 ^ 3 ≠ y 3 ^ 2) :
    ∃ (z : ℂ → ℂ) (Y : ℂ → Fin 4 → ℂ) (a b c d : ℂ), Y (y 0) = y ∧ a * d - b * c ≠ 0 ∧ ∀ᶠ T in 𝓝 (y 0),
      0 < (z T).im ∧ DifferentiableAt ℂ z T ∧ (∀ e, HasDerivAt (fun u => Y u e) (w830936 (Y T) e) T) ∧ Y T 0 = T ∧
      w478872 (z T) = 1728 * Y T 2 ^ 3 / (Y T 2 ^ 3 - Y T 3 ^ 2) ∧ c * z T + d ≠ 0 ∧ T * (c * z T + d) = a * z T + b := by
  obtain ⟨τ, hτ⟩ := w099071.J.w124687 (1728 * y 2 ^ 3 / (y 2 ^ 3 - y 3 ^ 2))
  have hp : 0 < (τ : ℂ).im := τ.im_pos
  obtain ⟨w630743, w367541⟩ := w282627 hp
  rw [show w478872 τ = _ from (dif_pos hp).trans hτ, div_eq_div_iff (sub_ne_zero.2 h) w630743] at w367541
  generalize (τ : ℂ) = p at hp w630743 w367541
  have w030712 : y 2 ^ 3 * w491099 p 3 ^ 2 = y 3 ^ 2 * w491099 p 2 ^ 3 := by linear_combination (-1 / 1728) * w367541
  have w911673 : w491099 p 3 ≠ 0 := fun h0 => w630743 (by
    rw [h0, zero_pow two_ne_zero, mul_zero] at w030712
    rw [h0, (mul_eq_zero.1 w030712.symm).resolve_left (pow_ne_zero _ hR)]; simp)
  have h4 : w491099 p 2 ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 3 hQ) (pow_ne_zero 2 w911673) (by rw [w030712, h0]; simp)
  obtain ⟨w, w579066, w187560, w850106⟩ : ∃ w : ℂ, w ≠ 0 ∧ w ^ 2 * w491099 p 2 = y 2 ∧ w ^ 3 * w491099 p 3 = y 3 := by
    refine ⟨y 3 * w491099 p 2 / (y 2 * w491099 p 3), div_ne_zero (mul_ne_zero hR h4) (mul_ne_zero hQ w911673), ?_, ?_⟩
    · field_simp
      linear_combination -w030712
    · field_simp
      linear_combination -w030712
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = 2 * Real.pi * Complex.I / 12 := ⟨_, rfl⟩
  have w269957 : κ ≠ 0 := by simp [hκ]
  obtain ⟨e, he⟩ : ∃ e, e = y 1 - w * w491099 p 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ → ℂ, ρ = fun T => (1 - e * (T - y 0))⁻¹ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ → ℂ, z = fun T => p + w / κ * ((T - y 0) * ρ T) := ⟨_, rfl⟩
  have w873201 : ρ (y 0) = 1 := by simp [hρ]
  have z0 : z (y 0) = p := by simp [hz]
  have h1 : ∀ᶠ T in 𝓝 (y 0), ρ T * (1 - e * (T - y 0)) = 1 ∧ HasDerivAt ρ (e * ρ T ^ 2) T ∧
      HasDerivAt z (w / κ * ρ T ^ 2) T := by
    filter_upwards [(show ContinuousAt (fun T => 1 - e * (T - y 0)) (y 0) by fun_prop).eventually_ne
      (y := 0) (by simp)] with T hT
    have w456038 : ρ T * (1 - e * (T - y 0)) = 1 := by rw [hρ]; exact inv_mul_cancel₀ hT
    have w475049 : HasDerivAt ρ (e * ρ T ^ 2) T := by
      rw [hρ]
      refine (((((hasDerivAt_id' T).sub_const (y 0)).const_mul e).const_sub 1).fun_inv hT).congr_deriv ?_
      field_simp
    refine ⟨w456038, w475049, ?_⟩
    rw [hz]
    refine (((((hasDerivAt_id' T).sub_const (y 0)).fun_mul w475049).const_mul (w / κ)).const_add p).congr_deriv ?_
    linear_combination (-(w / κ) * ρ T) * w456038
  refine ⟨z, fun T => ![T, w * ρ T ^ 2 * w491099 (z T) 1 + e * ρ T, (w * ρ T ^ 2) ^ 2 * w491099 (z T) 2,
    (w * ρ T ^ 2) ^ 3 * w491099 (z T) 3], κ * (1 + e * y 0), y 0 * w - κ * p * (1 + e * y 0), e * κ, w - e * κ * p,
    funext fun i => by fin_cases i <;> simp [w873201, z0, he, w187560, w850106], fun h0 => mul_ne_zero w269957 w579066 (by
      linear_combination h0), ?_⟩
  filter_upwards [h1, h1.self_of_nhds.2.2.continuousAt.eventually
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (show 0 < (z _).im from z0 ▸ hp))] with T ⟨w456038, w475049, w303567⟩ w824431
  have w353047 : ∀ i, HasDerivAt (fun u => w491099 (z u) i) (w830936 (w491099 (z T)) i * (w * ρ T ^ 2)) T := fun i =>
    ((w355398 w824431 i).comp T w303567).congr_deriv (by rw [← hκ]; field_simp)
  have w629055 := (w475049.fun_pow 2).const_mul w
  have w839076 : w * ρ T ≠ 0 := mul_ne_zero w579066 (left_ne_zero_of_mul_eq_one w456038)
  have w670006 : κ * (z T - p) = w * ((T - y 0) * ρ T) := by rw [hz]; field_simp; ring
  refine ⟨w824431, w303567.differentiableAt, fun i => ?_, rfl, ?_, fun h0 => w839076 ?_, ?_⟩
  · fin_cases i
    · exact hasDerivAt_id' T
    · exact ((w629055.fun_mul (w353047 1)).fun_add (w475049.const_mul e)).congr_deriv (by simp [w830936]; ring)
    · exact ((w629055.fun_pow 2).fun_mul (w353047 2)).congr_deriv (by simp [w830936]; ring)
    · exact ((w629055.fun_pow 3).fun_mul (w353047 3)).congr_deriv (by simp [w830936]; ring)
  · have w085402 := mul_ne_zero w839076 (left_ne_zero_of_mul_eq_one w456038)
    rw [(w282627 w824431).2, ← mul_div_mul_left _ _ (pow_ne_zero 6 w085402)]
    congr 1 <;> simp <;> ring
  · linear_combination h0 - e * w670006 + w * w456038
  · linear_combination (e * T - 1 - e * y 0) * w670006 - w * (T - y 0) * w456038

theorem w091073 (a b c d : Fin 2 → ℂ) (h : ∀ i, a i * d i - b i * c i ≠ 0) (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) :
    ∃ H' : MvPolynomial (Fin 2) ℂ, H' ≠ 0 ∧ ∀ z T : Fin 2 → ℂ, (∀ i, T i * (c i * z i + d i) = a i * z i + b i) →
      eval T H = 0 → eval z H' = 0 := by
  have key : ∀ H : MvPolynomial (Fin 2) ℂ, ∃ (n : ℕ) (H' : MvPolynomial (Fin 2) ℂ), ∀ z T : Fin 2 → ℂ,
      (∀ i, T i * (c i * z i + d i) = a i * z i + b i) → eval z H' = (∏ i, (c i * z i + d i)) ^ n * eval T H := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C u => exact ⟨0, C u, by simp⟩
    | add p q hp hq =>
      obtain ⟨n, p', hp⟩ := hp
      obtain ⟨m, q', hq⟩ := hq
      refine ⟨n + m, p' * (∏ i, (C (c i) * X i + C (d i))) ^ m + q' * (∏ i, (C (c i) * X i + C (d i))) ^ n,
        fun z T e => ?_⟩
      simp only [map_add, map_mul, map_pow, map_prod, eval_C, eval_X, hp z T e, hq z T e]
      ring
    | mul_X p k hp =>
      obtain ⟨n, p', hp⟩ := hp
      refine ⟨n + 1, p' * ((C (a k) * X k + C (b k)) * ∏ i ∈ Finset.univ.erase k, (C (c i) * X i + C (d i))),
        fun z T e => ?_⟩
      simp only [map_add, map_mul, map_prod, eval_C, eval_X, hp z T e, ← e k]
      rw [mul_assoc (T k), Finset.mul_prod_erase _ (fun i => c i * z i + d i) (Finset.mem_univ k)]
      ring
  obtain ⟨n, H', k⟩ := key H
  refine ⟨H', fun h0 => hH (funext_set (fun i => {a i / c i}ᶜ)
    (fun i => (Set.finite_singleton _).infinite_compl) fun T hT => ?_), fun z T e h0 => by rw [k z T e, h0, mul_zero]⟩
  have h1 : ∀ i, a i - c i * T i ≠ 0 := fun i h2 => by
    by_cases hc : c i = 0
    · exact h i (by linear_combination d i * h2 + (d i * T i - b i) * hc)
    · exact hT i trivial (by rw [Set.mem_singleton_iff, eq_div_iff hc]; linear_combination -h2)
  have h2 := k (fun i => (d i * T i - b i) / (a i - c i * T i)) T fun i => by
    linear_combination -div_mul_cancel₀ (d i * T i - b i) (h1 i)
  rw [h0, map_zero] at h2
  refine ((mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ h3 => h i ?_))).trans
    (map_zero _).symm
  linear_combination (a i - c i * T i) * h3 - c i * div_mul_cancel₀ (d i * T i - b i) (h1 i)

theorem w574582 (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C)
    (h : ∀ i, D (t i) ≠ 0 ∧ w069822 D (t i) (P i) (Q i) (R i)) (h1 : D (t 0) = 1) (hH : H ≠ 0) (hG : G ≠ 0)
    (w384056 : aeval t H = 0) (w753623 : aeval (w178212 Q R) G = 0) : ∃ N ≤ G.totalDegree, w099071.w528275 N (w178212 Q R 0) (w178212 Q R 1) := by
  have ind : AlgebraicIndependent C fun i : ({0} : Finset (Fin 2)) => t i :=
    v417229 _ Empty.elim (fun a => a.elim) algebraicIndependent_empty_type fun F hF i _ => by
      have := w266439 D (fun i : ({0} : Finset (Fin 2)) => t i) F
      rw [hF, map_zero, Fintype.sum_subsingleton _ i] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (h i).1
  have dep : ¬ AlgebraicIndependent C t := fun hi => hH (algebraicIndependent_iff.1 hi H w384056)
  obtain ⟨F, w042989, w459039⟩ : ∃ F : MvPolynomial (Fin 2) C, aeval t F = 0 ∧ aeval t (pderiv 1 F) ≠ 0 := by
    by_contra! hc
    refine dep (v417229 t _ Subtype.val_injective ind fun F hF i hi => ?_)
    fin_cases i
    · exact absurd ⟨⟨0, by simp⟩, rfl⟩ hi
    · exact hc F hF
  obtain ⟨θ, w507880, w742904, w321930⟩ := w686596 t {0} ind (fun i => by
    fin_cases i
    · exact isAlgebraic_algebraMap (⟨t 0, IntermediateField.subset_adjoin _ _ ⟨⟨0, by simp⟩, rfl⟩⟩ :
        IntermediateField.adjoin C (Set.range fun i : ({0} : Finset (Fin 2)) => t i))
    · refine IntermediateField.isAlgebraic_adjoin_iff.2 (by_contra fun ht => dep ?_)
      convert ((ind.option_iff_transcendental (t 1)).2 ht).comp ![some ⟨0, by simp⟩, none] (by decide) using 1
      exact funext fun k => by fin_cases k <;> rfl) (fun i u => t i + u) fun i => ⟨by fun_prop, by simp⟩
  have hQ : ∀ i, Q i ≠ 0 := fun i h0 => by
    obtain ⟨a, b, -, c, -⟩ := h i
    rw [h0] at b c
    rw [map_zero, zero_eq_mul, or_iff_right a] at c
    exact b (by rw [show R i = 0 by linear_combination (-1 / 4) * c]; simp)
  have hR : ∀ i, R i ≠ 0 := fun i h0 => by
    obtain ⟨a, -, -, -, c⟩ := h i
    rw [h0, map_zero, zero_eq_mul, or_iff_right a] at c
    exact pow_ne_zero 2 (hQ i) (by linear_combination (-1 / 6) * c)
  choose z Y a b c d s1 s2 w624511 using fun i => w333840 ![t i, P i, Q i, R i] (hQ i) (hR i) (h i).2.1
  have ev := fun i => (show Tendsto (θ i) (𝓝 0) (𝓝 (t i)) from (w507880 i).2 ▸ (w507880 i).1.continuousAt).eventually (w624511 i)
  have w464246 := fun i => (w507880 i).1.eventually_analyticAt
  have w635797 : (fun i => θ i 0) = t := funext fun i => (w507880 i).2
  let f : Fin 2 × Fin 4 → ℂ → ℂ := fun p u => Y p.1 (θ p.1 u) p.2
  have w085608 : ∀ i, Y i (θ i 0) = ![t i, P i, Q i, R i] := fun i => by rw [(w507880 i).2]; exact s1 i
  have fd : ∀ p, ∀ᶠ u in 𝓝 (0 : ℂ), HasDerivAt (f p) (w830936 (Y p.1 (θ p.1 u)) p.2 * deriv (θ p.1) u) u := fun p => by
    filter_upwards [ev p.1, w464246 p.1] with u w456038 w475049 using (w456038.2.2.1 p.2).comp u w475049.differentiableAt.hasDerivAt
  have fa : ∀ p, AnalyticAt ℂ (f p) 0 := fun p =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 ((fd p).mono fun _ k => k.differentiableAt)
  have w583220 : ∀ i, w231743 C f (θ i) := fun i => (w231743.gen (i, 0)).congr ((ev i).mono fun _ k => k.2.2.2.1)
  have d0 : deriv (θ 0) =ᶠ[𝓝 0] fun _ => 1 := (w742904 ⟨0, by simp⟩).deriv.mono fun u k => by simpa using k
  have w674330 := w231743.aeval w583220 (pderiv 1 F)
  have d1 : ∀ᶠ u in 𝓝 (0 : ℂ), aeval (fun i => θ i u) (pderiv 0 F) + aeval (fun i => θ i u) (pderiv 1 F) *
      deriv (θ 1) u = 0 := by
    filter_upwards [d0, eventually_all.2 w464246, (w321930 F w042989).eventually_nhds] with u w456038 w475049 w303567
    simpa [w456038] using w431180 (fun i => (w475049 i).differentiableAt.hasDerivAt) w303567
  have w950310 : ∀ i, D (t i) = deriv (θ i) 0 ∧ w231743 C f (deriv (θ i)) := Fin.forall_fin_two.2
    ⟨⟨h1.trans d0.self_of_nhds.symm, (w231743.v284890 1).congr (d0.mono fun u k => by simp [k])⟩, by
      have w456038 := w266439 D t F
      have w475049 := d1.self_of_nhds
      rw [w042989, map_zero, Fin.sum_univ_two, h1] at w456038
      rw [w635797] at w475049
      exact mul_left_cancel₀ w459039 (by linear_combination -w456038 - w475049),
    ((w231743.aeval w583220 (pderiv 0 F)).v480196.mul (w674330.inv (w635797 ▸ w459039))).congr (by
      filter_upwards [d1, (w674330.w464246 fa).continuousAt.eventually_ne (w635797 ▸ w459039)] with u w456038 w475049
      rw [mul_inv_eq_iff_eq_mul₀ w475049]
      linear_combination -w456038)⟩
  have hf : ∀ p, AnalyticAt ℂ (f p) 0 ∧ D (f p 0) = deriv (f p) 0 ∧ w231743 C f (deriv (f p)) := by
    rintro ⟨i, e⟩
    refine ⟨fa _, ?_, (w231743.mul (g := fun u => w830936 (Y i (θ i u)) e) ?_ (w950310 i).2).congr
      ((fd (i, e)).mono fun u k => k.deriv.symm)⟩
    · rw [(fd (i, e)).self_of_nhds.deriv, ← (w950310 i).1]
      obtain ⟨-, -, r1, r2, w080042⟩ := h i
      simp only [f, w085608]
      fin_cases e <;> simp [w830936, r1, r2, w080042, mul_comm]
    · have g1 := w231743.gen (C := C) (f := f) (i, 1)
      have g2 := w231743.gen (C := C) (f := f) (i, 2)
      have w731638 := w231743.gen (C := C) (f := f) (i, 3)
      fin_cases e
      · exact (w231743.v284890 1).congr (Eventually.of_forall fun u => by simp [w830936])
      · exact (g1.pow 2).v121055 g2
      · exact (w231743.v284890 4).mul ((g1.mul g2).v121055 w731638)
      · exact (w231743.v284890 6).mul ((g1.mul w731638).v121055 (g2.pow 2))
  have x0 : ∀ i, w478872 (z i (θ i 0)) = w178212 Q R i := fun i => by rw [(ev i).self_of_nhds.2.2.2.2.1, w085608]; rfl
  have w899098 : ∀ i, w231743 C f fun u => w478872 (z i (θ i u)) := fun i =>
    (((w231743.v284890 1728).mul ((w231743.gen (i, 2)).pow 3)).mul ((((w231743.gen (i, 2)).pow 3).v121055 ((w231743.gen (i, 3)).pow 2)).inv
      (by simpa [f, w085608, sub_eq_zero] using (h i).2.1))).congr ((ev i).mono fun u k => k.2.2.2.2.1.symm)
  have w276667 : ∀ i, AnalyticAt ℂ (fun u => z i (θ i u)) 0 := fun i => Complex.analyticAt_iff_eventually_differentiableAt.2 (by
    filter_upwards [ev i, w464246 i] with u w456038 w475049 using w456038.2.1.comp u w475049.differentiableAt)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 fun i => (ev i).and
    ((w276667 i).eventually_analyticAt.and ((w899098 i).w464246 fa).eventually_analyticAt)).and ((w321930 H w384056).and
      ((w231743.aeval w899098 G).v665726 D hf (by simpa only [x0] using w753623))))
  have w627666 : ∀ i, AnalyticOnNhd ℂ (fun u => z i (θ i u)) (Metric.ball 0 δ) := fun i u hu => ((hb u hu).1 i).2.1
  have inj := map_injective (σ := Fin 2) (algebraMap C ℂ) (algebraMap C ℂ).injective
  obtain ⟨H', w456038, w475049⟩ := w091073 a b c d s2 (map (algebraMap C ℂ) H) ((map_ne_zero_iff _ inj).2 hH)
  have w597550 : ∀ i, ∃ s s', (w902030.w218171.w754461 hδ _ (w627666 i)).1 s ≠ (w902030.w218171.w754461 hδ _ (w627666 i)).1 s' := fun i => by
    by_contra! hc
    obtain ⟨v, w573381⟩ : ∃ v, ∀ᶠ u in 𝓝 (0 : ℂ), z i (θ i u) = v :=
      ⟨_, (w902030.w218171.w370175 hδ _ (w627666 i) (z i (θ i ((δ * (1 / 2 : ℝ) : ℝ) : ℂ)))).1 fun s => by
        simpa [w902030.w218171.w754461] using hc s ⟨1 / 2, by norm_num⟩⟩
    refine (h i).1 ((w950310 i).1.trans ((hasDerivAt_const 0 ((a i * v + b i) / (c i * v + d i))).congr_of_eventuallyEq
      ?_).deriv)
    filter_upwards [w573381, ev i] with u w303567 w824431
    rw [← w303567]
    exact eq_div_of_mul_eq w824431.2.2.2.2.2.1 w824431.2.2.2.2.2.2
  have hm := fun s : Z.w091487 => hb _ (w902030.w218171.v903242 hδ s.2)
  have e2 : ∀ v : Fin 2 → ℂ, ![v 0, v 1] = v := fun v => funext fun k => by fin_cases k <;> rfl
  obtain ⟨N, n1, w570428⟩ := Z.w737235 Z.w878467.w313742 _ _ (w902030.w218171.w754461 hδ _ (w627666 0)).2 (w902030.w218171.w754461 hδ _ (w627666 1)).2
    (fun s => ((hm s).1 0).1.1) (fun s => ((hm s).1 1).1.1) (w597550 0) (w597550 1) H' (map (algebraMap C ℂ) G) w456038
    ((map_ne_zero_iff _ inj).2 hG) (fun s => (congrArg (eval · H') (e2 fun i => z i (θ i _))).trans
      (w475049 _ _ (fun i => ((hm s).1 i).1.2.2.2.2.2.2) ((eval_map ..).trans (hm s).2.1)))
    fun s => (congrArg (eval · _) (e2 fun i => w478872 (z i (θ i _)))).trans ((eval_map ..).trans (hm s).2.2)
  obtain ⟨Φ, -, hΦ⟩ := w899608 N (Nat.pos_of_ne_zero fun h0 =>
    w099071.w684496 _ _ (h0 ▸ w570428 ⟨1 / 2, by norm_num⟩))
  refine ⟨N, n1.trans ((degreeOf_le_totalDegree _ _).trans (Finset.sup_mono (support_map_subset _ _))), (hΦ _ _).1 ?_⟩
  have w303567 := (w902030.w218171.w370175 hδ (fun u => aeval (fun i => w478872 (z i (θ i u))) Φ) (fun u hu =>
    Z.w100673.w009814 _ u (fun i => ((hb u hu).1 i).2.2) Φ) 0).1 fun s =>
      (congrArg (aeval · Φ) (e2 _).symm).trans ((hΦ _ _).2 (w570428 s))
  simpa only [x0, e2] using w303567.self_of_nhds

end w510821.A

theorem w510821.w500392 : w510821.w785269 → w510821.w275580 := by
  intro _ C D t P Q R H G h
  refine w510821.A.w574582 C ((D (t 0))⁻¹ • D) t P Q R H G (fun i => ?_) (inv_mul_cancel₀ (h 0).1)
  obtain ⟨a, b, r1, r2, w080042⟩ := h i
  refine ⟨mul_ne_zero (inv_ne_zero (h 0).1) a, b, ?_, ?_, ?_⟩ <;>
    simp only [Derivation.smul_apply, smul_eq_mul, r1, r2, w080042, mul_assoc]
