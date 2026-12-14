import Mathlib
import P.M51130
import P.M54433

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.P.w171634

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem w096738 {α : Type*} (s : Finset α) (f : α → ℝ) : ∃ Y : ℝ, ∀ a ∈ s, f a ≤ Y :=
  ⟨∑ a ∈ s, |f a|, fun a ha =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |f a|) (fun _ _ => abs_nonneg _) ha)⟩

theorem w977888 (u : ℂ) : w221971 u ≠ 0 := Complex.exp_ne_zero _

theorem w569377 : Differentiable ℂ w221971 := fun u =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I))).cexp

theorem w339623 (e : ℕ) (u w : ℂ) : w221971 ((e : ℂ) * u + w) = w221971 u ^ e * w221971 w := by
  unfold w221971
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem w803120 {ε : ℝ} (hε : 0 < ε) : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ u : ℂ, Y ≤ u.im → ‖w221971 u‖ < ε := by
  refine ⟨|Real.log ε| + 1, by positivity, fun u hu => ?_⟩
  rw [w682405]
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) := by
        apply Real.exp_lt_exp.mpr
        have h1 : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
        have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have h3 : 0 ≤ u.im := by linarith [abs_nonneg (Real.log ε)]
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) h3]
    _ = ε := Real.exp_log hε

theorem w367404 (hJ1 : w585370) (c : ℂ) : ∃ z ∈ v017302, w478872 z ≠ c := by
  obtain ⟨w279962, C, hY⟩ := hJ1.2.2.2.2.2
  have hm := le_max_right w279962 (0 : ℝ)
  have hm' := le_max_left w279962 (0 : ℝ)
  have ha := abs_nonneg C
  have hb := abs_nonneg (Real.log ‖c‖)
  set y : ℝ := max w279962 0 + |C| + |Real.log ‖c‖| + 1 with hy
  have w248812 : (Complex.I * (y : ℂ)).im = y := by simp
  have hy0 : 0 < y := by linarith
  refine ⟨Complex.I * y, by show 0 < (Complex.I * (y : ℂ)).im; rw [w248812]; exact hy0, fun h => ?_⟩
  have hb2 := (hY (Complex.I * y) (by rw [w248812]; linarith)).2
  rw [h, w248812] at hb2
  have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [le_abs_self C, le_abs_self (Real.log ‖c‖), mul_nonneg (sub_nonneg.mpr h2) hy0.le]

theorem w297859 (hJ1 : w585370) {U : Set ℂ} (hUo : IsOpen U) (w959747 : U ⊆ v017302)
    (w713276 : U.Nonempty) : (w478872 '' U).Infinite := by
  intro hfin
  obtain ⟨w, hw⟩ := w713276
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo w hw
  have hcont : ContinuousOn w478872 (ball w ε) := hJ1.1.1.continuousOn.mono (hball.trans w959747)
  have hconst : ∀ x ∈ ball w ε, w478872 x = w478872 w := fun x hx =>
    (convex_ball w ε).isPreconnected.constant_of_mapsTo hfin.isDiscrete hcont
      (fun y hy => ⟨y, hball hy, rfl⟩) hx (mem_ball_self hε)
  have hA : AnalyticOnNhd ℂ (fun z => w478872 z - w478872 w) v017302 :=
    (hJ1.1.1.sub (differentiableOn_const _)).analyticOnNhd w099071.A.w567072.w755986
  have w000881 : (fun z => w478872 z - w478872 w) =ᶠ[𝓝 w] 0 := by
    filter_upwards [ball_mem_nhds w hε] with x hx
    simp [hconst x hx]
  have heq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    w099071.A.w567072.w495770 (w959747 hw) w000881
  obtain ⟨z, hz, w713276⟩ := w367404 hJ1 (w478872 w)
  exact w713276 (sub_eq_zero.mp (heq hz))

theorem w839373 {n : ℕ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, MeromorphicAt (m k) 0)
    (F : MvPolynomial (Fin n) ℂ) :
    MeromorphicAt (fun q => MvPolynomial.eval (fun k => m k q) F) 0 := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using MeromorphicAt.const a 0
  | add p r hp hr =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p + r)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) +
          (fun q => MvPolynomial.eval (fun k => m k q) r) := by
      funext q
      simp
    rw [h]
    exact hp.add hr
  | mul_X p k hp =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p * MvPolynomial.X k)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) * m k := by
      funext q
      simp
    rw [h]
    exact hp.mul (hm k)

theorem w774498 {n : ℕ} {U : Set ℂ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, DifferentiableOn ℂ (m k) U)
    (F : MvPolynomial (Fin n) ℂ) :
    DifferentiableOn ℂ (fun q => MvPolynomial.eval (fun k => m k q) F) U := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using differentiableOn_const a
  | add p r hp hr =>
    refine (hp.add hr).congr ?_
    intro x _
    simp
  | mul_X p k hp =>
    refine (hp.mul (hm k)).congr ?_
    intro x _
    simp

theorem w837266 (hJ1 : w585370) {n : ℕ} (P : w558414 n) (k : Fin n) :
    DifferentiableOn ℂ (fun u => w478872 (P.β u k)) v017302 := by
  intro u hu
  have hφ : DifferentiableAt ℂ (P.φ k) (w221971 u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (w657218 hu))
  have h1 : DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (w221971 u)) u :=
    (differentiableAt_id.const_mul _).add (hφ.comp u (w569377 u))
  have h2 : DifferentiableAt ℂ w478872 (P.β u k) :=
    hJ1.1.1.differentiableAt (w099071.A.w567072.w755986.mem_nhds (w857373 P hu k))
  exact (h2.comp u h1).differentiableWithinAt

theorem w947241 (hJ1 : w585370) {n : ℕ} (P : w558414 n) (k : Fin n) :
    ∃ m : ℂ → ℂ, MeromorphicAt m 0 ∧ ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → w478872 (P.β u k) = m (w221971 u) := by
  have hφ : AnalyticAt ℂ (P.φ k) 0 :=
    (P.diff k).analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases he : P.e k = 0
  · have hH : P.φ k 0 ∈ v017302 := lt_of_lt_of_le P.w973946 (P.w134588 k 0 h0)
    have hj : AnalyticAt ℂ w478872 (P.φ k 0) :=
      hJ1.1.1.analyticAt (w099071.A.w567072.w755986.mem_nhds hH)
    refine ⟨fun q => w478872 (P.φ k q), (hj.comp hφ).meromorphicAt, 0, fun u _ => ?_⟩
    simp [w558414.β, he]
  · obtain ⟨w279962, C, hY⟩ := hJ1.2.2.2.2.2
    have hee : AnalyticAt ℂ w221971 (P.φ k 0) := w569377.analyticAt _
    have w660186 : AnalyticAt ℂ (fun q => q ^ P.e k * w221971 (P.φ k q)) 0 :=
      (analyticAt_id.pow _).mul (hee.comp hφ)
    have w096747 : (fun q : ℂ => q ^ P.e k * w221971 (P.φ k q)) 0 = 0 := by simp [he]
    have hh : AnalyticAt ℂ (fun q => w926984 (q ^ P.e k * w221971 (P.φ k q))) 0 :=
      AnalyticAt.comp_of_eq (g := w926984) hJ1.2.2.2.1 w660186 w096747
    refine ⟨fun q => (w926984 (q ^ P.e k * w221971 (P.φ k q)))⁻¹, hh.meromorphicAt.inv, max w279962 1,
      fun u hu => ?_⟩
    have hu1 : 1 ≤ u.im := le_trans (le_max_right _ _) hu
    have huH : u ∈ v017302 := show 0 < u.im by linarith
    have w588651 := w511360 P huH k
    have hbe : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (w221971 u)).im := by
      simp [w558414.β, Complex.add_im, Complex.mul_im]
    have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    have w096076 := P.w134588 k (w221971 u) (w657218 huH)
    have w112245 : w279962 ≤ (P.β u k).im := by
      rw [hbe]
      nlinarith [le_max_left w279962 1, P.w973946, mul_le_mul_of_nonneg_right he1 (by linarith : (0:ℝ) ≤ u.im)]
    have h1 := (hY (P.β u k) w112245).1
    have h2 : w221971 (P.β u k) = w221971 u ^ P.e k * w221971 (P.φ k (w221971 u)) := w339623 _ _ _
    rw [h2] at h1
    exact eq_inv_of_mul_eq_one_left h1

theorem w768470 (hJ1 : w585370) {n : ℕ} (P : w558414 n) (F : MvPolynomial (Fin n) ℂ) :
    (∀ u ∈ v017302, MvPolynomial.eval (w289926 (P.β u)) F = 0) ∨
      ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (w289926 (P.β u)) F ≠ 0 := by
  choose m hm w910918 w556062 using w947241 hJ1 P
  obtain ⟨w590009, w722820⟩ := w096738 Finset.univ w910918
  have key : ∀ u : ℂ, w590009 ≤ u.im →
      MvPolynomial.eval (w289926 (P.β u)) F = MvPolynomial.eval (fun k => m k (w221971 u)) F := by
    intro u hu
    rw [show w289926 (P.β u) = fun k => m k (w221971 u) from
      funext fun k => w556062 k u ((w722820 k (Finset.mem_univ _)).trans hu)]
  rcases (w839373 m hm F).eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨w916073, _, hee⟩ := w803120 hε
    set Y := max (max w590009 w916073) 1 with w850221
    have hz : ∀ u : ℂ, Y < u.im → MvPolynomial.eval (w289926 (P.β u)) F = 0 := fun u hu => by
      have h1 : w590009 ≤ u.im := by linarith [le_max_left w590009 w916073, le_max_left (max w590009 w916073) 1]
      have h2 : w916073 ≤ u.im := by linarith [le_max_right w590009 w916073, le_max_left (max w590009 w916073) 1]
      rw [key u h1]
      exact hball (by rw [dist_zero_right]; exact hee u h2)
        (Set.mem_compl_singleton_iff.mpr (w977888 u))
    have hA : AnalyticOnNhd ℂ (fun u => MvPolynomial.eval (w289926 (P.β u)) F) v017302 :=
      (w774498 (fun k u => w478872 (P.β u k)) (fun k => w837266 hJ1 P k) F).analyticOnNhd
        w099071.A.w567072.w755986
    have w679825 : (1 : ℝ) ≤ Y := le_max_right _ _
    have hu0 : (Complex.I * ((Y + 1 : ℝ) : ℂ)).im = Y + 1 := by simp
    have w000881 : (fun u => MvPolynomial.eval (w289926 (P.β u)) F) =ᶠ[𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ))] 0 := by
      have hO : {u : ℂ | Y < u.im} ∈ 𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ)) :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by
          show Y < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im
          rw [hu0]
          linarith)
      filter_upwards [hO] with u hu using hz u hu
    intro u hu
    exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero w099071.A.w567072.w495770
      (show 0 < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im by rw [hu0]; linarith) w000881 hu
  · right
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨w916073, _, hee⟩ := w803120 hε
    refine ⟨max w590009 w916073, fun u hu => ?_⟩
    rw [key u (le_trans (le_max_left _ _) hu)]
    exact hball (by rw [dist_zero_right]; exact hee u (le_trans (le_max_right _ _) hu))
      (Set.mem_compl_singleton_iff.mpr (w977888 u))

theorem w895016 (hJ1 : w585370) {n : ℕ} (B : Finset (w558414 n))
    (G : Finset (MvPolynomial (Fin n) ℂ)) :
    ∃ Y : ℝ, ∀ P ∈ B, ∀ u : ℂ, Y ≤ u.im → w289926 (P.β u) ∈ w122918 G →
      ∀ u' ∈ v017302, w289926 (P.β u') ∈ w122918 G := by
  have h : ∀ (P : w558414 n) (F : MvPolynomial (Fin n) ℂ), ∃ Y : ℝ,
      (∀ u ∈ v017302, MvPolynomial.eval (w289926 (P.β u)) F = 0) ∨
        ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (w289926 (P.β u)) F ≠ 0 := by
    intro P F
    rcases w768470 hJ1 P F with h | ⟨Y, hY⟩
    exacts [⟨0, Or.inl h⟩, ⟨Y, Or.inr hY⟩]
  choose w844017 w706453 using h
  obtain ⟨Y, hY⟩ := w096738 (B ×ˢ G) (fun p => w844017 p.1 p.2)
  refine ⟨Y, fun P hP u hu hV u' hu' F hF => ?_⟩
  rcases w706453 P F with h | h
  · exact h u' hu'
  · exact absurd (hV F hF) (h u ((hY (P, F) (Finset.mem_product.mpr ⟨hP, hF⟩)).trans hu))

theorem w167382 {n : ℕ} (V : w569116 n) (P : w558414 n) (i : Fin n)
    (hconst : ∀ k, k ∉ V.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ v017302, P.β u k = z)
    (hinf : (w478872 '' ((fun u => P.β u i) '' v017302)).Infinite)
    (hV : ∀ u ∈ v017302, w289926 (P.β u) ∈ V.V) : Over P V := by
  refine ⟨hV, hconst, fun k hk ⟨w, hw⟩ => hinf ?_⟩
  refine ((V.fibre k hk (w478872 w)).image (fun x => x i)).subset ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨w289926 (P.β u), ⟨hV u hu, by simp [w289926, hw u hu]⟩, rfl⟩

end w099071.P.w171634
