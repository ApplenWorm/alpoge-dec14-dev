import Mathlib
import P.M71941
import P.M92900
import P.M82588
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w147571 {κ : Type} [Fintype κ] (t : κ → ℂ) (F : κ → ℂ → ℂ) (h : ∀ k, w623612 (F k)) :
    w623612 fun u => ∑ k, t k * F k u := by
  choose C hC using h
  refine ⟨∑ k, (‖t k‖ + 1) * |C k|, fun u h1 h2 => (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h3 : |C k| ≤ ∑ k, (‖t k‖ + 1) * |C k| :=
    (le_mul_of_one_le_left (abs_nonneg _) (by simp)).trans
      (Finset.single_le_sum (f := fun k => (‖t k‖ + 1) * |C k|) (fun k _ => by positivity) (Finset.mem_univ k))
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (by simp) ((hC k u h1 h2).trans ?_) (norm_nonneg _) (by positivity)
  exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h3) (by linarith))) (Real.exp_pos _).le (abs_nonneg _)

theorem w832396.lift {g r : ℕ} {m : Type} [Fintype m] {U : w369767 (g + r) m} (hU : w832396 U) {β : ℂ → w541248 (g + r)}
    (hβ : w840301 U β) : ∃ C : ℝ, ∀ u ∈ v017302, ∀ i j, |(w833695 (sym (β u)) i j).im| ≤ C * (1 + u.im) := by
  obtain ⟨C, hC⟩ := hU.w609506
  obtain ⟨-, hm, C', hC'⟩ := hβ
  refine ⟨|C| * (2 + |C'|), fun u hu i j => (hC _ (hm hu) i j).trans ?_⟩
  have hy : 0 < u.im := hu
  have h0 := norm_nonneg (U.x (β u))
  have ha := abs_nonneg C'
  have he : 1 ≤ Real.exp (|C'| * u.im) := Real.one_le_exp (by positivity)
  have h1 : 2 + ‖U.x (β u)‖ ≤ (2 + |C'|) * Real.exp (|C'| * u.im) := by
    have : C' * Real.exp (C' * u.im) ≤ |C'| * Real.exp (|C'| * u.im) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) hy.le))
        (Real.exp_pos _).le ha
    nlinarith [hC' u hu]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h2
  have h3 := Real.log_le_self (show 0 ≤ 2 + |C'| by positivity)
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (by nlinarith) (Real.log_nonneg (by linarith)) (abs_nonneg _)

def w936330 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : IsUnit A.det) :
    (n × n → ℂ) ≃L[ℂ] (n × n → ℂ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun y x => (A * of fun i j => y (i, j)) x.1 x.2
    map_add' := fun y y' => by
      funext x
      simp only [Matrix.mul_apply, of_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c y => by
      funext x
      simp only [Matrix.mul_apply, of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
        mul_left_comm]
    invFun := fun y x => (A⁻¹ * of fun i j => y (i, j)) x.1 x.2
    left_inv := fun y => by
      funext x
      exact congrFun (congrFun (nonsing_inv_mul_cancel_left A (of fun i j => y (i, j)) hA) x.1) x.2
    right_inv := fun y => by
      funext x
      exact congrFun (congrFun (mul_nonsing_inv_cancel_left A (of fun i j => y (i, j)) hA) x.1) x.2 }

theorem w036958 : w064036 := by
  intro _ c1 w712515 w583709 t1 w078591 root w969884 fix w665068 w285731 w107732 top g r m d _ _ _ U v1 C Q D a s w656176 A hU hF hS c H hdn w148330 hom
  obtain ⟨⟨w767005, w058356, ha⟩, ⟨hs, hg⟩, w050337, w313712⟩ := hS
  have hD : ∀ᶠ w in 𝓝 a, w ∈ D := w767005.mem_nhds ha
  have hW : ∀ w ∈ D, s w ∈ C.W := fun w hw => hF.all.1 ▸ (w050337 w hw).1.2.1
  have w779249 : ∀ w ∈ D, (C.w517287 (s w)).det ≠ 0 := fun w hw => (C.ne _ (hW w hw)).2
  have hA : A.det ≠ 0 := fun h0 => w779249 a ha (by rw [← w313712, det_mul, h0, zero_mul])
  have hG : C.G = C.w517287 := funext fun v => by simp [w591428.G, hF.all.2]
  have w817546 : w906474 ℂ (fun w => A * w656176 w) D := fun i j w hw =>
    w132309 (f := fun _ => A) (fun _ _ => analyticAt_const) (fun i j => hg i j w hw) i j
  have hc : w906474 ℂ c D := fun i j w hw => w132309 (fun i j => w817546 i j w hw)
    (w417481 (fun i j => AnalyticAt.comp (g := fun v => C.w517287 v i j) (C.w681595 i j _ (C.sub (hW w hw))) (hs w hw))
      (w779249 w hw)) i j
  have hcd : ∀ w ∈ D, (c w).det ≠ 0 := fun w hw => by
    simp only [c, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (mul_ne_zero hA (w050337 w hw).2) (inv_ne_zero (w779249 w hw))
  have hc1 : c a = 1 := by
    simp only [c, w313712]
    exact mul_nonsing_inv _ (w779249 a ha).isUnit
  have w757326 := w583709 d _ c D H w767005 w058356 hc hcd hom ⟨a, ha, hc1⟩
  let σ : (d → ℂ) → v996760 (g + r) (w768082 (g + r) × w768082 (g + r)) := fun w => (s w, fun e => w656176 w e.1 e.2)
  have hσ : ∀ w ∈ D, AnalyticAt ℂ σ w := fun w hw => (hs w hw).prod (analyticAt_pi_iff.2 fun e => hg e.1 e.2 w hw)
  have w800729 : ∀ w ∈ D, (w, σ w) ∈ w364208 U Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (w767005.mem_nhds hw) fun y hy => (w050337 y hy).1⟩
  obtain ⟨Γ, hΓ, w946260⟩ := w712515 _ _ _ Q.h _ U.Γ (c1 _ m _ _ U Q) (a, σ a) (w800729 _ ha)
  set S0 := connectedComponentIn (w364208 U Q) (a, σ a) with hS0
  have hgr : ∀ w ∈ D, (w, σ w) ∈ S0 := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' D) := w058356.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a, σ a)) ⟨_, ha, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact w800729 w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have w871936 : ∀ p ∈ S0, w897359 U Q p.1 p.2 := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    exact h2 ▸ h3.self_of_nhds
  set L := w936330 A hA.isUnit with hL
  have hcov := w078591 _ _ _ Q.h S0 Γ L w946260
  set S := (fun p : w052118 (g + r) d (w768082 (g + r) × w768082 (g + r)) => (p.1, p.2.1, L p.2.2)) '' S0 with hSd
  have hconn : IsConnected S := (isConnected_connectedComponentIn_iff.2 (w800729 _ ha)).image _ (by fun_prop)
  have w976298 : ∀ p ∈ S, p.2.1 ∈ U.Ω := by
    rintro _ ⟨p, hp, rfl⟩
    exact (w871936 p hp).2.1
  have w114966 : ∀ w ∈ D, (w, s w, fun x : w768082 (g + r) × w768082 (g + r) => (A * w656176 w) x.1 x.2) ∈ S := fun w hw =>
    ⟨_, hgr w hw, rfl⟩
  have hlift : ∀ β, Lift Q.h S β → w840301 U (fun u => (β u).2.1) ∧ ∀ x, w623612 fun u => (β u).2.2 x := fun β hβ => by
    have h0 := root _ m d _ U Q S0 (fun u => ((β u).1, (β u).2.1, L.symm (β u).2.2)) w871936
      ⟨fun u hu => (analyticAt_fst.comp (hβ.w464246 u hu)).prod
        ((analyticAt_fst.comp (analyticAt_snd.comp (hβ.w464246 u hu))).prod
          ((L.symm.analyticAt _).comp (analyticAt_snd.comp (analyticAt_snd.comp (hβ.w464246 u hu))))), fun u hu => by
        obtain ⟨p, hp, h⟩ := hβ.mem u hu
        simpa only [← h, ContinuousLinearEquiv.symm_apply_apply] using hp, hβ.w050328⟩
    refine ⟨h0.1, fun x => ?_⟩
    have := w147571 (fun k => A x.1 k) _ fun k => h0.2 (k, x.2)
    convert this using 2 with u
    exact congrFun (L.apply_symm_apply (β u).2.2).symm x
  have hM : w402664 Q.h S Γ := ⟨hcov, hconn, fun γ hγ => (hU.w462907 γ (hΓ hγ)).1, fun p hp => hU.mem _ (w976298 p hp),
    fun β hβ => hU.lift (hlift β hβ).1⟩
  obtain ⟨𝔩, 𝔫, hn⟩ := w969884 g r d _ Q.h S Γ hM
  have hT : sym (s a) ∈ (fun p : w052118 (g + r) d (w768082 (g + r) × w768082 (g + r)) => sym p.2.1) '' S := ⟨_, w114966 a ha, rfl⟩
  have w523213 : ∀ {F : (d → ℂ) → v460876 (g + r) ℂ}, w906474 ℂ F D → w906474 ℂ F {a} := fun h i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact h i j a ha
  have w248070 := t1 _ m d U v1 C Q.h S Γ H s (fun w => A * w656176 w) a hcov hconn.isPreconnected hΓ w976298
    (hs a ha).continuousAt (w523213 w817546) (by rw [hG]; exact w313712)
    (hD.mono fun w hw => ⟨w114966 w hw, hW w hw, by rw [hG]; exact w757326 w hw⟩)
  have hcst := w665068 _ d Q.h S Γ C.w517287 s (fun w => A * w656176 w) a hcov hconn.isPreconnected
    (fun p hp => ⟨fun i j w hw => by rw [Set.mem_singleton_iff.1 hw]; exact C.w681595 i j _ (w976298 p hp), fun γ hγ =>
      (hF.sign γ (hΓ hγ)).imp fun ε h => ⟨h.1, h.2 _ (w976298 p hp)⟩⟩)
    (fun β hβ i j => ⟨hF.w050328 i j _ (hlift β hβ).1, (hlift β hβ).2 _⟩) (hs a ha) (w523213 w817546) w313712
    (by rw [w313712]; exact w779249 a ha) (hD.mono w114966) hdn
  have w974735 := w107732 g r d 𝔫 c a (w523213 hc) hc1 (hD.mono fun w hw => by
    have := w285731 g r Γ _ 𝔫 _ hcst (hn.w831843 _ hT).2.2.1.1
      (fun γ hγ => ⟨hM.w462907 γ hγ, fix g r _ Γ 𝔩 𝔫 hn ⟨_, hT⟩ γ hγ (hU.w462907 γ (hΓ hγ)).2⟩) _ ⟨_, w114966 w hw, rfl⟩ (w779249 w hw)
    convert this using 1
    simp only [c, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul]
    rfl)
  refine ⟨S, Γ, 𝔩, 𝔫, hM, hn, w114966, fun E hE => Submodule.finrank_mono (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨x, hx, h⟩ := top g r _ Γ 𝔩 𝔫 H hn w148330 w248070 w974735 _ hT B hB
  exact (show ev _ (w228282.toC B) ∈ E from h ▸ hE x hx)

end w228282.w468798
