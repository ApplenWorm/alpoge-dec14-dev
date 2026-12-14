import P.M65533
import P.M40600

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w777801
open Matrix Filter Topology w581521.L w347935
open NormedSpace (exp)

section
variable {E F κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
  [DecidableEq κ] {f : E → Matrix κ κ ℝ} {u : E → κ → ℝ} {x : E}
theorem w387650 [CompleteSpace E] [FiniteDimensional ℝ F] {f : E × F → F} (w464246 : AnalyticAt ℝ f (x, 0)) (l : F →ₗ[ℝ] F)
    (i : Function.Injective l) (e : ∀ᶠ v in 𝓝 0, f (x, v) = l v) :
    ∃ ψ : E → F, Tendsto ψ (𝓝 x) (𝓝 0) ∧ ∀ᶠ p in 𝓝 (x, 0), f p = 0 ↔ ψ p.1 = p.2 := by
  have := FiniteDimensional.complete ℝ F
  have d := w464246.hasStrictFDerivAt
  have w136914 : (fderiv ℝ f (x, 0) ∘L .inr ℝ E F).IsInvertible := ⟨(LinearEquiv.ofInjectiveEndo l i).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v => (DFunLike.congr_fun ((d.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right x 0)).unique
      (l.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq e)) v).symm⟩
  exact ⟨_, d.tendsto_implicitFunctionOfProdDomain w136914, (d.eventually_apply_eq_iff_implicitFunctionOfProdDomain w136914).mono
    fun p k => by rwa [e.self_of_nhds, map_zero] at k⟩
def w056814 (f : E → Matrix κ κ ℝ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun y => f y i j) x
theorem w056814.det (h : w056814 f x) : AnalyticAt ℝ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem w056814.v308409 (h : w056814 f x) (d : (f x).det ≠ 0) : w056814 (fun y => (f y)⁻¹) x := fun i j => by
  have e : ∀ A : Matrix κ κ ℝ, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  refine ((h.det.inv d).mul (w056814.det (f := fun u => (f u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
    (.of_forall fun u => e _)
  by_cases u : a = j
  · exact (analyticAt_const (v := (Pi.single i 1 : κ → ℝ) b)).congr (.of_forall fun _ => (updateRow_apply.trans (if_pos u)).symm)
  · exact (h a b).congr (.of_forall fun _ => (updateRow_apply.trans (if_neg u)).symm)
omit [DecidableEq κ] in
theorem w056814.v481252 (h : w056814 f x) (k : AnalyticAt ℝ u x) : AnalyticAt ℝ (fun y => f y *ᵥ u y) x :=
  analyticAt_pi_iff.2 fun i => Finset.analyticAt_fun_sum _ fun j _ => (h i j).mul (analyticAt_pi_iff.1 k j)
omit [DecidableEq κ] [Fintype κ] in
theorem w056814.v957874 [FiniteDimensional ℝ E] (A : Matrix κ κ ℝ) (l : E →ₗ[ℝ] Matrix κ κ ℝ) : w056814 (fun y => A + l y) x := fun i j =>
  analyticAt_const.add ((LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ l)).analyticAt x)
end

variable {D : w063846} {c : w295602 D.n ℝ}
theorem w305471 (h : c ∈ D.X) : ∀ᶠ y in 𝓝 c, y ∈ w715738 D.L → y ∈ D.X := by
  have h0 := w915505 h
  have cp : Continuous (w669397 D.L c) := by unfold w669397 w178655; fun_prop
  have ce := (N.w303720.w638194.2 D).1
  have K : IsCompact {Y | Y ⬝ᵥ w814766 D.L c *ᵥ Y ≤ 1} := w115587 (w396750 h0) 1 (isClosed_le (by fun_prop) continuous_const) fun _ => id
  have w802905 : IsOpen {p : w295602 D.n ℝ × w295602 D.n ℝ | w669397 D.L c p.1 < D.n + p.2 ⬝ᵥ w814766 D.L c *ᵥ p.2} :=
    isOpen_lt (cp.comp continuous_fst) (by fun_prop)
  have c2 : Continuous fun p : w295602 D.n ℝ × w295602 D.n ℝ => exp (ad D.L ℝ (-p.2)) *ᵥ p.1 :=
    (ce.comp' continuous_snd.neg).matrix_mulVec continuous_fst
  have w538570 := IsOpen.preimage c2 (isOpen_ne_fun (f := fun z => (4 + (ad D.L ℝ c - ad D.L ℝ z) ^ 2).det) (by fun_prop)
    (continuous_const (y := 0)))
  have o := w802905.union w538570
  generalize hO : (_ ∪ _ : Set (w295602 D.n ℝ × w295602 D.n ℝ)) = O at o
  filter_upwards [(cp.tendsto c).eventually_le_const ((w913341 h0).trans_lt (lt_add_one _)),
    K.eventually_forall_of_forall_eventually (x₀ := c) (P := fun y Y => (y, Y) ∈ O) fun Y _ => o.mem_nhds (hO.le <| by
      by_cases z : Y = 0
      · exact .inr (by simpa [z, w611040] using (PosDef.ofNat 4).det_pos.ne')
      · exact .inl ((w913341 h0).trans_lt (lt_add_of_pos_right _ ((w396750 h0).dotProduct_mulVec_pos z))))] with y a b m
  obtain ⟨Y, p, z, k, t, rfl⟩ := w133764 h0 m
  have := low h0 p
  rw [w669397, v494659, p.v728589 h0 rfl, ← p.v728589 h0 t] at this
  have d := (hO.ge (b Y (le_of_add_le_add_left (this.trans a)))).resolve_left this.not_gt
  rw [Set.mem_preimage, mulVec_mulVec, w846479, mul_eq_one_comm.1 (w755093 _), one_mulVec] at d
  rw [w118672 h0 k t d]
  exact w421469 Y h

theorem w645499 {n : ℕ} {A : w427199 n ℝ} {v : w295602 n ℝ} {t : ℝ} (p : A *ᵥ A *ᵥ v = -v) (e : exp (t • A) *ᵥ v = v)
    (e' : exp (t • A) *ᵥ A *ᵥ v = A *ᵥ v) (z : Complex.exp (t * Complex.I) ≠ 1) : v = 0 := by
  have k : Real.cos t • v - Real.sin t • A *ᵥ v = v := dotProduct_eq _ _ fun u => by
    have d := fun t => (((Real.hasDerivAt_cos t).fun_mul (w964983.G.w634777 A u v t)).fun_sub ((Real.hasDerivAt_sin t).fun_mul
      (w964983.G.w634777 A u (A *ᵥ v) t))).congr_deriv (g' := 0) (by rw [p, mulVec_neg, dotProduct_neg]; ring)
    simpa [e, e', dotProduct_comm _ u, -mulVec_mulVec] using
      is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  have k' := congrArg (A *ᵥ ·) k
  simp only [mulVec_sub, mulVec_smul, p] at k'
  have s := Real.sin_sq_add_cos_sq t
  refine (smul_eq_zero.1 (show ((Real.cos t - 1) ^ 2 + Real.sin t ^ 2) • v = 0 by
    linear_combination (norm := module) (Real.cos t - 1) • k + Real.sin t • k')).resolve_left fun q => z ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, show Real.cos t = 1 by nlinarith,
    show Real.sin t = 0 by nlinarith]
  simp

variable (c) in
def w902096 (y : w295602 D.n ℝ) : w427199 D.n ℝ := (1 + ad D.L ℝ c ^ 2 - ad D.L ℝ c) + ad D.L ℝ y * ad D.L ℝ c ^ 2
variable (c) in
def v641011 (y : w295602 D.n ℝ) : w295602 D.n ℝ := (w902096 c y)⁻¹ *ᵥ (y - c)
theorem w726715 {b y : w295602 D.n ℝ} (p : w728383 D.L c b) (e : (1 - ad D.L ℝ b) *ᵥ y = (1 + ad D.L ℝ b) *ᵥ c) (d : (w902096 c y).det ≠ 0) :
    v641011 c y = b := by
  rw [v641011, show y - c = w902096 c y *ᵥ b from ?_, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
  simp only [w902096, add_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, w936305.1 p, mulVec_neg, w605519 b] at e ⊢
  linear_combination (norm := module) e

theorem v062926 : w719271 := fun D c h t z => by
  have h0 := w915505 h
  have am : w056814 (w902096 c) c := w056814.v957874 _ (LinearMap.mulRight ℝ _ ∘ₗ w447472 D.L ℝ)
  have d0 : (w902096 c c).det ≠ 0 := by
    rw [show w902096 c c = (1 - ad D.L ℝ c) * (1 - ad D.L ℝ c) by
      rw [w902096]; linear_combination (norm := noncomm_ring) h0.1, det_mul]
    exact mul_self_ne_zero.2 (left_ne_zero_of_mul ((det_mul _ (1 + 1 + ad D.L ℝ c + ad D.L ℝ c ^ 2)).symm.trans_ne (by
      rw [show (1 - ad D.L ℝ c) * (1 + 1 + ad D.L ℝ c + ad D.L ℝ c ^ 2) = 1 + 1 by
        linear_combination (norm := noncomm_ring) -h0.1]
      exact (PosDef.one.add PosDef.one).det_pos.ne')))
  have d1 := am.det.continuousAt.eventually_ne d0
  have w085426 : AnalyticAt ℝ (v641011 c) c := (am.v308409 d0).v481252 (analyticAt_id.sub analyticAt_const)
  have ap : AnalyticAt ℝ (w353116 D.L c) 0 := (((w056814.v957874 1 (-w447472 D.L ℝ)).v308409 (by simp)).v481252 ((w056814.v957874 1 (w447472 D.L ℝ)).v481252
    (analyticAt_const (v := c)))).congr (.of_forall fun b => by simp only [w353116, mulVec_mulVec, sub_eq_add_neg]; rfl)
  have hm := w206903 (L := D.L) (t • c)
  have g1 : exp (ad D.L ℝ (t • c)) *ᵥ c = c := ((N.w303720.w638194.1 _ _).1 0 c (by
    rw [w758509, smul_mulVec, w567354, smul_zero, zero_smul])).trans (by simp)
  have g2 := hm.w059037 c
  have w022064 := fun v p e e' => w645499 (A := ad D.L ℝ c) (v := v) p e e' z
  rw [g1] at g2
  rw [← w758509] at w022064
  generalize exp (ad D.L ℝ (t • c)) = g₀ at hm g1 g2 w022064
  obtain ⟨π, p1, p2⟩ : ∃ π : w295602 D.n ℝ →L[ℝ] w295602 D.n ℝ, (∀ v, w728383 D.L c (π v)) ∧ ∀ v, w728383 D.L c v → π v = v :=
    ⟨LinearMap.toContinuousLinearMap ((ad D.L ℝ c).mulVecLin ∘ₗ (-(ad D.L ℝ c).mulVecLin)), fun v => w383314 h0 _,
      fun v p => (mulVec_neg _ _).trans (neg_eq_iff_eq_neg.2 (w936305.1 p))⟩
  have w042049 : ∀ v, w728383 D.L c (g₀ *ᵥ π v) := fun v => w936305.2 (by rw [← g2, ← g2, w936305.1 (p1 v), mulVec_neg])
  have a1 : AnalyticAt ℝ (fun v => w353116 D.L c (π v)) 0 := ap.comp_of_eq (π.analyticAt 0) (map_zero π)
  have e1 : w353116 D.L c (π 0) = c := by rw [map_zero]; exact (w328778 h0).2.symm
  have a2 : AnalyticAt ℝ (fun p : (Fin D.n → Fin D.n → ℝ) × w295602 D.n ℝ => of p.1 *ᵥ w353116 D.L c (π p.2)) (g₀, 0) :=
    w056814.v481252 (fun i j => show AnalyticAt ℝ (fun y : (Fin D.n → Fin D.n → ℝ) × w295602 D.n ℝ => y.1 i j) _ from
      analyticAt_pi_iff.1 (show AnalyticAt ℝ (fun y : (Fin D.n → Fin D.n → ℝ) × w295602 D.n ℝ => y.1 i) _ from
        analyticAt_pi_iff.1 analyticAt_fst i) j) (a1.comp_of_eq analyticAt_snd rfl)
  have e2 : g₀ *ᵥ w353116 D.L c (π 0) = c := by rw [e1, g1]
  have d2 := (a2.continuousAt.tendsto.mono_right (congrArg 𝓝 e2).le).eventually (d1.and (w305471 h))
  have w747348 : ∀ᶠ v in 𝓝 0, π v ∈ L.w283160 D.L c := ((π.continuous.tendsto' 0 0 (map_zero π)).eventually
    (w799412 h0 (w328778 h0).1)).mono fun v k => k (p1 v)
  obtain ⟨ψ, s1, s2⟩ := w387650 (E := Fin D.n → Fin D.n → ℝ) (f := fun p : (Fin D.n → Fin D.n → ℝ) × w295602 D.n ℝ => v641011 c (of p.1 *ᵥ w353116 D.L c (π p.2)) - p.2) (x := g₀)
    ((w085426.comp_of_eq a2 e2).sub analyticAt_snd) (g₀.mulVecLin ∘ₗ π.toLinearMap - LinearMap.id)
    ((injective_iff_map_eq_zero _).2 fun v k => by
      have k : g₀ *ᵥ π v = v := sub_eq_zero.1 k
      have p := k ▸ w042049 v
      rw [p2 v p] at k
      exact w022064 v (w936305.1 p) k (by rw [g2, k]))
    ((w747348.and ((Continuous.prodMk_right g₀).continuousAt.eventually d2)).mono fun v k => congrArg (· - v) (w726715 (w042049 v) (by
      have := congrArg (g₀ *ᵥ ·) ((w392670 (z := c) k.1).1 rfl)
      simp only [add_mulVec, sub_mulVec, one_mulVec, mulVec_add, mulVec_sub, hm.w059037, g1] at this ⊢
      exact this) k.2.1))
  obtain ⟨A, u1, B, w780697, w991243⟩ := eventually_prod_iff.1 ((nhds_prod_eq (x := g₀) (y := (0 : w295602 D.n ℝ))).ge (s2.and d2))
  have w034423 : ∀ y ∈ D.X, (w902096 c y).det ≠ 0 → w353116 D.L c (π (v641011 c y)) = y := fun y m d => by
    obtain ⟨b, q, rfl⟩ := (w062206 h0).1.le ((w770728 h).ge m)
    rw [w726715 q.1 ((w392670 q).1 rfl) d, p2 b q.1]
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (d1.and ((w085426.continuousAt.tendsto.mono_right (congrArg 𝓝
    (show v641011 c c = 0 by rw [v641011, sub_self, mulVec_zero])).le).eventually w780697))), fun O o => ?_⟩
  have w125775 : ∀ v, π v ∈ L.w283160 D.L c → w353116 D.L c (π v) ∈ D.X := fun v k => (w770728 h).le ((w062206 h0).1.ge ⟨_, k, rfl⟩)
  filter_upwards [u1, s1.eventually (w780697.and (w747348.and ((tendsto_nhdsWithin_iff.2
    ⟨a1.continuousAt.tendsto.mono_right (congrArg 𝓝 e1).le, w747348.mono w125775⟩).eventually o)))] with g w456038 w475049 a
  obtain ⟨v1, v2, v3⟩ := w991243 w456038 w475049.1
  refine ⟨_, w475049.2.2, (w034423 _ (v3 (w954675.w715738 a.2 (mul_nonsing_inv g a.1) (w915505 (w125775 _ w475049.2.1)))) v2).symm.trans
    (congrArg (fun v => w353116 D.L c (π v)) (sub_eq_zero.1 (v1.2 rfl))), fun q m e => (w034423 q m.1 m.2.1).symm.trans
    (congrArg (fun v => w353116 D.L c (π v)) ((w991243 w456038 m.2.2).1.1 (sub_eq_zero.2 ?_)).symm)⟩
  exact congrArg (v641011 c) ((congrArg (g *ᵥ ·) (w034423 q m.1 m.2.1)).trans e)

end w581521.w240050.w777801
