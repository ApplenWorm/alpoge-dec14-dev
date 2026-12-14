import P.M37608
import P.M19806
import P.M63188

noncomputable section

open Metric Set Filter Topology

namespace w439130.w772194.w662324

variable {N n : ℕ}

theorem w606898 (C : Cone N n) {y : v506607 N} (V : Fin n → v506607 N)
    (hV : C.w012146 y (Fin.cons y V)) : ∃ χ : v506607 n → v506607 N, AnalyticAt ℂ χ 0 ∧
      w926074 χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.w012146 (χ t) (w926074 χ t) := by
  classical
  obtain ⟨hy, w509353, w021286⟩ := hV
  obtain ⟨μ, hμ, hloc⟩ := v385816.w655397 C hy
  let g : Fin C.w492881 → v506607 N := fun a => w466165 (C.eqn (μ a)) y
  let F : v506607 N → v506607 C.w492881 := fun z a => MvPolynomial.eval z (C.eqn (μ a))
  choose L hL w859586 using fun a => w503190.w028205 (C.eqn (μ a)) y
  have hF : HasStrictFDerivAt F (ContinuousLinearMap.pi L) y := hasStrictFDerivAt_pi.2 hL
  obtain ⟨U₀, hU₀⟩ := (Matrix.of g).mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (v385816.w515658 g hμ))
  let U : v506607 C.w492881 →L[ℂ] v506607 N := LinearMap.toContinuousLinearMap U₀
  have hLU : ∀ w, ContinuousLinearMap.pi L (U w) = w := by
    intro w
    funext a
    have h := congr_fun (LinearMap.congr_fun hU₀ w) a
    simpa [w859586, Matrix.mulVec, U, g] using h
  let A : v506607 n →L[ℂ] v506607 N := ∑ j, (ContinuousLinearMap.proj j).smulRight (V j)
  have hA : ∀ t, A t = ∑ j, t j • V j := fun t => by simp [A]
  have w569935 : ∀ t, ContinuousLinearMap.pi L (A t) = 0 := by
    intro t
    funext a
    have hT : ∀ j, w466165 (C.eqn (μ a)) y ⬝ᵥ V j = 0 := fun j => by
      simpa using w509353 j.succ (μ a)
    simp [hA, map_sum, map_smul, w859586, hT]
  let Φ' : v506607 n × v506607 C.w492881 →L[ℂ] v506607 N :=
    A.comp (ContinuousLinearMap.fst ℂ _ _) + U.comp (ContinuousLinearMap.snd ℂ _ _)
  let Φ : v506607 n × v506607 C.w492881 → v506607 N := fun p => y + Φ' p
  have hΦ : ∀ p, HasStrictFDerivAt Φ Φ' p := fun p => Φ'.hasStrictFDerivAt.const_add y
  have w120671 : Φ 0 = y := by simp [Φ]
  let Λ : v506607 n × v506607 C.w492881 → v506607 n × v506607 C.w492881 := fun p => (p.1, F (Φ p))
  have hF0 : HasStrictFDerivAt F (ContinuousLinearMap.pi L) (Φ 0) := by rw [w120671]; exact hF
  have w424689 : HasStrictFDerivAt Λ ((ContinuousLinearMap.fst ℂ _ _).prod ((ContinuousLinearMap.pi L).comp Φ')) 0 :=
    hasStrictFDerivAt_fst.prodMk (hF0.comp 0 (hΦ 0))
  let e := ContinuousLinearEquiv.refl ℂ (v506607 n × v506607 C.w492881)
  have w759487 : (ContinuousLinearMap.fst ℂ (v506607 n) (v506607 C.w492881)).prod ((ContinuousLinearMap.pi L).comp Φ') =
      (e : (v506607 n × v506607 C.w492881) →L[ℂ] (v506607 n × v506607 C.w492881)) := by
    refine ContinuousLinearMap.ext fun p => Prod.ext rfl ?_
    simp [Φ', w569935, hLU, e]
  have hΛ : HasStrictFDerivAt Λ (e : (v506607 n × v506607 C.w492881) →L[ℂ] (v506607 n × v506607 C.w492881)) 0 := w759487 ▸ w424689
  have w298432 : F y = 0 := funext fun a => hy.2 (μ a)
  have w437587 : Λ 0 = 0 := by simp [Λ, w120671, w298432]
  let P := hΛ.toOpenPartialHomeomorph Λ
  have hs : (0 : v506607 n × v506607 C.w492881) ∈ P.source := hΛ.mem_toOpenPartialHomeomorph_source
  have ht : (0 : v506607 n × v506607 C.w492881) ∈ P.target := by
    simpa [w437587] using hΛ.image_mem_toOpenPartialHomeomorph_target
  have hP0 : P.symm 0 = 0 := by
    have := P.left_inv hs
    simpa [P, w437587] using this
  have w350875 : AnalyticAt ℂ Λ 0 := by
    refine analyticAt_fst.prod ?_
    have hFa : AnalyticAt ℂ F (Φ 0) := AnalyticAt.pi fun a => w503190.w274650 _ _
    exact hFa.comp (analyticAt_const.add (Φ'.analyticAt _))
  have hsymm : AnalyticAt ℂ P.symm 0 := by
    refine P.analyticAt_symm (i := e) ht ?_ ?_
    · simpa [hP0, P] using w350875
    · simpa [hP0, P] using hΛ.hasFDerivAt.fderiv
  let χ : v506607 n → v506607 N := fun t => Φ (P.symm (t, 0))
  have w783849 : ((0 : v506607 n), (0 : v506607 C.w492881)) = 0 := rfl
  have w660186 : Tendsto (fun t : v506607 n => (t, (0 : v506607 C.w492881))) (𝓝 0) (𝓝 0) := by
    rw [← w783849]
    exact (continuous_id.prodMk (continuous_const (y := (0 : v506607 C.w492881)))).tendsto (0 : v506607 n)
  have w629673 : AnalyticAt ℂ (fun t : v506607 n => (t, (0 : v506607 C.w492881))) 0 := analyticAt_id.prod analyticAt_const
  have hψ : AnalyticAt ℂ (fun t : v506607 n => P.symm (t, 0)) 0 :=
    AnalyticAt.comp (g := P.symm) (f := fun t : v506607 n => (t, (0 : v506607 C.w492881))) (x := 0) hsymm w629673
  have w859501 : AnalyticAt ℂ χ 0 := (analyticAt_const.add (Φ'.analyticAt _)).comp hψ
  have w549795 : χ 0 = y := by
    show Φ (P.symm ((0 : v506607 n), (0 : v506607 C.w492881))) = y
    rw [Prod.mk_zero_zero, hP0, w120671]
  have hinv : HasStrictFDerivAt P.symm (e.symm : (v506607 n × v506607 C.w492881) →L[ℂ] (v506607 n × v506607 C.w492881)) 0 := by
    have := hΛ.to_localInverse
    rw [w437587] at this
    exact this
  have w831456 : HasFDerivAt (fun t : v506607 n => P.symm (t, 0))
      ((e.symm : (v506607 n × v506607 C.w492881) →L[ℂ] (v506607 n × v506607 C.w492881)).comp
        (ContinuousLinearMap.inl ℂ (v506607 n) (v506607 C.w492881))) 0 :=
    have h1 : HasFDerivAt P.symm (e.symm : (v506607 n × v506607 C.w492881) →L[ℂ] (v506607 n × v506607 C.w492881))
        ((ContinuousLinearMap.inl ℂ (v506607 n) (v506607 C.w492881)) 0) := hinv.hasFDerivAt
    h1.comp (0 : v506607 n) (ContinuousLinearMap.inl ℂ (v506607 n) (v506607 C.w492881)).hasFDerivAt
  have hD : HasFDerivAt χ (Φ'.comp ((e.symm : (v506607 n × v506607 C.w492881) →L[ℂ] (v506607 n × v506607 C.w492881)).comp
      (ContinuousLinearMap.inl ℂ (v506607 n) (v506607 C.w492881)))) 0 :=
    (hΦ _).hasFDerivAt.comp (0 : v506607 n) w831456
  have w560890 : w926074 χ 0 = Fin.cons y V := by
    unfold w926074
    rw [w549795, hD.fderiv]
    congr 1
    funext j
    simp [Φ', e, hA, w984732, Pi.single_apply, ite_smul]
  have hT : ∀ᶠ t in 𝓝 (0 : v506607 n), ((t, (0 : v506607 C.w492881)) ∈ P.target) :=
    w660186.eventually (P.open_target.mem_nhds ht)
  have w164261 : ∀ᶠ t in 𝓝 (0 : v506607 n), F (χ t) = 0 := hT.mono fun t w654578 => by
    have := P.right_inv w654578
    exact congrArg Prod.snd this
  have w358694 : Tendsto χ (𝓝 0) (𝓝 y) := w549795 ▸ w859501.continuousAt.tendsto
  have w557215 : ∀ᶠ t in 𝓝 (0 : v506607 n), χ t ∈ C.w715738 :=
    ((w358694.eventually hloc).and w164261).mono fun t h => h.1 fun a => congrFun h.2 a
  have hcont : ContinuousAt (fun t => w926074 χ t) 0 := by
    refine continuousAt_pi.2 fun a => ?_
    refine Fin.cases ?_ (fun i => ?_) a
    · simpa [w926074] using w859501.continuousAt
    · simpa [w926074] using w859501.fderiv.continuousAt.clm_apply continuousAt_const
  have w251804 : ∀ᶠ t in 𝓝 (0 : v506607 n), LinearIndependent ℂ (w926074 χ t) := by
    have h1 := hcont.tendsto
    rw [w560890] at h1
    exact h1.eventually w021286.eventually
  refine ⟨χ, w859501, w560890, ?_⟩
  filter_upwards [w557215.eventually_nhds, w859501.eventually_analyticAt, w251804] with t ht w630299 hli
  refine ⟨ht.self_of_nhds, fun a => ?_, hli⟩
  refine Fin.cases ?_ (fun i => ?_) a
  · intro j
    obtain ⟨d, hd⟩ := C.homogeneous j
    simp only [w926074, Fin.cons_zero]
    rw [w503190.w956447 hd, (ht.self_of_nhds).2 j, mul_zero]
  · intro j
    obtain ⟨w387013, w162880, w749258⟩ := w503190.w028205 (C.eqn j) (χ t)
    have h1 : HasFDerivAt (fun s => MvPolynomial.eval (χ s) (C.eqn j)) (w387013.comp (fderiv ℂ χ t)) t :=
      w162880.hasFDerivAt.comp t w630299.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun s => MvPolynomial.eval (χ s) (C.eqn j)) (0 : v506607 n →L[ℂ] ℂ) t :=
      (hasFDerivAt_const (0 : ℂ) t).congr_of_eventuallyEq (ht.mono fun s hs => hs.2 j)
    have h3 := congrArg (fun D : v506607 n →L[ℂ] ℂ => D (w984732 i)) (h1.unique h2)
    simp only [w926074, Fin.cons_succ]
    rw [← w749258]
    simpa using h3

end w439130.w772194.w662324
