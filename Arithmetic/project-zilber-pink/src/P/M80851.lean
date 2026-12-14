import P.M20876
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w581521.v783488
open w810138.w468798 w228282.w468798

private lemma w190368 {d : Type} (P : Polynomial (MvPolynomial d ℂ))
    (h : MvPolynomial d ℂ) (sep : ∃ u v, u * P + v * Polynomial.derivative P = Polynomial.C h)
    (w : d → ℂ) (y : ℂ) (hw : MvPolynomial.eval w h ≠ 0) (hy : w634623 P w y = 0) :
    w634623 (Polynomial.derivative P) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := sep
  have key := congrArg (fun R => w634623 R w y) huv
  simp only [w634623, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C] at key hy ⊢
  rw [hy, mul_zero, zero_add] at key
  intro h0
  rw [h0, mul_zero] at key
  exact hw key.symm

theorem w986484 : w223608 := by
  intro w819175 w929742 g m d e _ _ _ U Q w579066 q0 w050337
  classical
  obtain ⟨hh, w976298, w432456⟩ := w050337
  have w197245 : ∀ j, w634623 (Polynomial.derivative (Q.P j)) w579066 (Sum.elim (U.x q0.1) q0.2 j) ≠ 0 :=
    fun j => w190368 _ _ (Q.sep j) w579066 _ hh (w432456 j)
  choose y w837999 w358833 _ w162091 using fun j => w819175 d (Q.P j) w579066 _ (w432456 j) (w197245 j)
  obtain ⟨f, hf⟩ := U.w729444 q0.1 w976298
  have w702157 : AnalyticAt ℂ U.x q0.1 := U.w464246 q0.1 w976298
  have w807814 : AnalyticAt ℂ (fun v (p : w612121 g) => U.x v (f p)) q0.1 :=
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp w702157 (f p)
  obtain ⟨ψ, w136307, hψφ, -⟩ := w929742 (w612121 g) (fun v p => U.x v (f p)) q0.1 w807814 hf
  have w660186 : (fun w (p : w612121 g) => y (Sum.inl (f p)) w) w579066 = fun p => U.x q0.1 (f p) := by
    funext p
    exact w358833 (Sum.inl (f p))
  refine ⟨fun w => (ψ (fun p => y (Sum.inl (f p)) w), fun k => y (Sum.inr k) w), ?_, ?_, ?_⟩
  · refine AnalyticAt.prod (w136307.comp_of_eq (analyticAt_pi_iff.mpr fun p => w837999 _) w660186) ?_
    exact analyticAt_pi_iff.mpr fun k => w837999 _
  · refine Prod.ext ?_ (funext fun k => w358833 (Sum.inr k))
    show ψ ((fun w (p : w612121 g) => y (Sum.inl (f p)) w) w579066) = q0.1
    rw [w660186]
    exact hψφ.self_of_nhds
  · have hcont : ∀ j, ContinuousAt
        (fun p : (d → ℂ) × v996760 g e => (p.1, Sum.elim (U.x p.2.1) p.2.2 j)) (w579066, q0) := by
      intro j
      refine continuousAt_fst.prodMk ?_
      cases j with
      | inl i =>
        exact ((analyticAt_pi_iff.mp w702157 i).continuousAt).comp (x := (w579066, q0))
          (f := fun p : (d → ℂ) × v996760 g e => p.2.1) continuous_snd.fst.continuousAt
      | inr k =>
        exact ((continuous_apply k).comp continuous_snd.snd).continuousAt
    have hroots := Filter.eventually_all.2 fun j => Filter.Tendsto.eventually (hcont j) (w162091 j)
    have w266882 := Filter.Tendsto.eventually (continuous_snd.fst.tendsto (w579066, q0)) hψφ
    filter_upwards [hroots, w266882] with p hp w000421 hs
    have key : ∀ j, Sum.elim (U.x p.2.1) p.2.2 j = y j p.1 := fun j => hp j (hs.2.2 j)
    refine Prod.ext ?_ (funext fun k => key (Sum.inr k))
    calc p.2.1 = ψ (fun q => U.x p.2.1 (f q)) := w000421.symm
      _ = ψ (fun q => y (Sum.inl (f q)) p.1) := by
        congr 1
        funext q
        exact key (Sum.inl (f q))

end w581521.v783488
