import P.M63722
import P.M20405
import P.M06607

set_option autoImplicit false
noncomputable section
namespace w581521.Z.A
open MvPolynomial hiding funext
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul map_sub
open Topology
open w810138.F (w340002 w071643)
variable {κ σ : Type} {η y : κ → ℂ} {P : Ideal (MvPolynomial κ ℂ)} {a h : MvPolynomial κ ℂ}

open w810138.w468798 (w634623)
theorem w427868 {s : ℕ} {f g : w779472 s → ℂ} {w : w779472 s} (a : AnalyticAt ℂ f w) (b : AnalyticAt ℂ g w)
    (h : ∀ᶠ x in 𝓝 w, f x * g x = 0) : (∀ᶠ x in 𝓝 w, f x = 0) ∨ ∀ᶠ x in 𝓝 w, g x = 0 := by
  obtain ⟨r, w575353, hr⟩ := Metric.eventually_nhds_iff_ball.1 (a.eventually_analyticAt.and
    (b.eventually_analyticAt.and h.eventually_nhds))
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨p, p1, p2⟩ := ((not_eventually.1 n).and_eventually (Metric.ball_mem_nhds w w575353)).exists
  exact mem_of_superset (Metric.ball_mem_nhds w w575353) fun x c => AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun x e => (hr x e).2.1) (convex_ball w r).isPreconnected p2 ((((hr p p2).1.continuousAt.eventually_ne p1).and
      (hr p p2).2.2).mono fun x e => (mul_eq_zero.1 e.2).resolve_left e.1) c
theorem w606434 (Q : Polynomial (MvPolynomial σ ℚ)) (I : σ → κ) (j : κ) : ∃ G : MvPolynomial κ ℚ, ∀ z : κ → ℂ,
    aeval z G = w634623 (Q.map (map (algebraMap ℚ ℂ))) (z ∘ I) (z j) :=
  ⟨Q.eval₂ (rename I : _ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom (X j), fun z => by
    rw [w634623, Polynomial.map_map, Polynomial.eval_map]
    refine (Polynomial.hom_eval₂ Q _ (aeval z : _ →ₐ[ℚ] ℂ).toRingHom _).trans ?_
    congr 1
    · exact RingHom.ext fun G => show aeval z (rename I G) = eval (z ∘ I) (map (algebraMap ℚ ℂ) G) by
        rw [aeval_rename, eval_map, aeval_def]
    · exact aeval_X _ _⟩
theorem w688065 {x : σ → ℂ} (i : AlgebraicIndependent ℚ x) {t : ℂ} (h : IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) t) :
    ∃ Q : Polynomial (MvPolynomial σ ℚ), w634623 (Q.map (map (algebraMap ℚ ℂ))) x t = 0 ∧
      w634623 (Q.derivative.map (map (algebraMap ℚ ℂ))) x t ≠ 0 := by
  by_contra! w
  obtain ⟨p, p0, p1⟩ := h
  obtain ⟨p, rfl⟩ := Polynomial.map_surjective i.aevalEquiv.toRingEquiv.toRingHom i.aevalEquiv.surjective p
  have e : (p.map (map (algebraMap ℚ ℂ))).map (eval x) = (p.map i.aevalEquiv.toRingEquiv.toRingHom).map (algebraMap _ ℂ) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Polynomial.map · p) (RingHom.ext fun G => eval_map _ _ _)
  have k : ∀ m, w634623 ((Polynomial.derivative^[m] p).map (map (algebraMap ℚ ℂ))) x t = 0 := fun m => by
    induction m with
    | zero => exact (congrArg (Polynomial.eval t) e).trans ((Polynomial.eval_map_algebraMap _ _).trans p1)
    | succ m ih => rw [Function.iterate_succ_apply']; exact w _ ih
  refine lt_irrefl _ (Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative (t := t)
    (e.trans_ne ((Polynomial.map_ne_zero_iff Subtype.val_injective).2 p0)) fun m _ => ?_)
  rw [Polynomial.iterate_derivative_map, Polynomial.iterate_derivative_map]
  exact k m
theorem v762676 : w283504 := fun s κ _ η I ⟨i, alg⟩ => by
  have hP := w524831 η
  choose Q q0 w087246 using fun j => w688065 i (alg j)
  choose G hG using fun j => w606434 (Q j) I j
  choose G' hG' using fun j => w606434 (Q j).derivative I j
  refine ⟨∏ j, map (algebraMap ℚ ℂ) (G' j), by
    rw [_root_.map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => ((eval_map _ _ _).trans (hG' j η)).trans_ne (w087246 j), fun y hy h => ?_⟩
  have on : ∀ z ∈ w249891 η, ∀ j, w634623 ((Q j).map (map (algebraMap ℚ ℂ))) (z ∘ I) (z j) = 0 := fun z u j =>
    (hG j z).symm.trans ((eval_map _ _ _).symm.trans (u _ (w589352 ((hG j η).trans (q0 j)))))
  rw [_root_.map_prod] at h
  choose b w747348 _ w462446 w810668 using fun j => w810138.w468798.w204557 _ _ _ _ (on y hy j) (by
    rw [Polynomial.derivative_map, ← hG']
    exact (eval_map _ _ _).symm.trans_ne (Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ j)))
  have w130284 : Continuous fun z : κ → ℂ => z ∘ I := continuous_pi fun c => continuous_apply (I c)
  have u : ∀ᶠ x in 𝓝 y, x ∈ w249891 η → x = fun j => b j (x ∘ I) := (eventually_all.2 fun j =>
    ((w130284.prodMk (continuous_apply j)).tendsto y).eventually (w810668 j)).mono fun z e c => funext fun j => e j (on z c j)
  have v : ∀ᶠ w in 𝓝 (y ∘ I), (fun j => b j w) ∘ I = w := (eventually_all.2 fun c =>
    ((continuous_id.prodMk (continuous_apply c)).tendsto (y ∘ I)).eventually (w810668 (I c))).mono fun w e =>
      funext fun c => (e c (by
        obtain ⟨H, k⟩ := w606434 (Q (I c)) id c
        exact (k w).symm.trans (by rw [i.eq_zero_of_aeval_eq_zero H ((k _).trans (q0 _)), map_zero]))).symm
  have w464246 : ∀ H : MvPolynomial κ ℂ, AnalyticAt ℂ (fun w => eval (fun j => b j w) H) (y ∘ I) := fun H =>
    AnalyticAt.aeval_mvPolynomial (f := fun w j => b j w) w747348 H
  obtain ⟨𝔮, m⟩ : ∃ 𝔮 : Ideal (MvPolynomial κ ℂ), ∀ H, H ∈ 𝔮 ↔ ∀ᶠ w in 𝓝 (y ∘ I), eval (fun j => b j w) H = 0 :=
    ⟨RingHom.ker ((Germ.coeRingHom (𝓝 (y ∘ I))).comp (RingHom.pi fun w => eval fun j => b j w)), fun _ => Germ.coe_eq⟩
  have pr : 𝔮.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun e => ((m 1).1 e).exists.elim fun _ c =>
    one_ne_zero ((map_one _).symm.trans c), fun {f g} e =>
      (w427868 (w464246 f) (w464246 g) (by simpa only [map_mul] using (m _).1 e)).imp (m f).2 (m g).2⟩
  have z : ∀ᶠ w in 𝓝 (y ∘ I), (fun j => b j w) ∈ zeroLocus ℂ 𝔮 := by
    obtain ⟨T, rfl⟩ : ∃ T : Finset (MvPolynomial κ ℂ), Ideal.span (T : Set (MvPolynomial κ ℂ)) = 𝔮 :=
      IsNoetherian.noetherian 𝔮
    rw [zeroLocus_span]
    exact (eventually_all_finset T).2 fun H c => (m H).1 (Ideal.subset_span c)
  have z' : ∀ᶠ x in 𝓝 y, x ∈ w249891 η → x ∈ zeroLocus ℂ 𝔮 := (u.and ((w130284.tendsto y).eventually z)).mono fun x e c => by
    rw [e.1 c]; exact e.2
  have le : w071643 w340002 η ≤ 𝔮 := fun f c => by_contra fun n => by
    obtain ⟨R, w669257, hR⟩ := (w810138.w468798.R.w532976 κ s 𝔮 I pr (fun R e => MvPolynomial.funext (congrFun
      (AnalyticOnNhd.eq_of_eventuallyEq (.eval_mvPolynomial R) (.eval_mvPolynomial 0) ((z.and v).mono fun w c =>
        ((congrArg (eval · R) c.2).symm.trans (e _ c.1)).trans (map_zero _).symm)))) fun j =>
      ⟨_, fun e => w087246 j (by rw [← Polynomial.derivative_map, e]; simp [w634623]), fun x c => (hG j x).symm.trans
        ((eval_map _ _ _).symm.trans (c _ ((m _).2 ((v.and (w462446 j)).mono fun w d =>
          (eval_map _ _ _).trans ((hG j _).trans (by rw [d.1]; exact d.2))))))⟩).1 f n
    exact w669257 (((w810138.F.w386771 κ w340002 η).2.2 s I).2 i.algebraicClosure R
      (w696245 hP hy (z'.mono fun x e d => (eval_rename _ _ _).trans (hR x (e d) (d f c)))))
  exact ⟨fun w j => b j w, ⟨analyticAt_pi_iff.2 w747348, (z.and v).mono fun w e => ⟨zeroLocus_anti_mono le e.1, e.2⟩⟩, u,
    fun H c => w696245 hP hy (z'.mono fun x e d => e d H ((m H).2 c))⟩

end w581521.Z.A
