import P.M40586
import P.M32277
set_option autoImplicit false

namespace w675311.w776185
open Filter Topology Set MvPolynomial w341306 w468464
open scoped ContDiff

theorem w409312 : w170231 := by
  intro n N k d a b J _ U G hf s hs x hx
  obtain ⟨ι, κ, m768693, ev⟩ := hf.smooth s hs x hx
  have hN : N - (n + 1) + (n + 1) = N := by
    obtain ⟨e, γ, -, h⟩ := hf.canonical
    obtain ⟨w, -, li, -⟩ := (h s hs).2 ℂ (RingHom.id ℂ) x hx.1 fun f m =>
      (Ideal.span_le (I := RingHom.ker (eval x))).2 (by rintro _ ⟨j, rfl⟩; exact hx.2 j) m
    have := li.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨l, L, T, lx, hT⟩ := v957874 hN (Matrix.of fun i j => eval x (pderiv j (G s (ι i)))) κ
    (by rw [v015178, RingHom.map_det] at m768693; exact m768693) hx.1 (funext fun i => v363833 (hf.form s hs _) (hx.2 _))
  let g : E N × E k → E (N - (n + 1)) × ℂ × E n := fun q => (fun i => eval q.1 (G q.2 (ι i)), w087324 l q.1, L q.1)
  let f : E N × E k → E N × E k := fun q => (T.symm (g q), q.2)
  have w412269 : ∀ q : E N × E k, q.2 ∈ U → AnalyticAt ℂ g q := fun q m =>
    (analyticAt_pi_iff.2 fun i => w464246 hf.isOpen (hf.holo _) (fun y h => hf.form y h _) q m).prod
      ((((w087324 l).analyticAt _).comp analyticAt_fst).prod ((L.analyticAt _).comp analyticAt_fst))
  have w975834 : ∀ q : E N × E k, q.2 ∈ U → AnalyticAt ℂ f q := fun q m =>
    ((T.symm.toContinuousLinearMap.analyticAt _).comp (w412269 q m)).prod analyticAt_snd
  have w309973 : ∀ q : E N × E k, q.2 ∈ U → ∀ w, fderiv ℂ f q (w, 0) = (T.symm (fun i => w327731 (G q.2) q.1 w (ι i), w530770 l w, L w), 0) := by
    intro q m w
    have h1 := HasFDerivAt.comp (f := fun z => (z, q.2)) q.1 (w975834 q m).differentiableAt.hasFDerivAt (hasFDerivAt_prodMk_left q.1 q.2)
    have h2 := (T.symm.hasFDerivAt.comp q.1 ((hasFDerivAt_pi.2 fun i => (v449007 (G q.2 (ι i)) q.1).1.hasFDerivAt).prodMk
      ((w087324 l).hasFDerivAt.prodMk L.hasFDerivAt))).prodMk (hasFDerivAt_const q.2 q.1)
    refine (DFunLike.congr_fun (h1.unique h2) w).trans (Prod.ext (congrArg T.symm (Prod.ext (funext fun i => ?_) rfl)) rfl)
    exact (v449007 _ _).2 w
  have w094317 : ∀ᶠ q : E N × E k in 𝓝 (x, s), q.2 ∈ U := (continuous_snd.tendsto _).eventually (hf.isOpen.mem_nhds hs)
  obtain ⟨w842588, e, w160708, w410163, w942729⟩ := w854356.v308409 (𝕜 := ℂ) (m := ω) le_top (f := f) (x := (x, s)) (w094317.mono fun q m => (w975834 q m).contDiffAt) (by
    refine (injective_iff_map_eq_zero _).2 fun ⟨w, v⟩ z => ?_
    have h1 := (hasFDerivAt_snd.comp (x, s) (w975834 (x, s) hs).differentiableAt.hasFDerivAt).unique hasFDerivAt_snd
    obtain rfl : v = 0 := (DFunLike.congr_fun h1 (w, v)).symm.trans (congrArg Prod.snd z)
    rw [w309973 _ hs] at z
    have : w = 0 := T.map_eq_zero_iff.1 ((hT w).trans (T.symm.map_eq_zero_iff.1 (congrArg Prod.fst z)))
    rw [this]; rfl)
  obtain ⟨W, w848696, w807116, w487940, w968591, w958869, sub⟩ := mem_nhds_prod_iff'.1 (Eventually.and (e.open_source.mem_nhds w410163)
    (w094317.and (w842588.and ((continuous_swap.tendsto (x, s)).eventually ev))))
  let j : E n × E k → E N × E k := fun q => (T.symm (0, 1, q.1), q.2)
  have w934057 : ∀ q, AnalyticAt ℂ j q := fun q => ((T.symm.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_const.prod (analyticAt_const.prod analyticAt_fst))).prod analyticAt_snd
  have w825404 : ∀ t z, z ∈ v439092 (G t) → w530770 l z = 1 → f (z, t) = j (L z, t) := fun t z m h =>
    Prod.ext (congrArg T.symm (Prod.ext (funext fun i => m.2 _) (Prod.ext h rfl))) rfl
  have w210497 : Tendsto j (𝓝 (L x, s)) (𝓝 (f (x, s))) := w825404 s x hx lx ▸ (w934057 _).continuousAt.tendsto
  have w684822 : Tendsto e.symm (𝓝 (f (x, s))) (𝓝 (x, s)) := w160708 ▸ e.tendsto_symm w410163
  obtain ⟨D, O, w647082, w401937, w600702, w076646, sub'⟩ := mem_nhds_prod_iff'.1 (w210497.eventually (w942729.and (Eventually.and
    (e.open_target.mem_nhds (w160708 ▸ e.map_source w410163)) (w684822.eventually ((w807116.prod w968591).mem_nhds (mk_mem_prod w487940 w958869))))))
  let P : E n × E k → E N := fun q => (e.symm (j q)).1
  have w656684 : AnalyticOnNhd ℂ P (D ×ˢ O) := fun q m => analyticAt_fst.comp ((sub' m).1.analyticAt.comp (w934057 q))
  have w456038 : ∀ y ∈ D, ∀ t ∈ O, (P (y, t), t) ∈ W ×ˢ w848696 ∧ P (y, t) ∈ v439092 (G t) ∧ w530770 l (P (y, t)) = 1 ∧ L (P (y, t)) = y := by
    intro y my t mt
    obtain ⟨-, h1, h2⟩ := sub' (mk_mem_prod my mt)
    have r := e.right_inv h1
    rw [w160708] at r
    have w575353 := congrArg Prod.snd r
    have r2 : e.symm (j (y, t)) = (P (y, t), t) := Prod.ext rfl w575353
    rw [r2] at r
    have r1 : g (P (y, t), t) = (0, 1, y) := T.symm.injective (congrArg Prod.fst r)
    have h3 : (P (y, t), t) ∈ W ×ˢ w848696 := r2 ▸ h2
    have l1 : w530770 l (P (y, t)) = 1 := congrArg (·.2.1) r1
    refine ⟨h3, ⟨fun z => ?_, (sub h3).2.2.2 (congrFun (congrArg Prod.fst r1))⟩, l1, congrArg (·.2.2) r1⟩
    rw [z, w530770, dotProduct_zero] at l1
    exact zero_ne_one l1
  have w182991 : ∀ t ∈ O, t ∈ w848696 := fun t m => (w456038 _ w401937 t m).1.2
  refine ⟨W ∩ L ⁻¹' D, D, O, l, L, P, ⟨⟨w807116.inter (w647082.preimage L.continuous), w647082, w600702⟩, w656684, fun y my t mt => ?_,
    fun t mt z m h => ⟨m.2.2, ?_⟩⟩, ⟨w487940, w401937⟩, w076646, fun t m => (sub (mk_mem_prod w487940 (w182991 t m))).2.1, lx⟩
  · obtain ⟨h0, h1, h2, h3⟩ := w456038 y my t mt
    refine ⟨⟨h1, h0.1, by rw [mem_preimage, h3]; exact my⟩, h2, h3, fun w => ?_⟩
    have w410407 : t ∈ U := (sub h0).2.1
    have dp : DifferentiableAt ℂ (fun y' => P (y', t)) y :=
      DifferentiableAt.comp (g := P) (f := fun y' => (y', t)) y (w656684 _ (mk_mem_prod my mt)).differentiableAt (by fun_prop)
    have nb : ∀ᶠ y' in 𝓝 y, y' ∈ D := w647082.mem_nhds my
    set A := fderiv ℂ (fun y' => P (y', t)) y
    have a1 : ∀ u, w087324 l (A u) = 0 := fun u => DFunLike.congr_fun (((w087324 l).hasFDerivAt.comp y dp.hasFDerivAt).unique
      ((hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq (nb.mono fun y' m => (w456038 y' m t mt).2.2.1))) u
    have a2 : ∀ u, L (A u) = u := fun u => DFunLike.congr_fun ((L.hasFDerivAt.comp y dp.hasFDerivAt).unique
      ((hasFDerivAt_id y).congr_of_eventuallyEq (nb.mono fun y' m => (w456038 y' m t mt).2.2.2))) u
    have a3 : ∀ (c : ℂ) u i, fderiv ℂ (fun z : E N => eval z (G t i)) (P (y, t)) (c • P (y, t) + A u) = 0 := fun c u i => by
      have z : fderiv ℂ (fun z : E N => eval z (G t i)) (P (y, t)) (A u) = 0 := DFunLike.congr_fun
        ((HasFDerivAt.comp (f := fun y' => P (y', t)) y (v449007 (G t i) _).1.hasFDerivAt dp.hasFDerivAt).unique
          ((hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq (nb.mono fun y' m => (w456038 y' m t mt).2.1.2 i))) u
      rw [map_add, map_smul, z, (v449007 _ _).2, v363833 (hf.form t w410407 i) (h1.2 i), smul_zero, add_zero]
    refine ⟨fun z => ⟨w530770 l w, L w - w530770 l w • y, sub_eq_zero.1 ?_⟩, ?_⟩
    · refine congrArg Prod.fst ((injective_iff_map_eq_zero _).1 (sub h0).2.2.1 (_, 0) ?_)
      rw [w309973 _ w410407]
      refine Prod.ext (T.symm.map_eq_zero_iff.2 (Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_))) rfl
      · refine ((v449007 _ _).2 _).symm.trans ?_
        rw [map_sub, a3, (v449007 _ _).2, sub_zero]
        exact congrFun z _
      · change w087324 l _ = 0
        rw [map_sub, map_add, map_smul, a1, show w087324 l (P (y, t)) = 1 from h2, smul_eq_mul, mul_one, add_zero]
        exact sub_self _
      · change L _ = 0
        rw [map_sub, map_add, map_smul, a2, h3]
        abel
    · rintro ⟨c, u, rfl⟩
      exact funext fun i => ((v449007 _ _).2 _).symm.trans (a3 c u i)
  · have := e.left_inv (sub (mk_mem_prod m.2.1 (w182991 t mt))).1
    rw [w160708, w825404 t z m.1 h] at this
    exact congrArg Prod.fst this

end w675311.w776185
