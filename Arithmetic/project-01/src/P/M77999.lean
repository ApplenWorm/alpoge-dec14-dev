import P.M39739
import P.M83094

open MvPolynomial MeasureTheory Filter Topology Matrix

namespace w675311.w776185
open w387822

theorem w813776 : w248145 → w334738 fun _ J _ _ _ D => w056596.v479243 J D.ϑ D.ν := fun o σ J J' _ _ D ok p U G G' P w321856 y hy s hs => by
  obtain ⟨pj, -, w504903⟩ := ok (G' y) (o.w803503 _ _ _ _ _ _ J' U G' w321856.top y hy)
  have pa := w321856.patch y hy
  obtain ⟨w504903, mp, pf⟩ := w504903 (G y) (P y) pa
  obtain ⟨e, γ, -, cn⟩ := w321856.base.canonical
  rw [(o.w276141 σ J J' D ok p U G G' P w321856 y hy).2]
  refine int o.w400965 (D.K (G' y)).w907786 (g := fun x => (∑ i, D.γ (G' y) (P y) i x).det.re) (Real.sqrt_nonneg _) (by positivity) (fun _ => sq_nonneg _) ?_ fun x => ?_
  · have := (o.w624980 _ _ (fun x => ∑ i, D.γ (G' y) (P y) i x) fun x => ⟨_, (D.Z (G' y)).w499379 x, mem_chart_source _ x,
      v046139 o.tow042025.tow240972.tov426013.tow623878.tov285448.tow056416 fun i =>
        let ⟨q, hq⟩ := ((pf i).1 x).2 _ ((D.Z (G' y)).w499379 x) (mem_chart_source _ x); ⟨_, ((pf i).2 _ q x hq).2⟩⟩).comp (Continuous.prodMk_right 0)
    simpa [Function.comp_def] using this
  have hc := (D.Z (G' y)).w499379 x
  obtain ⟨r1, r2⟩ := w528749 o.D1 _ x
  obtain ⟨q, w837989⟩ := (pj.w499379 _).1 hc x (mem_chart_source _ x)
  generalize chartAt (E (σ.r * σ.n)) x = c at hc r1 r2 w837989
  have on : ∀ᶠ z in 𝓝 (c x), w662836 (gen (G' y)) (RingHom.id ℂ) (q z) := w837989.2.mono fun z hz => (o.w453604 _ _ (G' y) _).1.2 hz.2.1
  have w464246 := w837989.2.self_of_nhds.1.1
  obtain ⟨β, hβ⟩ := (pa.w715738 ℂ _ _ on.self_of_nhds).1
  obtain ⟨a1, a2⟩ := (o.w970999 σ J J' (G y) (G' y) (P y) _ _ pa pj).2.2 q (c x) β w464246 hβ
  have ev : ∀ i, ∀ᶠ z in 𝓝 (c x), w662836 (gen (G y)) (RingHom.id ℂ) ((P y).v749107 (RingHom.id ℂ) β (q z) i) ∧ (P y).v749107 (RingHom.id ℂ) β (q z) i (σ.l β i) = 1 := fun i => by
    obtain ⟨A, b, -⟩ := w107538 w464246.differentiableAt ((P y).h β)
    filter_upwards [on, b.continuousAt.eventually_ne hβ] with z a b
    refine ⟨((pa.w715738 ℂ _ _ a).2 β b).1 i, ?_⟩
    rw [w689945.v749107, ((pa.hom β).2.2 i).1]
    exact div_self b
  choose T T1 w074002 using fun i => v658004 (cn y hy) (ev i).self_of_nhds.1
  have eg : ∀ i, D.γ (G' y) (P y) i x = v208596 (fun z => (P y).v749107 (RingHom.id ℂ) β (q z) i) (c x) := fun i => by
    have := ((pf i).2 _ _ _ (((o.w749787 σ J J' (G y) (G' y) (P y) _ _ pa pj 1 (by simp)).2 _ mp).2 c q x β i hc w837989 hβ)).1.self_of_nhds
    simpa only [r2, one_mulVec] using this
  rw [← r1 (D.Ω (G' y) (P y)), w504903.2 c q x β hc w837989 hβ, a2, Finset.sum_congr rfl fun i _ => eg i]
  refine o.w457163 _ _ _ (fun i => (P y).v749107 (RingHom.id ℂ) β (q (c x)) i) T (fun i => v078156 (fun z => (P y).v749107 (RingHom.id ℂ) β (q z) i) (c x)) (σ.l β) (σ.S β) _ s
    (fun i => ⟨T1 i, (w074002 i _).2 ?_, (ev i).self_of_nhds.2, fun a => (v833398 (a1 i).differentiableAt (ev i) a).imp_left (w074002 i _).2⟩)
    fun w hw => hs _ w837989.2.self_of_nhds.2.1 β hβ w fun i => ⟨fun a => (w074002 i _).1 ((hw i).1 a), (hw i).2⟩
  have l := o.w453604 _ _ (G y) ((P y).v749107 (RingHom.id ℂ) β (q (c x)) i)
  have m := l.1.1 (ev i).self_of_nhds.1
  exact (l.2.1 m _).2 (l.2.2.2.2 _ (w321856.base.form y hy) m).1

end w675311.w776185
