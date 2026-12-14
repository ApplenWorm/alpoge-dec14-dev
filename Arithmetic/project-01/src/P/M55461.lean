import P.M39739
import P.M12078

open MvPolynomial MeasureTheory Filter Topology

namespace w675311.w776185
open w980207

theorem w036245 : w248145 → w334738 fun _ J _ _ _ D => w056596.v296260 J D.ϑ := fun o σ J J' _ _ D ok p U G G' P w321856 ne => by
  obtain ⟨Q, β, A, h1, h2⟩ := o.w027281 σ J J' p U G G' P w321856 ne
  refine ⟨fun i => w169351 p finProdFinEquiv ⁻¹' A i, fun i => Q i ∘ w169351 p finProdFinEquiv, β,
    fun i => ⟨(w169351 p finProdFinEquiv).continuous.measurable (h1 i).1, fun z hz => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨-, ⟨Ω, D, O, l, L, g, s, s'⟩, h⟩ := h1 i
    refine ⟨s (s' hz).2, (g.w464246 _ (s' hz)).comp ((w169351 p finProdFinEquiv).analyticAt z), (h _ hz).1, ?_, fun i' z' hz' t e e' => ?_⟩
    · filter_upwards [(w169351 p finProdFinEquiv).continuous.continuousAt.preimage_mem_nhds ((g.w187987.2.1.prod g.w187987.2.2).mem_nhds (s' hz))] with q hq
      exact (g.mem _ hq.1 _ hq.2).1.1
    · exact ((h _ hz).2 i' _ hz' t e e').imp_right fun a => w850597 _ a
  obtain ⟨pj, -, w504903⟩ := ok (G' y) (o.w803503 _ _ _ _ _ _ J' U G' w321856.top y hy)
  obtain ⟨w504903, -⟩ := w504903 (G y) (P y) (w321856.patch y hy)
  have w734432 : ∀ i, MeasurableSet {w | (w, y) ∈ A i} := fun i => measurable_prodMk_right (h1 i).1
  rw [(o.w276141 σ J J' D ok p U G G' P w321856 y hy).2]
  refine ((o.w969087 _ _ D.𝒢 _ (D.K (G' y)) _ w504903.1).2 (fun i => {x | ∃ w ∈ {w | (w, y) ∈ A i}, D.ε (G' y) x = w314679 (Q i (w, y))}) (fun i => {w | (w, y) ∈ A i})
    (fun i w => (P y).v489398 (RingHom.id ℂ) (β i) (Q i (w, y)) (w676138 (fun w => Q i (w, y)) w)) (fun x => ?_) fun i => ⟨w734432 i, fun ⟨x, w, hw, _⟩ => ?_⟩).trans
    (le_of_eq (tsum_congr fun i => ?_))
  · obtain ⟨z, hz, e⟩ : D.ε (G' y) x ∈ w314679 '' v439092 (G' y) := pj.lines.2 ▸ Set.mem_range_self x
    obtain ⟨i, w, a, m, rfl⟩ := h2 y hy z hz
    exact ⟨i, w, m, e.symm.trans ((o.w453604 _ _ (G' y) _).2.2.1 a (left_ne_zero_of_smul hz.1))⟩
  · obtain ⟨-, ⟨Ω, D', O, l, L, g, s, s'⟩, h⟩ := h1 i
    obtain ⟨c, c1, c2, w915672⟩ := w667821 o.w441309 g pj (B := {w | (w, y) ∈ A i}) (fun w hw => s' hw) ⟨w, hw⟩
    refine ⟨c, c1, c2, fun x hx => ?_⟩
    have hx := c2.le hx
    have t := w504903.2 c (fun w => Q i (w, y)) x (β i) c1 (w915672 x hx.1) (h (c x, y) hx.2).1
    exact t
  · obtain ⟨m, ⟨Ω, D', O, l, L, g, s, s'⟩, h⟩ := h1 i
    rw [w145584 finProdFinEquiv]
    refine setLIntegral_congr_fun (measurable_prodMk_left ((w169351 p finProdFinEquiv).continuous.measurable m)) fun z hz => ?_
    have e := funext (w369844 finProdFinEquiv (Q i) y z (g.w464246 _ (s' hz)).differentiableAt)
    exact congrArg (fun w => ‖(P y).v489398 (RingHom.id ℂ) (β i) (Q i (z ∘ finProdFinEquiv.symm, y)) w‖ₑ ^ 2) e.symm

end w675311.w776185
