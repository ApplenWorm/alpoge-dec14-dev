import P.M39739
import P.M35196

set_option autoImplicit false

noncomputable section

open Filter Topology MvPolynomial w341306
open scoped ContDiff

namespace w675311.w776185

theorem w460627 : w042025 → w496235 → w281085 := by
  intro o pa σ J J' _ _ D hD p U G G' P hc s O Φ A c₀ c φ Q hO hm q hq
  have w269608 : ∀ q ∈ A, q.2 ∈ O := fun q hq => (hm.sub hq).2
  have aQ : ∀ q ∈ A, AnalyticAt ℂ Q (φ q, q.2) := fun q hq => (hm.eq ⟨q.2, w269608 q hq⟩ q.1 hq).2.2.2.1
  have w430135 : Q (φ q, q.2) ∈ v439092 (G' q.2) := (hm.eq ⟨q.2, w269608 q hq⟩ q.1 hq).2.2.2.2.1.self_of_nhds
  obtain ⟨β, hβ⟩ := ((hc.patch q.2 (hO (w269608 q hq))).w715738 ℂ (RingHom.id ℂ) _ ((o.w453604 _ _ (G' q.2) _).1.2 w430135)).1
  have w848444 : ∀ q ∈ A, ContDiffAt ℝ ∞ (fun q : E (σ.r * σ.n) × E p => (φ q, q.2)) q := fun q hq =>
    (hm.smooth.contDiffAt (hm.isOpen.mem_nhds hq)).prodMk contDiffAt_snd
  have w656684 : ∀ q ∈ A, AnalyticAt ℂ (fun z : E (σ.r * σ.n) × E p => (Q z, z.2)) (φ q, q.2) := fun q hq =>
    (aQ q hq).prod analyticAt_snd
  have w877789 : ∀ q ∈ A, AnalyticAt ℂ (fun z : E (σ.r * σ.n) × E p => eval (Q z) ((P z.2).h β)) (φ q, q.2) := fun q hq =>
    AnalyticAt.comp (f := fun z : E (σ.r * σ.n) × E p => (Q z, z.2)) (x := (φ q, q.2))
      (pa σ J J' p U G G' P hc q.2 (hO (w269608 q hq)) (Q (φ q, q.2)) β).1 (w656684 q hq)
  have ch : ContinuousOn (fun q : E (σ.r * σ.n) × E p => eval (Q (φ q, q.2)) ((P q.2).h β)) A := fun q hq =>
    (ContinuousAt.comp (f := fun q : E (σ.r * σ.n) × E p => (φ q, q.2)) (x := q) (w877789 q hq).continuousAt
      (w848444 q hq).continuousAt).continuousWithinAt
  let W : E (σ.r * σ.n) × E p → Fin σ.r × Fin σ.n → E σ.N' := fun z a => fderiv ℂ Q z (Pi.single (finProdFinEquiv a) 1, 0)
  let H : E (σ.r * σ.n) × E p → ℂ := fun z => (P z.2).v489398 (RingHom.id ℂ) β (Q z) (W z)
  have w841399 : ∀ q ∈ A, AnalyticAt ℂ W (φ q, q.2) := fun q hq => AnalyticAt.pi fun a =>
    ((ContinuousLinearMap.apply ℂ (E σ.N') ((Pi.single (finProdFinEquiv a) 1, 0) : E (σ.r * σ.n) × E p)).analyticAt _).comp
      (aQ q hq).fderiv
  have aH : ∀ q ∈ A, eval (Q (φ q, q.2)) ((P q.2).h β) ≠ 0 → AnalyticAt ℂ H (φ q, q.2) := fun q hq h0 =>
    AnalyticAt.comp (f := fun z : E (σ.r * σ.n) × E p => ((Q z, z.2), W z)) (x := (φ q, q.2))
      (((pa σ J J' p U G G' P hc q.2 (hO (w269608 q hq)) (Q (φ q, q.2)) β).2.2 h0).2 (W (φ q, q.2))) ((w656684 q hq).prod (w841399 q hq))
  refine ⟨A ∩ (fun q : E (σ.r * σ.n) × E p => eval (Q (φ q, q.2)) ((P q.2).h β)) ⁻¹' {0}ᶜ,
    ch.isOpen_inter_preimage hm.isOpen isOpen_compl_singleton, ⟨hq, hβ⟩, Set.inter_subset_left,
    fun q => H (φ q, q.2), fun q hq => ?_, fun q hq => ?_, fun t y hy => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ H (φ q, q.2) := ((aH q hq.1 hq.2).contDiffAt (n := ∞)).restrict_scalars ℝ
    exact (ContDiffAt.comp (f := fun q : E (σ.r * σ.n) × E p => (φ q, q.2)) q h1 (w848444 q hq.1)).contDiffWithinAt
  · exact DifferentiableAt.comp (f := fun t : E p => (φ (q.1, t), t)) q.2 (aH q hq.1 hq.2).differentiableAt
      ((hm.holo q hq.1).prodMk differentiableAt_id)
  · obtain ⟨e1, e2, -, w694113, -⟩ := hm.eq t y hy.1
    have top := ((hD (G' t) (o.w803503 _ _ _ _ _ _ J' U G' hc.top t (hO t.2))).2.2 (G t) (P t) (hc.patch t (hO t.2))).1.2
    have k : ∀ z, c t (Φ t (c₀.symm y)) = z → eval (Q (z, t)) ((P t).h β) ≠ 0 → w229792 (D.Ω (G' t) (P t)) (c t) z =
        (P t).v489398 (RingHom.id ℂ) β (Q (z, t)) (w676138 (fun y' => Q (y', t)) z) := by
      rintro _ rfl h0
      exact top (c t) (fun y' => Q (y', t)) _ β (hm.w499379 t) e2 h0
    refine (k _ e1 hy.2).trans ?_
    have w033666 : w676138 (fun y' => Q (y', t)) (φ (y, t)) = W (φ (y, t), t) := funext fun a => w928675.v477196 w694113 _
    rw [w033666]

end w675311.w776185
