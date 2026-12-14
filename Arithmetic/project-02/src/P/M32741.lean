import P.M66415

noncomputable section

open Filter Topology

namespace w439130.w705092.Core.w178262.v786339

variable {X : Type} [TopologicalSpace X] {n : ℕ}

theorem w479617 (hS : w742713) {U : w166840 X n} (hU : U.w169128) {x : X}
    (hx : x ∈ U.Ω) : connectedComponentIn U.Ω x ∈ 𝓝[U.Ω] x := by
  have hSU := hS n X U hU
  have hΔ : MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1 x hx
  have hopen : IsOpen {ξ : w772194.v506607 n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (U.p x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := hSU.2.2.1 (Metric.ball (U.p x) ε) Metric.isOpen_ball (convex_ball _ _)
    (fun ξ hξ => hball hξ)
  have hxf : x ∈ U.v288850 (U.p x) := ⟨hx, rfl⟩
  obtain ⟨i, -, hi⟩ := (hbij (U.p x) (Metric.mem_ball_self hε)).surjOn hxf
  have hloc := hSU.2.2.2.1 _ (σ i) (hσ i) (U.p x) (Metric.mem_ball_self hε)
  simp only at hi
  rw [hi] at hloc
  have hpx : ∀ᶠ y in 𝓝[U.Ω] x, U.p y ∈ Metric.ball (U.p x) ε :=
    (hSU.1 x hx).tendsto.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  have hconn : IsPreconnected (σ i '' Metric.ball (U.p x) ε) :=
    (convex_ball (U.p x) ε).isPreconnected.image _ (hσ i).2.1
  have hsub : σ i '' Metric.ball (U.p x) ε ⊆ connectedComponentIn U.Ω x :=
    hconn.subset_connectedComponentIn ⟨U.p x, Metric.mem_ball_self hε, hi⟩
      (by rintro _ ⟨ξ, hξ, rfl⟩; exact ((hσ i).2.2 ξ hξ).1)
  filter_upwards [hloc, hpx] with y hy hyb
  exact hsub ⟨U.p y, hyb, hy⟩

theorem w714209 (hS : w742713) {U : w166840 X (n + 1)} (hU : U.w169128) {c μ : ℕ} {x : X} (hx : x ∈ U.Ω)
    (h : U.w090445 c x μ) : (U.comp x).w090445 c x μ := by
  set K := connectedComponentIn U.Ω x
  have w099806 : K ⊆ U.Ω := connectedComponentIn_subset _ _
  have hK : K ∈ 𝓝[U.Ω] x := w479617 hS hU hx
  obtain ⟨c', hc'⟩ := h
  refine ⟨c', fun l => ?_⟩
  obtain ⟨F, hF, hind⟩ := hc' l
  refine ⟨fun i => K.indicator (F i), fun i => ?_, fun a ha => hind a ?_⟩
  · obtain ⟨w938110, -, C, hC⟩ := hF i
    refine ⟨fun O σ hσ => ?_, fun y hy => Set.indicator_of_notMem hy _, C, fun y hy => ?_⟩
    · have w372342 : U.w166675 O σ := ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨w099806 (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩
      refine (w938110 O σ w372342).congr fun ξ hξ => ?_
      simp only [Function.comp_apply]
      exact Set.indicator_of_mem (hσ.2.2 ξ hξ).1 _
    · have w275887 : y ∈ K := hy
      show ‖K.indicator (F i) y‖ ^ 2 ≤ C * Real.exp (((l * c + c' : ℕ) : ℝ) * U.α y)
      rw [Set.indicator_of_mem w275887]
      exact hC y (w099806 w275887)
  · obtain ⟨C, hC⟩ := ha
    refine ⟨C, ?_⟩
    filter_upwards [nhdsWithin_le_of_mem hK hC, hK] with z hz w769612
    have heq : (∑ i, a i • fun y => K.indicator (F i) y) z = (∑ i, a i • F i) z := by
      simp only [Finset.sum_apply, Pi.smul_apply, Set.indicator_of_mem w769612]
    rw [← heq]
    exact hz

end w439130.w705092.Core.w178262.v786339
