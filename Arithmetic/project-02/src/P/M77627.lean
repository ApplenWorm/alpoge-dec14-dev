import P.M91589

open Set Topology Filter Metric

namespace w439130.w705092.v746865
open w772194 (v506607)

private lemma w770124 {X : Type} [TopologicalSpace X] {n : ℕ} {Ω Ω' : Set X} {p : X → v506607 n}
    {Δ : MvPolynomial (Fin n) ℂ} (h : Ω ⊆ Ω') {O : Set (v506607 n)} {σ : v506607 n → X}
    (hs : w166840.w166675 ⟨Ω, p, Δ⟩ O σ) : w166840.w166675 ⟨Ω', p, Δ⟩ O σ :=
  ⟨hs.1, hs.2.1, fun ζ hζ => ⟨h (hs.2.2 ζ hζ).1, (hs.2.2 ζ hζ).2⟩⟩

private lemma w896263 {X : Type} [TopologicalSpace X] {n : ℕ} {Ω Ω' : Set X} {p : X → v506607 n}
    {Δ : MvPolynomial (Fin n) ℂ} (h : Ω ⊆ Ω') {f : X → ℂ} (hf : w166840.w418478 ⟨Ω', p, Δ⟩ f) :
    w166840.w418478 ⟨Ω, p, Δ⟩ f := by
  obtain ⟨w499379, a, C, hC⟩ := hf
  exact ⟨fun O σ hs => w499379 O σ (w770124 h hs), a, C, fun x hx => hC x (h hx)⟩

private lemma w015851 (w793227 : w742713) {X : Type} [TopologicalSpace X] {n : ℕ}
    (p : X → v506607 n) (Δ : MvPolynomial (Fin n) ℂ) (hU : w166840.w169128 ⟨univ, p, Δ⟩) (x : X) :
    IsOpen (connectedComponent x) := by
  have hL := w793227 n X ⟨univ, p, Δ⟩ hU
  have hp : Continuous p := continuousOn_univ.mp hL.1
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [connectedComponent_eq hy]
  have hΔ : MvPolynomial.eval (p y) Δ ≠ 0 := hU.2.1 y (mem_univ y)
  have hopen : IsOpen {ζ : v506607 n | MvPolynomial.eval ζ Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (p y) hΔ
  obtain ⟨σ, hσ, hbij⟩ := hL.2.2.1 (ball (p y) r) isOpen_ball (convex_ball _ _) hball
  obtain ⟨i, -, hi⟩ := (hbij (p y) (mem_ball_self hr)).surjOn ⟨mem_univ y, rfl⟩
  have hconn : IsPreconnected (σ i '' ball (p y) r) :=
    (convex_ball _ r).isPreconnected.image _ (hσ i).2.1
  have hsub : σ i '' ball (p y) r ⊆ connectedComponent y :=
    hconn.subset_connectedComponent ⟨p y, mem_ball_self hr, hi⟩
  have w752278 := hL.2.2.2.1 (ball (p y) r) (σ i) (hσ i) (p y) (mem_ball_self hr)
  simp only [hi, nhdsWithin_univ] at w752278
  filter_upwards [w752278, hp.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))]
    with z hz hzb
  exact hsub ⟨p z, hzb, hz⟩

theorem w472956 : w076575 := by
  intro w727006 w023119 w215978 w424194 w661189 w414135 w014071 k K ι _ _ _ _ _ n ξ D u hM hξ hD
  obtain ⟨t, Δ, Z, w512847, hu⟩ := w023119 k K ι n ξ u hM hξ
  obtain ⟨-, -, hΔ, w107972, -⟩ := w215978 k K n ξ t Δ Z w512847
  obtain ⟨w660042, ⟨x⟩, w245098⟩ := w424194 k K n ξ t Δ Z w512847
  have w197245 := w661189 k K n ξ t Δ Z w512847 D hD
  have w700477 := w414135 k K n ξ t Δ Z w512847
  have w262368 := w014071 k K n ξ t Δ Z w512847
  have hL := w727006.w793227 n _ _ w660042
  have hclosed := isClosed_connectedComponent (x := x)
  have hopen := w015851 w727006.w793227 _ _ w660042 x
  have hsub : connectedComponentIn univ x ⊆ univ := subset_univ _
  refine ⟨w894713 ξ t Δ, w571285 ξ t Δ (connectedComponentIn univ x), ⟨?_, hL.2.2.2.2.2.2.2 x (mem_univ x), ?_,
    rfl, fun s hs => w896263 hsub (w245098 s hs), fun s hs j => ⟨(w197245 s hs j).1, fun O τ hτ =>
      (w197245 s hs j).2 O τ (w770124 hsub hτ)⟩, w700477, w262368 _ ?_⟩, fun i => ?_⟩
  · exact Subalgebra.fg_def.mpr ⟨_, ((finite_range ξ).insert _).insert _, rfl⟩
  · rw [connectedComponentIn_univ]
    exact ⟨hclosed, hopen⟩
  · rw [connectedComponentIn_univ]
    exact ⟨hclosed, hopen⟩
  · obtain ⟨S, hS⟩ := hu i
    have hinv : (MvPolynomial.aeval ξ Δ)⁻¹ ∈ w894713 ξ t Δ :=
      Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))
    have hmem := mul_mem hinv (w107972 S).1
    rwa [hS, inv_mul_cancel_left₀ hΔ] at hmem

end w439130.w705092.v746865
