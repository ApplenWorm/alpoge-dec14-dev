import P.M23703
import P.M57324

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w979447

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}

private theorem w251283 (sh : w742713) (hU : U.w712291) {f : Fin n → X → ℂ} {h g : X → ℂ}
    (hf : ∀ i, U.w750543 (f i)) (hh : U.w750543 h) (hg : U.w750543 g) (hg₀ : ∃ x ∈ U.Ω, g x ≠ 0) (hi : U.Indep f h)
    {q : MvPolynomial (Fin n) ℂ} (hq : q ≠ 0) :
    ∃ x ∈ U.Ω, h x ≠ 0 ∧ g x ≠ 0 ∧ MvPolynomial.eval (fun i => f i x / h x) q ≠ 0 := by
  obtain ⟨-, -, -, -, -, hc, hd, -⟩ := sh n X U hU.1
  obtain ⟨x, hx, hhx, w255491⟩ := hi q hq
  have h1 : ContinuousWithinAt (fun y => MvPolynomial.eval (fun i => f i y / h y) q) U.Ω x :=
    (w247572 q).continuous.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.2 fun i => (hc _ (hf i) x hx).div (hc _ hh x hx) hhx)
  have h2 := eventually_nhdsWithin_iff.1 (((hc _ hh x hx).eventually (isOpen_ne.mem_nhds hhx)).and
    (h1.eventually (isOpen_ne.mem_nhds w255491)))
  obtain ⟨y, hy, hy'⟩ :=
    ((mem_closure_iff_frequently.1 ((hd hU.2.isPreconnected g hg hg₀).1 hx)).and_eventually h2).exists
  exact ⟨y, hy.1, (hy' hy.1).1, hy.2, (hy' hy.1).2⟩

end w979447

open w979447 in
theorem w355802 : w118639 := by
  intro sh w093127 n X _ U h hU hh
  refine ⟨fun f hf => w030911 sh w093127 hU hh hf, fun f g g' hf hi hg hg' hg₀ => ?_⟩
  have w578199 := w030911 sh w093127 hU (w234660 hh hg')
    (f := Fin.cons (fun x => g x * h x) fun i x => f i x * g' x)
    (Fin.cases (w234660 hg hh) fun i => w234660 (hf i) hg')
  simp only [w166840.Indep, not_forall, not_exists, not_and, not_not] at w578199
  obtain ⟨Q, hQ, hz⟩ := w578199
  obtain ⟨P, hP, y, hy⟩ := w611715 (Y := {x // x ∈ U.Ω ∧ h x ≠ 0 ∧ g' x ≠ 0})
    (fun y i => f i y / h y) (fun y => g y / g' y) (fun q hq => by
      obtain ⟨x, hx, h1, h2, h3⟩ := w251283 sh hU (fun i => (hf i).1) hh.1 hg'.1 hg₀ hi hq
      exact ⟨⟨x, hx, h1, h2⟩, h3⟩) hQ (by
      rintro ⟨x, hx, h1, h2⟩
      refine Eq.trans (congrArg (MvPolynomial.eval · Q) (funext fun i => ?_)) (hz x hx (mul_ne_zero h1 h2))
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        field_simp
      · simp only [Fin.cons_succ]
        field_simp)
  exact ⟨P, fun x hx h1 h2 => hP ⟨x, hx, h1, h2⟩, y, y.2.1, y.2.2.1, y.2.2.2, hy⟩

end w439130.w705092.v776857
