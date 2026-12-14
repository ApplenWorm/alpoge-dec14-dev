import P.M94441
import P.M74183

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace w439130.E.v973332
open w357961 w357961.w075803 w357961.w075803.w016296

theorem w678413 {ρ : Type} {Z : ρ → v936915} {I : Finset v642603}
    (h : ∀ α, DependsOn (Z α) (I : Set v642603)) :
    DependsOn (fun ω α => Z α ω) (I : Set v642603) := by
  intro x y hxy
  exact funext fun α => h α hxy

theorem w038887 {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ]
    [DiscreteMeasurableSpace Γ]
    [DiscreteMeasurableSpace Δ] [Countable Γ] [Countable Δ] {f : w131897 → Γ} {g : w131897 → Δ}
    {I I' : Finset v642603}
    (hf : DependsOn f (I : Set v642603)) (hg : DependsOn g (I' : Set v642603)) (hd : Disjoint I I') :
    w682678.map (fun ω => (f ω, g ω)) = (w682678.map f).prod (w682678.map g) :=
  (w561115 (w357961.w080701.w188743 hf hg hd)).map_prod_eq_prod_map_map
    (w208564 ⟨I, hf⟩).aemeasurable (w208564 ⟨I', hg⟩).aemeasurable

theorem w721393 {σ τ : Type} [Fintype σ] [Fintype τ] (w182391 : w131897 → σ → ℤ)
    (w844017 w657451 : w131897 → τ → ℤ) (w N : τ → ℝ)
    (w957407 : Loc w182391) (w369714 : Loc w844017) (w224538 : Loc w657451) (hN : ∀ β, 0 ≤ N β)
    (hind : w682678.map (fun ω => (w657451 ω, (w182391 ω, w844017 ω))) =
      (Measure.pi fun β => w631431 (w β)).prod (w682678.map fun ω => (w182391 ω, w844017 ω))) :
    w514042 (w682678.map fun ω => (w657451 ω + w844017 ω, (w182391 ω, w844017 ω)))
             ((Measure.pi fun β => w631431 (w β)).prod (w682678.map fun ω => (w182391 ω, w844017 ω))) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + w682678.real {ω | ∃ β, N β < |(w844017 ω β : ℝ)|} := by
  have w053395 : Loc fun ω => (w182391 ω, w844017 ω) := w957407.v908891 w369714
  have w172677 : Loc fun ω => (w657451 ω, (w182391 ω, w844017 ω)) := w224538.v908891 w053395
  have hm : (w682678.map fun ω => (w657451 ω + w844017 ω, (w182391 ω, w844017 ω))) =
      ((Measure.pi fun β => w631431 (w β)).prod (w682678.map fun ω => (w182391 ω, w844017 ω))).map
        (fun c => (c.1 + c.2.2, c.2)) := by
    rw [← hind, Measure.map_map Measurable.of_discrete (w208564 w172677)]
    rfl
  have w373821 : (w682678.map fun ω => (w182391 ω, w844017 ω)).real {v | ∃ β, N β < |(v.2 β : ℝ)|} =
      w682678.real {ω | ∃ β, N β < |(w844017 ω β : ℝ)|} := by
    rw [map_measureReal_apply (w208564 w053395) MeasurableSet.of_discrete]
    rfl
  rw [hm, ← w373821]
  refine w985434 (Measure.pi fun β => w631431 (w β)) (Measure.pi fun β => w631431 (w β))
    (w682678.map fun ω => (w182391 ω, w844017 ω)) (fun v x => x + v.2) {v | ∃ β, N β < |(v.2 β : ℝ)|}
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v w573381 => ?_
  have hv' : ∀ β, |(v.2 β : ℝ)| ≤ N β := fun β => not_lt.1 fun h => w573381 ⟨β, h⟩
  have e : (Measure.pi fun β => w631431 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (w631431 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β) fun _ =>
        Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (w721772 _ _).trans (Finset.sum_le_sum fun β _ => (w966531 (w β) (v.2 β)).trans ?_)
  gcongr
  exact hv' β

theorem w337612 {σ τ : Type} [Fintype σ] [Fintype τ] (w182391 : w131897 → σ → ℤ)
    (w844017 w657451 : w131897 → τ → ℤ) (z : σ → ℝ)
    (w N : τ → ℝ) (π π' : ℝ) (w957407 : Loc w182391) (w369714 : Loc w844017) (w224538 : Loc w657451) (hN : ∀ β, 0 ≤ N β)
    (hind : w682678.map (fun ω => (w657451 ω, (w182391 ω, w844017 ω))) =
      (Measure.pi fun β => w631431 (w β)).prod (w682678.map fun ω => (w182391 ω, w844017 ω)))
    (hc : w514042 (w682678.map w182391) (Measure.pi fun α => w631431 (z α)) ≤ π)
    (w373821 : w682678.real {ω | ∃ β, N β < |(w844017 ω β : ℝ)|} ≤ π') :
    w514042 (w682678.map fun ω i => Sum.elim (w182391 ω) (w657451 ω + w844017 ω) i)
             (Measure.pi fun i => w631431 (Sum.elim z w i)) ≤
      π + π' + ∑ β, 2 * N β / Real.exp (w β) := by
  have w053395 : Loc fun ω => (w182391 ω, w844017 ω) := w957407.v908891 w369714
  have w697152 : Loc fun ω => (w657451 ω + w844017 ω, (w182391 ω, w844017 ω)) :=
      (w224538.v908891 w053395).comp fun c => (c.1 + c.2.2, c.2)
  set P := Measure.pi fun β => w631431 (w β) with hP
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1 with hg
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2 with hh
  have h1 := w721393 w182391 w844017 w657451 w N w957407 w369714 w224538 hN hind
  have h2 := w095889 (w682678.map fun ω => (w657451 ω + w844017 ω, (w182391 ω, w844017 ω)))
      (P.prod (w682678.map fun ω => (w182391 ω, w844017 ω))) g
  have e1 : (w682678.map fun ω => (w657451 ω + w844017 ω, (w182391 ω, w844017 ω))).map g =
      w682678.map fun ω i => Sum.elim (w182391 ω) (w657451 ω + w844017 ω) i := by
    rw [Measure.map_map Measurable.of_discrete (w208564 w697152)]
    rfl
  have e2 : (P.prod (w682678.map fun ω => (w182391 ω, w844017 ω))).map g = ((w682678.map w182391).prod P).map h := by
    calc (P.prod (w682678.map fun ω => (w182391 ω, w844017 ω))).map g
        = ((P.prod (w682678.map fun ω => (w182391 ω, w844017 ω))).map Prod.swap).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.map_map Measurable.of_discrete measurable_swap]
          rfl
      _ = ((w682678.map fun ω => (w182391 ω, w844017 ω)).prod P).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.prod_swap]
      _ = (((w682678.map fun ω => (w182391 ω, w844017 ω)).prod P).map (Prod.map Prod.fst id)).map h := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
      _ = (((w682678.map fun ω => (w182391 ω, w844017 ω)).map Prod.fst).prod (P.map id)).map h := by
          rw [Measure.map_prod_map _ _ Measurable.of_discrete measurable_id]
      _ = ((w682678.map w182391).prod P).map h := by
          rw [Measure.map_id, Measure.map_map measurable_fst (w208564 w053395)]
          rfl
  have w694113 : Measure.pi (fun i => w631431 (Sum.elim z w i)) =
      ((Measure.pi fun α => w631431 (z α)).prod P).map h := by
    rw [hh, hP, w594725.w592048]
    congr 1
    funext i
    cases i <;> rfl
  have h3 := w095889 ((w682678.map w182391).prod P) ((Measure.pi fun α => w631431 (z α)).prod P) h
  have h4 := w030967 (w682678.map w182391) (Measure.pi fun α => w631431 (z α)) P P
  rw [w883264, add_zero] at h4
  rw [e1, e2] at h2
  rw [w694113]
  have h5 := w460993 (w682678.map fun ω i => Sum.elim (w182391 ω) (w657451 ω + w844017 ω) i)
      (((w682678.map w182391).prod P).map h)
    (((Measure.pi fun α => w631431 (z α)).prod P).map h)
  linarith

theorem w087863 : w633938 := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY w512847 hc hN w373821
  have w517678 := w678413 w512847
  have w492105 := w678413 hY
  have w285140 := w678413 hV.1
  have dA : DependsOn (fun ω => ((fun α => Z α ω), fun β => Y β ω)) (I : Set v642603) := by
    intro x y hxy
    exact Prod.ext (w517678 hxy) (w492105 hxy)
  have hind := w038887 w285140 dA hd.symm
  have hVl : (w682678.map fun ω β => V β ω) = Measure.pi fun β => w631431 (w β) := hV.2
  rw [hVl] at hind
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (w080701.Loc.v908891 ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  · have e : v008408 (Sum.elim Z fun β ω => V β ω + Y β ω) =
        w682678.map fun ω i => Sum.elim (fun α => Z α ω) ((fun β => V β ω) + fun β => Y β ω) i := by
      unfold v008408
      congr 1
      funext ω i
      cases i <;> rfl
    rw [e]
    exact w337612 (fun ω α => Z α ω) (fun ω β => Y β ω) (fun ω β => V β ω) z w N π π'
        ⟨I, w517678⟩ ⟨I, w492105⟩
      ⟨I', w285140⟩ hN hind hc.2 w373821

end w439130.E.v973332
