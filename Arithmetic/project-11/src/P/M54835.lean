import P.M63113
import P.M84161
import P.M66599
import P.M44795
import P.M74183

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w403962
open w357961 w357961.w075803

def w485114 : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset v642603) (w : τ → ℝ),
  ∃ (V : τ → w226370) (I' : Finset v642603), Disjoint I I' ∧ w839858 V w I'

def w050050 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → w226370)
  (z : σ → ℝ) (π π' : ℝ) (V Y : τ → w226370) (w N : τ → ℝ) (I I' : Finset v642603),
  w839858 V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set v642603)) →
  (∀ α, DependsOn (Z α) (I : Set v642603)) → w265253 Z z π → (∀ β, 0 ≤ N β) →
  v780494 (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  w265253 (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w)
    (π + π' + ∑ β, 2 * N β / Real.exp (w β))

open Classical in
private theorem w063296 {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : w131897 → ∀ β, w594725.box (w β)} (hE : w080701.w369767 E) :
    w682678.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => w631431 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := w208564 (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [w594725.w851286]
  by_cases hx : ∀ β, x β ∈ w594725.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : w682678.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem w792135 : w485114 := by
  intro τ _ I w
  have : Nonempty (∀ β, w594725.box (w β)) := ⟨fun β => ⟨0, w594725.w839673 _⟩⟩
  obtain ⟨E, J, hd, hE, w578199⟩ := w080701.w565168.w890656 (∀ β, w594725.box (w β)) I
  exact ⟨fun β ω => (E ω β : ℤ), J, hd,
    fun β _ _ h => congrArg (fun e => ((e β : w594725.box (w β)) : ℤ)) (w578199 h),
    w063296 hE⟩

private theorem w721393 {α τ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] [Fintype τ] (μ : Measure (α × (τ → ℤ))) [IsProbabilityMeasure μ] (w N : τ → ℝ)
    (hN : ∀ β, 0 ≤ N β) :
    w514042 (((Measure.pi fun β => w631431 (w β)).prod μ).map fun c => (c.1 + c.2.2, c.2))
             ((Measure.pi fun β => w631431 (w β)).prod μ) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} := by
  refine w985434 (Measure.pi fun β => w631431 (w β)) (Measure.pi fun β => w631431 (w β)) μ
    (fun v x => x + v.2) _
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v w573381 => ?_
  have e : (Measure.pi fun β => w631431 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (w631431 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β)
      fun _ => Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (w721772 _ _).trans
    (Finset.sum_le_sum fun β _ => (w966531 (w β) (v.2 β)).trans ?_)
  gcongr
  exact not_lt.1 fun h => w573381 ⟨β, h⟩

theorem w637118 : w050050 := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY w512847 hc hN w373821
  set w182391 : w131897 → σ → ℤ := fun ω α => Z α ω
  set w844017 : w131897 → τ → ℤ := fun ω β => Y β ω
  set w657451 : w131897 → τ → ℤ := fun ω β => V β ω
  set P := Measure.pi fun β => w631431 (w β)
  set μ := w682678.map fun ω => (w182391 ω, w844017 ω)
  have w517678 : DependsOn w182391 (I : Set v642603) := fun _ _ h => funext fun α => w512847 α h
  have w492105 : DependsOn w844017 (I : Set v642603) := fun _ _ h => funext fun β => hY β h
  have w285140 : DependsOn w657451 (I' : Set v642603) := fun _ _ h => funext fun β => hV.1 β h
  have dA : DependsOn (fun ω => (w182391 ω, w844017 ω)) (I : Set v642603) := fun _ _ h =>
    Prod.ext (w517678 h) (w492105 h)
  have w053395 : Loc fun ω => (w182391 ω, w844017 ω) := ⟨I, dA⟩
  have hind : w682678.map (fun ω => (w657451 ω, (w182391 ω, w844017 ω))) = P.prod μ := by
    rw [(w561115 (w080701.w188743 w285140 dA hd.symm)).map_prod_eq_prod_map_map
      (w208564 ⟨I', w285140⟩).aemeasurable (w208564 w053395).aemeasurable]
    exact congrArg (·.prod μ) hV.2
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (w080701.Loc.v908891 ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2
  have w635896 : Measurable fun ω => (w657451 ω, (w182391 ω, w844017 ω)) :=
    w208564 (w080701.Loc.v908891 ⟨I', w285140⟩ w053395)
  have e1 : w237030 (Sum.elim Z fun β ω => V β ω + Y β ω) =
      ((P.prod μ).map fun c => (c.1 + c.2.2, c.2)).map g := by
    rw [← hind, Measure.map_map Measurable.of_discrete w635896,
      Measure.map_map Measurable.of_discrete (Measurable.of_discrete.comp w635896)]
    unfold w237030
    congr 1
    funext ω i
    cases i <;> rfl
  have e2 : (P.prod μ).map g = ((w682678.map w182391).prod P).map h := by
    have w272961 : w682678.map w182391 = μ.map Prod.fst := by
      rw [Measure.map_map measurable_fst (w208564 w053395)]
      rfl
    have hfst := Measure.map_prod_map μ P measurable_fst measurable_id
    rw [Measure.map_id] at hfst
    rw [w272961, hfst, ← Measure.prod_swap, Measure.map_map Measurable.of_discrete
      Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have w694113 : Measure.pi (fun i => w631431 (Sum.elim z w i)) =
      ((Measure.pi fun α => w631431 (z α)).prod P).map h := by
    rw [w594725.w592048]
    congr 1
    funext i
    cases i <;> rfl
  have h4 := w030967 (w682678.map w182391) (Measure.pi fun α => w631431 (z α)) P P
  rw [w883264, add_zero] at h4
  have w220838 : μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} ≤ π' := by
    rw [map_measureReal_apply (w208564 w053395) MeasurableSet.of_discrete]
    exact w373821
  rw [e1, w694113]
  calc _ ≤ _ := w460993 _ ((P.prod μ).map g) _
    _ ≤ (∑ β, 2 * N β / Real.exp (w β) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|}) + π := by
      refine add_le_add ((w095889 _ _ g).trans (w721393 μ w N hN)) ?_
      rw [e2]
      exact (w095889 _ _ h).trans (h4.trans hc.2)
    _ ≤ _ := by linarith

end w403962
