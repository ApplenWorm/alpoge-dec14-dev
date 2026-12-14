import Mathlib

set_option autoImplicit false
noncomputable section
namespace w259781.w639979
open Filter Set
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R]

def v054060 {I : Type} (U : Ultrafilter I) (O : I → ValuationSubring R) : ValuationSubring R where
  carrier := {x | ∀ᶠ i in (U : Filter I), x ∈ O i}
  mul_mem' := fun {a b} ha hb => (Eventually.and ha hb).mono fun i h => (O i).mul_mem _ _ h.1 h.2
  one_mem' := Eventually.of_forall fun i => (O i).one_mem
  add_mem' := fun {a b} ha hb => (Eventually.and ha hb).mono fun i h => (O i).add_mem _ _ h.1 h.2
  zero_mem' := Eventually.of_forall fun i => (O i).zero_mem
  neg_mem' := fun {a} ha => Eventually.mono ha fun i h => (O i).neg_mem _ h
  mem_or_inv_mem' := fun a => Ultrafilter.eventually_or.1 (Eventually.of_forall fun i => (O i).mem_or_inv_mem a)

theorem w698450 {I : Type} (U : Ultrafilter I) (O : I → ValuationSubring R) (x : R) :
    x ∈ v054060 U O ↔ ∀ᶠ i in (U : Filter I), x ∈ O i := Iff.rfl

theorem w301537 {I : Type} (U : Ultrafilter I) (O : I → ValuationSubring R) (x : R) :
    ∀ᶠ i in (U : Filter I), x ∈ v054060 U O ↔ x ∈ O i := by
  by_cases h : x ∈ v054060 U O
  · exact ((w698450 U O x).1 h).mono fun i hi => iff_of_true h hi
  · exact (Ultrafilter.eventually_not.2 fun h' => h ((w698450 U O x).2 h')).mono fun i hi => iff_of_false h hi

theorem v600148 (A : Type) (q : A → ValuationSubring R → Prop)
    (hY : ∀ a, ∃ Y : Finset R, ∀ O O', (∀ y ∈ Y, y ∈ O ↔ y ∈ O') → q a O → q a O')
    (h : ∀ O : ValuationSubring R, (∀ c, algebraMap Ω R c ∈ O) → ∃ a, q a O) :
    ∃ (U : Finset A) (T : Finset Ω), ∀ O : ValuationSubring R, (∀ c ∈ T, algebraMap Ω R c ∈ O) → ∃ a ∈ U, q a O := by
  classical
  by_contra hn
  have hn' : ∀ p : Finset A × Finset Ω, ∃ O : ValuationSubring R, (∀ c ∈ p.2, algebraMap Ω R c ∈ O) ∧ ∀ a ∈ p.1, ¬ q a O := by
    intro p
    by_contra hp
    refine hn ⟨p.1, p.2, fun O hO => ?_⟩
    by_contra ha
    exact hp ⟨O, hO, fun a m hq => ha ⟨a, m, hq⟩⟩
  choose O hO hq using hn'
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter (Finset A × Finset Ω))
  obtain ⟨a, ha⟩ := h (v054060 U O) fun c => (w698450 U O _).2 <|
    ((eventually_ge_atTop ((∅, {c}) : Finset A × Finset Ω)).filter_mono hU).mono fun p hp =>
      hO p c (hp.2 (Finset.mem_singleton_self c))
  obtain ⟨Y, hY⟩ := hY a
  have e1 : ∀ᶠ p in (U : Filter (Finset A × Finset Ω)), ∀ y ∈ Y, y ∈ v054060 U O ↔ y ∈ O p :=
    (eventually_all_finset Y).2 fun y _ => w301537 U O y
  obtain ⟨p, h1, h2⟩ := (e1.and ((eventually_ge_atTop (({a}, ∅) : Finset A × Finset Ω)).filter_mono hU)).exists
  exact hq p a (h2.1 (Finset.mem_singleton_self a)) (hY _ _ h1 ha)

theorem w750255 {s : Set R} {x : R} (hx : x ∈ Algebra.adjoin Ω s) : ∃ T : Finset Ω, ∀ (O : ValuationSubring R) (H : O.ValueGroup),
    (∀ z ∈ s, z ∈ O) → (∀ c ∈ T, O.valuation (algebraMap Ω R c) ≤ H) → O.valuation x ≤ H := by
  classical
  have hx' : x ∈ Submodule.span Ω (Submonoid.closure s : Set R) := by
    rw [← Algebra.adjoin_eq_span]
    exact hx
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 hx'
  refine ⟨Finset.univ.image c, fun O H hs hc => O.valuation.map_sum_le fun i _ => ?_⟩
  have hg : (g i : R) ∈ O := (Submonoid.closure_le (S := O.toSubring.toSubmonoid)).2 hs (g i).2
  rw [Algebra.smul_def, map_mul]
  exact (mul_le_mul' (hc _ (Finset.mem_image_of_mem c (Finset.mem_univ i))) ((O.valuation_le_one_iff _).2 hg)).trans
    (mul_one H).le

theorem v950772 {ι : Type} [Fintype ι] (y : ι → R) (f : R)
    (h : f ≠ 0 → ∀ O : ValuationSubring R, (∀ c, algebraMap Ω R c ∈ O) → ¬ ∀ i, O.valuation (y i) < O.valuation f) :
    ∃ T : Finset Ω, ∀ (O : ValuationSubring R) (H M : O.ValueGroup), 1 ≤ H → (∀ c ∈ T, O.valuation (algebraMap Ω R c) ≤ H) →
      (∀ i, O.valuation (y i) ≤ M) → O.valuation f ≤ H * M := by
  classical
  by_cases hf : f = 0
  · exact ⟨∅, fun O H M _ _ _ => by rw [hf, map_zero]; exact zero_le'⟩
  have pos : ∀ O : ValuationSubring R, 0 < O.valuation f := fun O => zero_lt_iff.2 ((map_ne_zero O.valuation).2 hf)
  let B : Subring R := (Algebra.adjoin Ω (range fun i => y i / f)).toSubring
  let z : ι → B := fun i => ⟨y i / f, Algebra.subset_adjoin (mem_range_self i)⟩
  have top : Ideal.span (range z) = ⊤ := by
    by_contra hI
    obtain ⟨O, hB, hO⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    refine h hf O (fun c => hB (Subalgebra.algebraMap_mem _ c)) fun i => ?_
    have h1 : O.valuation (y i / f) < 1 :=
      O.mem_nonunits_iff.1 (hO ⟨z i, Ideal.subset_span (mem_range_self i), rfl⟩)
    rwa [map_div₀, div_lt_one₀ (pos O)] at h1
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 top)
  have hb' : ∑ i, (b i : R) * y i = f := by
    have h1 : ∑ i, (b i : R) * (y i / f) = 1 := by
      have h2 := congrArg B.subtype hb
      rw [map_sum, map_one] at h2
      exact h2
    have h2 : ∀ i, (b i : R) * y i = (b i : R) * (y i / f) * f := fun i => by rw [mul_assoc, div_mul_cancel₀ _ hf]
    simp only [h2]
    rw [← Finset.sum_mul, h1, one_mul]
  choose T hT using fun i => w750255 (Ω := Ω) (s := range fun i => y i / f) (b i).2
  refine ⟨Finset.univ.biUnion T, fun O H M h1 hc hM => ?_⟩
  by_contra hlt
  refine hlt ?_
  have hz : ∀ w ∈ range fun i => y i / f, w ∈ O := by
    rintro _ ⟨i, rfl⟩
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (pos O)]
    exact (hM i).trans ((le_mul_of_one_le_left' h1).trans (not_le.1 hlt).le)
  rw [← hb']
  refine O.valuation.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact mul_le_mul' (hT i O H hz fun c m => hc c (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, m⟩)) (hM i)

end w259781.w639979
