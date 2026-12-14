module
public import P.M53249
public import P.M62531

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

private theorem w846622 (c : F) (x : K) :
    algebraMap K L (c • x) = algebraMap F k c • algebraMap K L x := by
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
    ← IsScalarTower.algebraMap_apply]

theorem w808210.w390881 {ι : Type} [Fintype ι] {u : ι → K}
    (hu : R.w808210 fun i => algebraMap K L (u i)) (c : ι → F) :
    algebraMap K L (∑ i, c i • u i) ∈ R.W ↔ ∀ i, algebraMap F L (c i) ∈ R.W := by
  rw [map_sum]
  simp only [w846622 (k := k)]
  rw [hu.w479337 Finset.univ fun i => algebraMap F k (c i)]
  simp only [Finset.mem_univ, true_implies, ValuationSubring.mem_comap,
    ← IsScalarTower.algebraMap_apply]

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172]
  {sp : v921748 k L → v921748 w091031 w084172} {D : w385141 k L}

variable (F) in
theorem w300617.w840736 (w217862 : R.w300617 sp) (h : R.v407544)
    (hD : 2 * (w236986 k L : ℤ) - 1 ≤ D.degree) {ι : Type} {u : ι → K} (hu : ∀ i, algebraMap K L (u i) ∈ w169090 D)
    (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hs : w169090 (D.mapDomain sp) ≤ Submodule.span w091031 (Set.range fun i => R.v711957 (algebraMap K L (u i))))
    {f : K} (hf : algebraMap K L f ∈ w169090 D) (w784762 : algebraMap K L f ∈ R.W) :
    ∃ c : ι →₀ F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = c.sum fun i a => a • u i := by
  classical
  obtain ⟨κ, a, ha, w477261, hli⟩ :=
    exists_linearIndependent' w091031 fun i => R.v711957 (algebraMap K L (u i))
  have hon : R.w808210 fun j => algebraMap K L (u (a j)) := ⟨fun j => hW (a j), hli⟩
  have w886785 : Submodule.span k (Set.range fun j => algebraMap K L (u (a j))) ≤ w169090 D :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hu (a j))
  have : FiniteDimensional k (Submodule.span k (Set.range fun j => algebraMap K L (u (a j)))) :=
    Submodule.finiteDimensional_of_le w886785
  have hres : R.w389292 (Submodule.span k (Set.range fun j => algebraMap K L (u (a j)))) =
      w169090 (D.mapDomain sp) := by
    rw [hon.w995038]
    refine le_antisymm (Submodule.span_le.mpr ?_) (hs.trans_eq w477261.symm)
    rintro _ ⟨j, rfl⟩
    exact w217862 D _ (hu (a j))
  have hS : Submodule.span k (Set.range fun j => algebraMap K L (u (a j))) = w169090 D := by
    refine Submodule.eq_of_le_of_finrank_eq w886785 ?_
    obtain ⟨t, ht⟩ := h.w500693
    rw [← (ht.w069703 _).2, hres]
    exact h.w939303 hD
  have w369937 : f ∈ Submodule.span F (Set.range fun j => u (a j)) :=
    w510378 (k := k) (L := L) (u := fun j => u (a j)) (hS ▸ hf)
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp w369937
  have w428092 : algebraMap K L f =
      ∑ j ∈ d.support, algebraMap F k (d j) • algebraMap K L (u (a j)) := by
    rw [← hd, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => w846622 _ _
  have hint : ∀ j ∈ d.support, algebraMap F k (d j) ∈ R.w946951 :=
    (hon.w479337 _ _).mp (w428092 ▸ w784762)
  refine ⟨Finsupp.embDomain ⟨a, ha⟩ d, fun i => ?_, ?_⟩
  · by_cases h0 : Finsupp.embDomain ⟨a, ha⟩ d i = 0
    · rw [h0, map_zero]
      exact R.W.zero_mem
    rw [← Ne, ← Finsupp.mem_support_iff, Finsupp.support_embDomain, Finset.mem_map] at h0
    obtain ⟨j, hj, rfl⟩ := h0
    have := hint j hj
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at this
    rwa [Finsupp.embDomain_apply_self]
  · rw [Finsupp.sum_embDomain]
    exact hd.symm

variable (F) in
theorem w300617.w149429 (w217862 : R.w300617 sp) (h : R.v407544)
    (hD : 2 * (w236986 k L : ℤ) - 1 ≤ D.degree) {ι : Type} [Fintype ι] {u : ι → K}
    (hu : ∀ i, algebraMap K L (u i) ∈ w169090 D) (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hs : w169090 (D.mapDomain sp) ≤ Submodule.span w091031 (Set.range fun i => R.v711957 (algebraMap K L (u i))))
    {f : K} (hf : algebraMap K L f ∈ w169090 D) (w784762 : algebraMap K L f ∈ R.W) :
    ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • u i := by
  obtain ⟨c, hc, hfc⟩ := w217862.w840736 F h hD hu hW hs hf w784762
  exact ⟨c, hc, by rw [hfc, Finsupp.sum_fintype _ _ fun i => zero_smul F (u i)]⟩

theorem w300617.w392417 (w217862 : R.w300617 sp) (h : R.w920838 K)
    (hD : 2 * (w236986 k L : ℤ) - 1 ≤ D.degree) {E : Submodule F K}
    (hE : Submodule.span k (algebraMap K L '' (E : Set K)) = w169090 D) :
    ∃ e : Basis (Fin (finrank F E)) F E, (R.w808210 fun a => algebraMap K L (e a)) ∧
      Submodule.span w091031 (Set.range fun a => R.v711957 (algebraMap K L (e a))) = w169090 (D.mapDomain sp) := by
  have hmem : ∀ x ∈ E, algebraMap K L x ∈ w169090 D := fun x hx =>
    hE ▸ Submodule.subset_span ⟨x, hx, rfl⟩
  have : FiniteDimensional F E := by
    let b := Basis.ofVectorSpace F E
    have hli : LinearIndependent k fun i => algebraMap K L ((b i : E) : K) :=
      w807277 k L
        (b.linearIndependent.map' E.subtype (Submodule.ker_subtype E))
    have w382661 : LinearIndependent k fun i => (⟨_, hmem _ (b i).2⟩ : w169090 D) :=
      LinearIndependent.of_comp (w169090 D).subtype hli
    have := w382661.finite_of_isNoetherian
    exact Module.Finite.of_basis b
  obtain ⟨e, he⟩ := h.w489723 E
  have w477261 : Submodule.span k (Set.range fun a => algebraMap K L (e a : K)) = w169090 D := by
    rw [← hE]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, (e a).2, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x = ∑ a, e.repr ⟨x, hx⟩ a • (e a : K) := by
        have hsum := congrArg Subtype.val (e.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum] at hsum
        simp only [Submodule.coe_smul] at hsum
        exact hsum.symm
      rw [hx', map_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [w846622 (k := k)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨e, he, ?_⟩
  rw [← he.w995038, w477261, w217862.w360570 h.v668769 hD]

theorem w300617.w358953 (w217862 : R.w300617 sp) (h : R.w920838 K)
    (hD : 2 * (w236986 k L : ℤ) - 1 ≤ D.degree) {E : Submodule F K}
    (hE : Submodule.span k (algebraMap K L '' (E : Set K)) = w169090 D) {ι : Type} [Fintype ι] {u : ι → K}
    (hu : ∀ i, u i ∈ E) (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hgen : ∀ f ∈ E, algebraMap K L f ∈ R.W →
      ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • u i) :
    Submodule.span w091031 (Set.range fun i => R.v711957 (algebraMap K L (u i))) = w169090 (D.mapDomain sp) := by
  obtain ⟨e, he, w477261⟩ := w217862.w392417 h hD hE
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact w217862 D _ (hE ▸ Submodule.subset_span ⟨u i, hu i, rfl⟩)
  rw [← w477261, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc, hce⟩ := hgen (e a) (e a).2 (he.mem a)
  have hm : ∀ i ∈ Finset.univ, algebraMap K L (c i • u i) ∈ R.W ∧
      R.v711957 (algebraMap K L (c i • u i)) =
        R.w593247 (algebraMap F k (c i)) • R.v711957 (algebraMap K L (u i)) := by
    intro i _
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact w503340 (w800039.mp (hc i)) (hW i)
  simp only [SetLike.mem_coe]
  rw [hce, map_sum, w540089 fun i hi => (hm i hi).1]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [(hm i hi).2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end v760493

end w439130.w250134
