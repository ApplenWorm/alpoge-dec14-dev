module
public import P.M95130

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

theorem w390546 : w632361 := by
  intro f hf w725415
  have w029106 : f ≠ 0 := hf.ne_zero
  set g : ℂ[X] := f.map (algebraMap ℚ ℂ) with hg
  have hg0 : g ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr w029106
  have w432456 : ∀ z : ℂ, z ∈ g.roots ↔ aeval z f = 0 := fun z => by
    rw [mem_roots hg0, IsRoot.def, hg, eval_map_algebraMap]
  have hfin : {z : ℂ | aeval z f = 0 ∧ ∀ q : ℚ, (q : ℂ) ≠ z}.Finite :=
    g.roots.toFinset.finite_toSet.subset fun z hz => by
      simpa only [Finset.mem_coe, Multiset.mem_toFinset, w432456] using hz.1
  have hempty := (Set.ncard_eq_zero hfin).mp w725415
  have w775088 : ∀ z ∈ g.roots, ∃ q ∈ f.roots, algebraMap ℚ ℂ q = z := by
    intro z hz
    by_contra h
    push Not at h
    have hmem : z ∈ {z : ℂ | aeval z f = 0 ∧ ∀ q : ℚ, (q : ℂ) ≠ z} := by
      refine ⟨(w432456 z).mp hz, fun q hq => h q ?_ (by simpa using hq)⟩
      rw [mem_roots w029106, IsRoot.def]
      apply (algebraMap ℚ ℂ).injective
      rw [← aeval_algebraMap_apply_eq_algebraMap_eval, map_zero, (by simpa using hq : algebraMap ℚ ℂ q = z)]
      exact (w432456 z).mp hz
    rw [hempty] at hmem
    exact hmem
  have hle : g.roots ≤ f.roots.map (algebraMap ℚ ℂ) := by
    rw [Multiset.le_iff_subset (nodup_roots (hf.map))]
    intro z hz
    obtain ⟨q, hq, rfl⟩ := w775088 z hz
    exact Multiset.mem_map_of_mem _ hq
  have hcard : Multiset.card f.roots = f.natDegree := by
    refine le_antisymm (card_roots' f) ?_
    calc f.natDegree = g.natDegree := (natDegree_map _).symm
      _ = Multiset.card g.roots := (IsAlgClosed.card_roots_eq_natDegree).symm
      _ ≤ Multiset.card (f.roots.map (algebraMap ℚ ℂ)) := Multiset.card_le_card hle
      _ = Multiset.card f.roots := Multiset.card_map _ _
  refine ⟨f.leadingCoeff, f.roots.toFinset, leadingCoeff_ne_zero.mpr w029106, ?_⟩
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (nodup_roots hf).dedup]
  exact (C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm

end w387988
