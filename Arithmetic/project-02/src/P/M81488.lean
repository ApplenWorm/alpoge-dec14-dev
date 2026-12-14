import P.M79422

noncomputable section
namespace w439130.w618655.w059468
open w902588 IntermediateField
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (L : w325526)

omit [w030724 k K] in
theorem w094922 {x : K} (hx : Transcendental k x) : LinearIndependent k (fun i : ℕ => x ^ i) := by
  have hinj : Function.Injective (Polynomial.aeval x : Polynomial k →ₐ[k] K) :=
    (transcendental_iff_injective).mp hx
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval x : Polynomial k →ₐ[k] K).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  convert h using 1
  funext i
  simp [Polynomial.coe_basisMonomials]

theorem w126491 {x : K} (hx : ∀ c : k, x ≠ algebraMap k K c) : Transcendental k x := by
  intro halg
  haveI : IsAlgClosed k := (inferInstance : w030724 k K).w026728
  have hi : IsIntegral k x := halg.isIntegral
  have h1 : (minpoly k x).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi))
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact hx c hc.symm

include L in
theorem w972785 {x y : K} (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) :
    LinearIndependent k
      (fun p : ℕ × Fin (Module.finrank k⟮x⟯ K) => x ^ p.1 * y ^ (p.2 : ℕ)) := by
  haveI hfin : FiniteDimensional k⟮x⟯ K := (L.w438562 k K x hxc).1
  have hy : IsIntegral k⟮x⟯ y := IsIntegral.of_finite k⟮x⟯ y
  have w578022 : (k⟮x⟯)⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact htop
  have hN : Module.finrank k⟮x⟯ K = (minpoly k⟮x⟯ y).natDegree := by
    rw [← IntermediateField.adjoin.finrank hy, w578022, IntermediateField.finrank_top']
  have hc : LinearIndependent k⟮x⟯
      (fun b : Fin (Module.finrank k⟮x⟯ K) => y ^ (b : ℕ)) := by
    have := linearIndependent_pow (K := k⟮x⟯) y
    rw [← hN] at this
    exact this
  have hb : LinearIndependent k (fun i : ℕ => (AdjoinSimple.gen k x) ^ i) := by
    apply LinearIndependent.of_comp (IntermediateField.val k⟮x⟯).toLinearMap
    convert w094922 (w126491 hxc) using 1
    funext i; simp
  have := linearIndependent_smul hb hc
  convert this using 1
  funext p
  simp [Algebra.smul_def]

end w439130.w618655.w059468
