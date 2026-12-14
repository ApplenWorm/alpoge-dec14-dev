import P.M94713

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace w675311.w176604

theorem ext {A B k : Type} [CommRing A] [CommRing B] [Field k] [IsAlgClosed k] [Algebra A B] [Algebra.IsIntegral A B]
    (inj : Function.Injective (algebraMap A B)) (φ : A →+* k) : ∃ ψ : B →+* k, ψ.comp (algebraMap A B) = φ := by
  have := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B) (RingHom.ker φ) ⊥ ((Ideal.comap_bot_of_injective _ inj).le.trans bot_le)
  let _ : Algebra (A ⧸ Q.comap (algebraMap A B)) k := (Ideal.Quotient.lift _ φ fun a h => e.le h).toAlgebra
  have : Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) k := Module.isTorsionFree_iff_algebraMap_injective.2
    (RingHom.lift_injective_of_ker_le_ideal _ _ e.ge)
  have : Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) := Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.algebraMap_quotient_injective
  let L : (B ⧸ Q) →ₐ[A ⧸ Q.comap (algebraMap A B)] k := IsAlgClosed.lift
  exact ⟨L.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun a => L.commutes (Ideal.Quotient.mk _ a)⟩

theorem spec {E I : Type} [Field E] [Finite I] (z : I → AlgebraicClosure E) : ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E),
    Function.Injective ι → T ⊆ Set.range ι → ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k), ∃ w : I → k,
      ∀ P : MvPolynomial I A, eval₂ ((algebraMap E _).comp ι) z P = 0 → eval₂ φ w P = 0 := by
  refine ⟨⋃ i, (minpoly E (z i)).coeffs, Set.finite_iUnion fun i => Finset.finite_toSet _, fun A _ ι inj h k _ _ φ => ?_⟩
  let _ := ((algebraMap E (AlgebraicClosure E)).comp ι).toAlgebra
  have m : ∀ i, z i ∈ integralClosure A (AlgebraicClosure E) := fun i => by
    obtain ⟨q, e, -, w097175⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeffs_subset_range _).2
      ((Set.subset_iUnion _ i).trans h)) (minpoly.monic (Algebra.IsIntegral.isIntegral (z i)))
    exact ⟨q, w097175, (Polynomial.eval₂_map ι _ _).symm.trans (e ▸ minpoly.aeval E (z i))⟩
  obtain ⟨ψ, e⟩ := ext (B := integralClosure A (AlgebraicClosure E))
    (fun a b e => inj ((algebraMap E (AlgebraicClosure E)).injective (congrArg Subtype.val e))) φ
  refine ⟨ψ ∘ fun i => ⟨z i, m i⟩, fun P h => ?_⟩
  rw [← e, ← eval₂_comp_left, show eval₂ (algebraMap A _) (fun i => (⟨z i, m i⟩ : integralClosure A (AlgebraicClosure E))) P = 0 from
    Subtype.ext ((eval₂_comp_left (integralClosure A (AlgebraicClosure E)).val.toRingHom _ _ P).trans h), map_zero]

end w675311.w176604

namespace w675311

theorem w837805 : w274341 → w128586 := by
  intro gb N E J _ _ G₀ sp
  have top : Submodule.span (AlgebraicClosure E) {x | w662836 (gen G₀) (algebraMap E (AlgebraicClosure E)) x} = ⊤ := by
    by_contra h
    obtain ⟨f, w085608, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have := sp _ (algebraMap E (AlgebraicClosure E)) (fun i => f fun j => if i = j then 1 else 0) fun x hx => by
      have h1 : f x = 0 := hf (Submodule.subset_span hx)
      rw [LinearMap.pi_apply_eq_sum_univ] at h1
      exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h1
    refine w085608 (LinearMap.ext fun x => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_eq_zero fun i _ => smul_eq_zero.2 (.inr (congrFun this i))
  choose n c P e using fun i : Fin N => Submodule.mem_span_set'.1 (top.ge (Submodule.mem_top (x := fun j => if i = j then 1 else 0)))
  obtain ⟨T, fin, hT⟩ := w176604.spec fun q : Σ i, Fin (n i) × Option (Fin N) => q.2.2.elim (c q.1 q.2.1) (P q.1 q.2.1).1
  refine ⟨T, fin, fun A _ ι G inj h e0 k _ _ φ l hl => funext fun i => ?_⟩
  obtain ⟨w, hw⟩ := hT A ι inj h k φ
  have h1 : ∀ a, ∑ m, l m * w ⟨i, a, some m⟩ = 0 := fun a => by
    by_cases z : (fun m => w ⟨i, a, some m⟩) = 0
    · exact Finset.sum_eq_zero fun m _ => mul_eq_zero.2 (.inr (congrFun z m))
    refine hl _ (((gb N A J G).1 k φ _).1.2 ⟨z, fun j => (eval₂_rename φ _ w (G j)).symm.trans (hw _ ?_)⟩)
    rw [eval₂_rename, ← eval₂_map]
    exact (P i a).2.2 _ (Ideal.subset_span ⟨j, congrFun e0.symm j⟩)
  have h2 : ∀ m, ∑ a, w ⟨i, a, none⟩ * w ⟨i, a, some m⟩ = if i = m then 1 else 0 := fun m => by
    have := hw (∑ a, X ⟨i, a, none⟩ * X ⟨i, a, some m⟩ - if i = m then 1 else 0) (by
      have := congrFun (e i) m
      rw [Finset.sum_apply] at this
      simp only [← coe_eval₂Hom, map_sub, map_sum, map_mul, eval₂Hom_X', apply_ite (eval₂Hom _ _), map_one, map_zero, sub_eq_zero]
      exact this)
    simpa only [← coe_eval₂Hom, map_sub, map_sum, map_mul, eval₂Hom_X', apply_ite (eval₂Hom _ _), map_one, map_zero, sub_eq_zero] using this
  have h3 : ∑ m, l m * ∑ a, w ⟨i, a, none⟩ * w ⟨i, a, some m⟩ = 0 := by
    simp only [Finset.mul_sum, mul_left_comm (l _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h1, mul_zero, Finset.sum_const_zero]
  simpa [h2] using h3

end w675311
