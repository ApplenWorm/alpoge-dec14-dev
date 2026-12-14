import P.M90124

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084

private theorem w194865 {ι K : Type} [Field K] (y : ι) (F G : MvPolynomial ι K)
    (hF : Irreducible F) (hFG : ¬ F ∣ G) :
    ∃ r : MvPolynomial {v // v ≠ y} K, r ≠ 0 ∧ rename Subtype.val r ∈ Ideal.span {F, G} := by
  classical
  set I : Ideal (MvPolynomial ι K) := Ideal.span {F}
  have : I.IsPrime := (Ideal.span_singleton_prime hF.ne_zero).2 hF.prime
  set ρ : MvPolynomial {v // v ≠ y} K →+* MvPolynomial ι K := (rename Subtype.val).toRingHom
  set f : MvPolynomial {v // v ≠ y} K →+* MvPolynomial ι K ⧸ I := (Ideal.Quotient.mk I).comp ρ
  let : Algebra (MvPolynomial {v // v ≠ y} K) (MvPolynomial ι K ⧸ I) := f.toAlgebra
  let Φ : MvPolynomial ι K →ₐ[K] Polynomial (MvPolynomial {v // v ≠ y} K) :=
    aeval fun v => if h : v = y then Polynomial.X else Polynomial.C (X ⟨v, h⟩)
  let ev : Polynomial (MvPolynomial {v // v ≠ y} K) →+* MvPolynomial ι K := Polynomial.eval₂RingHom ρ (X y)
  have w000881 : ∀ x, ev (Φ x) = x := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C k => simp [Φ, ev, ρ, Polynomial.algebraMap_apply]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p v hp =>
      rw [map_mul, map_mul, hp]
      by_cases h : v = y
      · subst h; simp [Φ, ev]
      · simp [Φ, ev, ρ, h]
  have w062960 : ∀ x, Polynomial.aeval (Ideal.Quotient.mk I (X y)) (Φ x) = Ideal.Quotient.mk I x := by
    intro x
    rw [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra]
    conv_rhs => rw [← w000881 x]
    exact (Polynomial.hom_eval₂ _ _ _ _).symm
  have hy : IsAlgebraic (MvPolynomial {v // v ≠ y} K) (Ideal.Quotient.mk I (X y)) := by
    refine ⟨Φ F, fun h => hF.ne_zero ?_, ?_⟩
    · rw [← w000881 F, h, map_zero]
    · rw [w062960, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self F
  have hG : IsAlgebraic (MvPolynomial {v // v ≠ y} K) (Ideal.Quotient.mk I G) :=
    Algebra.isAlgebraic_adjoin_singleton_iff.mpr hy _ (w062960 G ▸ Polynomial.aeval_mem_adjoin_singleton _ _)
  have w736210 : Ideal.Quotient.mk I G ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨p, hp0, hp⟩ := hG
  rw [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] at hp
  obtain ⟨r, hr, hr0⟩ := Submodule.ne_bot_iff _ |>.1
    (Ideal.comap_ne_bot_of_root_mem w736210 (Ideal.mem_span_singleton_self _) hp0 hp)
  refine ⟨r, hr0, ?_⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hr)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have ha' : Ideal.Quotient.mk I (a * G) = Ideal.Quotient.mk I (ρ r) := by rw [map_mul]; exact ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ha')
  exact Ideal.mem_span_pair.2 ⟨-c, a, by change _ = ρ r; linear_combination hc⟩

theorem w760574 : w864461 := by
  intro σ K _ _ S y F G hF w875129 w707638 hFG
  classical
  by_cases hy : y ∉ S
  · refine ⟨G, Ideal.subset_span (by simp), ?_, by rwa [Set.sdiff_singleton_eq_self hy]⟩
    rintro rfl
    exact hFG (dvd_zero F)
  push Not at hy
  have hsub : ∀ P : MvPolynomial σ K, P ∈ supported K S → ↑P.vars ⊆ Set.range ((↑) : S → σ) := fun P hP => by
    rw [Subtype.range_coe]
    exact MvPolynomial.mem_supported.1 hP
  obtain ⟨F, rfl⟩ := exists_rename_eq_of_vars_subset_range F _ Subtype.val_injective (hsub F w875129)
  obtain ⟨G, rfl⟩ := exists_rename_eq_of_vars_subset_range G _ Subtype.val_injective (hsub G w707638)
  have hunit : ∀ a : MvPolynomial S K, IsUnit (rename Subtype.val a) → IsUnit a := fun a h => by
    have := h.map (killCompl (R := K) (Subtype.val_injective (p := (· ∈ S))))
    rwa [killCompl_rename_app] at this
  have hF' : Irreducible F := irreducible_iff.2 ⟨fun h => hF.not_isUnit (h.map _), fun a b hab =>
    ((irreducible_iff.1 hF).2 (show rename Subtype.val F = rename Subtype.val a * rename Subtype.val b by
      rw [hab, map_mul])).imp (hunit a) (hunit b)⟩
  obtain ⟨r, hr0, hr⟩ := w194865 ⟨y, hy⟩ F G hF' fun h => hFG (map_dvd _ h)
  refine ⟨rename Subtype.val (rename Subtype.val r), ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hr
    exact Ideal.mem_span_pair.2 ⟨rename Subtype.val a, rename Subtype.val b, by rw [← hab]; simp⟩
  · exact fun h => hr0 (rename_injective _ Subtype.val_injective (rename_injective _ Subtype.val_injective
      (by rw [h, map_zero, map_zero])))
  · rw [MvPolynomial.mem_supported, rename_rename]
    intro v w573381
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ w573381)
    exact ⟨u.1.2, fun h => u.2 (Subtype.ext h)⟩

end w439130.w846084
