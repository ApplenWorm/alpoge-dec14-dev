import P.M80016

section

noncomputable section

namespace w403962.w972680

open MvPolynomial

private theorem w252738 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A}
    (h : ∀ i, f (X i) = g (X i)) : f = g :=
  ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

private def w029517 (γ ι : Type) :
    MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

private theorem w242304 {γ ι S : Type} [CommRing S] (c : γ → S)
    (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    w002467 c x f = (w029517 γ ι f).eval₂ (aeval c).toRingHom x := by
  have h : w002467 c x =
      (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
        (w029517 γ ι).toRingHom :=
    w252738 fun i => by cases i <;> simp [w002467, w029517]
  exact RingHom.congr_fun h f

theorem w479322 (X : w198709) (γ : Type) (c : γ →
    X.K)
    (hc : X.κ = IntermediateField.adjoin ℚ (Set.range c)) :
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))) X.K := by
  set L := IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))
  have w709706 : X.κ ≤ L := by
    rw [hc]
    exact IntermediateField.adjoin.mono _ _ _
      (by rw [Set.Sum.elim_range]; exact Set.subset_union_left)
  have w762939 : ∀ i, X.T i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
  have hle : (Algebra.adjoin X.κ (Set.range X.T)).restrictScalars ℚ ≤ L.toSubalgebra :=
    fun _ hz => (Algebra.adjoin_le (S := (IntermediateField.extendScalars w709706).toSubalgebra)
      (Set.range_subset_iff.2 w762939)) hz
  have hint : ∀ y : X.K, IsIntegral L y := fun y => by
    have h : IsAlgebraic ((Algebra.adjoin X.κ (Set.range X.T)).restrictScalars ℚ) y :=
      X.basis.isAlgebraic.isAlgebraic y
    exact (IsAlgebraic.tower_top_of_subalgebra_le hle h).isIntegral
  obtain ⟨S, hS⟩ := X.fg
  have htop : IntermediateField.adjoin L (S : Set X.K) = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top, eq_top_iff]
    have w739943 : (IntermediateField.adjoin X.κ (S : Set X.K)).restrictScalars ℚ = ⊤ := by
      rw [hS, IntermediateField.restrictScalars_top]
    rw [← w739943, IntermediateField.restrictScalars_adjoin]
    exact IntermediateField.adjoin.mono _ _ _
      (Set.union_subset_union_left _ (SetLike.coe_subset_coe.2 w709706))
  have := IntermediateField.finiteDimensional_adjoin (K := L) (S := (S : Set X.K))
    fun y _ => hint y
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem w864393 : w556898 := by
  intro K _ _ κ γ ι c x hc hx S _ c' x' w577065 f hf
  set F := w029517 γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom = (aeval c).toRingHom :=
    w252738 fun g => by simp [φ]
  have w428092 : map φ.toRingHom F = 0 := by
    refine algebraicIndependent_iff.mp hx _ ?_
    rw [aeval_def, eval₂_map, hcomp, hF, ← w242304]
    exact hf
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := fun m => by
    have h := RingHom.congr_fun hcomp (F.coeff m)
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      simpa [coeff_map] using congrArg (fun p => p.coeff m) w428092
    rw [RingHom.comp_apply, h1, map_zero] at h
    exact h.symm
  have w579418 : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    simpa [coeff_map] using w577065 _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [w242304, eval₂_eq_eval_map, ← hF, w579418, map_zero]

end w403962.w972680
