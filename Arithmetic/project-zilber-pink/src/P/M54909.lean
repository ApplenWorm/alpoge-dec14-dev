import P.M17948

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w534253
open Module Module.End Finset LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem w841834 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] {g : End ℂ 𝔤} (h : g ∈ w775528 𝔤) (u : IsUnit g) :
    ∃ (m : ℕ) (ζ : ℂ) (a : 𝔤) (S : Finset ℤ) (π : ℤ → End ℂ 𝔤), 0 < m ∧ IsPrimitiveRoot ζ m ∧ ∑ k ∈ S, π k = 1 ∧
      (∀ k, ad ℂ 𝔤 a * π k = (k : ℂ) • π k ∧ ∀ l, k ≠ l → π k * π l = 0) ∧
      ∀ x N, 0 < N → (g ^ N) x = x → (∑ k ∈ S, ζ ^ k • π k) x = g x := by
  classical
  obtain ⟨m, ζ, a, σ, m0, z, t, o⟩ := w172778 h u
  have fin := (ad ℂ 𝔤 a).finite_hasEigenvalue.preimage (f := (Int.cast : ℤ → ℂ)) Int.cast_injective.injOn
  obtain ⟨π, hπ⟩ : ∃ π : ℤ → End ℂ 𝔤, ∀ (k j : ℤ) x, ad ℂ 𝔤 a x = (j : ℂ) • x → π k x = if j = k then x else 0 :=
    ⟨fun k => Φ (ad ℂ 𝔤 a) fun μ => if μ = k then 1 else 0, fun k j x e => by simp [w645933 _ e]⟩
  have ex : ∀ A B : End ℂ 𝔤, (∀ j ∈ fin.toFinset, ∀ x, ad ℂ 𝔤 a x = (j : ℂ) • x → σ x = ζ ^ j • x → A x = B x) → A = B := fun A B e =>
    LinearMap.ext fun x => (t.ge.trans (iSup_le (a := LinearMap.eqLocus A B) fun j x p => (eq_or_ne x 0).elim (fun e => e ▸ zero_mem _)
      fun n => e j (fin.mem_toFinset.2 (hasEigenvalue_of_hasEigenvector ⟨p.1, n⟩)) x (mem_eigenspace_iff.1 p.1) (mem_eigenspace_iff.1 p.2)))
      (Submodule.mem_top (x := x))
  refine ⟨m, ζ, a, fin.toFinset, π, m0, z, ex _ _ fun j p x e _ => ?_, fun k => ⟨ex _ _ fun j p x e _ => ?_,
    fun l d => ex _ _ fun j p x e _ => ?_⟩, fun x N w314287 e => (LinearMap.congr_fun (ex _ σ fun j p x e e' => ?_) x).trans (o x N w314287 e)⟩
  · simp only [LinearMap.sum_apply, hπ _ j x e, sum_ite_eq, if_pos p, one_apply]
  · rw [mul_apply, LinearMap.smul_apply, hπ _ j x e]
    split_ifs with c
    · rw [e, c]
    · rw [map_zero, smul_zero]
  · rw [mul_apply, hπ _ j x e]
    split_ifs with c
    · rw [hπ _ j x e, if_neg (c ▸ d.symm)]; rfl
    · exact map_zero _
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, hπ _ j x e, smul_ite, smul_zero, sum_ite_eq, if_pos p, e']

theorem v675756 {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] (M : AddSubmonoid W)
    (a : W →ₗ[ℂ] End ℂ V) (h : ∀ s ∈ M, (minpoly ℂ (a s)).Separable ∧ ∀ s' ∈ M, Commute (a s') (a s)) :
    ∃ s ∈ M, ∀ x, a s x = 0 → ∀ s' ∈ Submodule.span ℂ (M : Set W), a s' x = 0 := by
  obtain ⟨s, m, k⟩ := (measure fun s => finrank ℂ (a s).ker).wf.has_min M ⟨0, zero_mem _⟩
  refine ⟨s, m, fun x e => Submodule.span_le (p := (LinearMap.applyₗ x ∘ₗ a).ker).2 fun s' m' => ?_⟩
  obtain ⟨δ, d1, d2, d3⟩ := w516521 (A := fun z => a (s + z • s') ∘ₗ (a s).range.subtype) (z₀ := 0)
    (fun v φ => by simp only [LinearMap.comp_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]; fun_prop)
    (LinearMap.ker_eq_bot'.2 fun ⟨_, y, rfl⟩ e => Subtype.ext (by
      have := (isSemisimple_of_squarefree_aeval_eq_zero (h s m).1.squarefree
        (minpoly.aeval _ _)).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace 0
      simpa using this.le ((mem_maxGenEigenspace _ _ y).2 ⟨2, by simpa [pow_two] using e⟩)))
  obtain ⟨n, n1, w570428⟩ := ((((d1.continuous.tendsto 0).comp (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))).eventually_ne d2).and
    (Filter.eventually_ne_atTop 0)).exists
  have w066881 := add_mem (nsmul_mem m n) m'
  have := (Submodule.eq_of_le_of_finrank_le (S₁ := (a (n • s + s')).ker) (fun y q => congrArg Subtype.val (d3 _ n1 ⟨_, y, rfl⟩ (by
    rw [show s + (n : ℂ)⁻¹ • s' = (n : ℂ)⁻¹ • (n • s + s') by
      rw [smul_add, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.2 w570428)], map_smul]
    change (n : ℂ)⁻¹ • (a _ * a s) y = 0
    rw [((h s m).2 _ w066881).eq, mul_apply, LinearMap.mem_ker.1 q, map_zero, smul_zero]))) (not_lt.1 (k _ w066881))).ge e
  simpa [e] using this

theorem w123081 (k A : Type) [Field k] [CommRing A] [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] [Algebra k ℂ] :
    ∃ φ : A →ₐ[k] ℂ, ∀ a, IsIntegral k (φ a) := by
  obtain ⟨I, i⟩ := Ideal.exists_maximal A
  letI := Ideal.Quotient.field I
  haveI := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  exact ⟨(IsAlgClosed.lift : (A ⧸ I) →ₐ[k] ℂ).comp (Ideal.Quotient.mkₐ k I), fun a => (IsIntegral.of_finite k (Ideal.Quotient.mkₐ k I a)).map IsAlgClosed.lift⟩
theorem spec (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] {T : Set ℂ} (h : T.Finite) : ∃ (F' : IntermediateField ℚ ℂ) (ψ : ℂ →+ ℂ)
    (A : Subring ℂ), FiniteDimensional ℚ F' ∧ F ≤ F' ∧ (∀ z ∈ F, z ∈ A ∧ ψ z = z) ∧ (∀ z ∈ T, z ∈ A ∧ ψ z ∈ F') ∧
      ∀ a ∈ A, ∀ b ∈ A, ψ (a * b) = ψ a * ψ b := by
  haveI := Algebra.FiniteType.adjoin_of_finite (R := F) h
  obtain ⟨φ, i⟩ := w123081 F (Algebra.adjoin F T)
  obtain ⟨ψ, e⟩ := LinearMap.exists_extend (p := (Algebra.adjoin F T).toSubmodule) φ.toLinearMap
  replace e : ∀ a (m : a ∈ Algebra.adjoin F T), ψ a = φ ⟨a, m⟩ := fun a m => LinearMap.congr_fun e ⟨a, m⟩
  haveI := (h.image ψ).to_subtype
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := ψ '' T) (Set.forall_mem_image.2 fun a m =>
    e a (Algebra.subset_adjoin m) ▸ isIntegral_trans _ (i _))
  refine ⟨F ⊔ .adjoin ℚ (ψ '' T), ψ.toAddMonoidHom, (Algebra.adjoin F T).toSubring, inferInstance, le_sup_left,
    fun z m => ⟨(Algebra.adjoin F T).algebraMap_mem ⟨z, m⟩, (e _ ((Algebra.adjoin F T).algebraMap_mem ⟨z, m⟩)).trans (φ.commutes ⟨z, m⟩)⟩,
    fun z m => ⟨Algebra.subset_adjoin m, (le_sup_right : _ ≤ F ⊔ _) (IntermediateField.subset_adjoin _ _ ⟨z, m, rfl⟩)⟩, fun a p b q => ?_⟩
  change ψ _ = ψ _ * ψ _
  rw [e a p, e b q, e _ (mul_mem p q), ← map_mul]
  rfl
end w581521.w248003.w534253
