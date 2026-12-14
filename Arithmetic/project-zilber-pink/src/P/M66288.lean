import P.M25467

set_option autoImplicit false
noncomputable section
namespace w581521.w568236
open Matrix TensorProduct MvPolynomial
variable {R B κ : Type} [CommRing R] [CommRing B] [Fintype κ] {p : ℕ} {V : ValuationSubring ℂ}

theorem w420516 [Algebra R B] [Algebra R ℂ] (p0 : p ≠ 0) (e : (Localization.awayMap (algebraMap R B) p).Etale) :
    Algebra.FormallyUnramified ℂ (ℂ ⊗[R] B) := Algebra.FormallyUnramified.iff_comp_injective.2 fun A _ _ I i f g s => by
  have u : ∀ f : ℂ ⊗[R] B →ₐ[ℂ] A, IsUnit ((f.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom) (algebraMap R B p)) :=
    fun f => by simpa only [map_natCast] using (Nat.cast_ne_zero.2 p0 : (p : ℂ) ≠ 0).isUnit.map (algebraMap ℂ A)
  algebraize [Localization.awayMap (algebraMap R B) p]
  let _ := ((Localization.awayLift _ _ (u f)).comp (Localization.awayMap (algebraMap R B) p)).toAlgebra
  have := Algebra.FormallyUnramified.comp_injective (R := Localization.Away (p : R)) I i
    (a₁ := ⟨Localization.awayLift _ _ (u f), fun _ => rfl⟩) (a₂ := ⟨Localization.awayLift _ _ (u g), fun r => DFunLike.congr_fun
      (IsLocalization.ringHom_ext (.powers (p : R)) (j := (Localization.awayLift _ _ (u g)).comp (Localization.awayMap _ _))
        (k := (Localization.awayLift _ _ (u f)).comp (Localization.awayMap _ _)) (RingHom.ext fun r => by
          simp [Localization.awayMap, IsLocalization.Away.map, Localization.awayLift, ← Algebra.TensorProduct.algebraMap_apply',
            IsScalarTower.algebraMap_apply R ℂ (ℂ ⊗[R] B), -Algebra.TensorProduct.algebraMap_apply])) r⟩)
    (AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (.powers (algebraMap R B p)) (RingHom.ext fun b => by
      simpa [Localization.awayLift] using DFunLike.congr_fun s (1 ⊗ₜ b))))
  refine AlgHom.ext fun y => y.induction_on (motive := fun y => f y = g y) (by simp) (fun c b => ?_) fun y z a b => by
    rw [map_add, map_add, a, b]
  rw [tmul_eq_smul_one_tmul, map_smul, map_smul]
  congr 1
  simpa [Localization.awayLift] using DFunLike.congr_fun this (algebraMap B _ b)
theorem w269196 [IsDomain R] (ι : R →+* B) (p0 : p ≠ 0) (f : ι.Finite) (e : (Localization.awayMap ι p).Etale) :
    ∃ h ≠ 0, ∃ Δ : (κ → B) → MvPolynomial κ R, ∀ x : R →+* V, x h ≠ 0 → ∃ (K : Type) (_ : Fintype K) (z : K → B →+* V),
      Function.Injective z ∧ (∀ x', x'.comp ι = x ↔ ∃ k, z k = x') ∧
        ∀ β, map x (Δ β) = ∏ k, C (x h) * ∑ q, C (z k (β q)) * X q := by
  classical
  algebraize [ι]
  obtain ⟨n, v, w573381⟩ := Module.Finite.exists_fin (R := R) (M := B)
  obtain ⟨s, li, ha⟩ := exists_maximal_linearIndepOn R v
  choose a a0 ha using fun i => show ∃ a : R, a ≠ 0 ∧ a • v i ∈ Submodule.span R (v '' s) from
    (em (i ∈ s)).elim (fun m => ⟨1, one_ne_zero, Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, m, rfl⟩)⟩) (ha i)
  rw [Set.image_eq_range] at ha
  obtain ⟨l, l1⟩ : ∃ l : B →ₗ[R] s →₀ R, ∀ b, ∑ i, l b i • v i = (∏ i, a i) • b :=
    have k : ⊤ ≤ (Submodule.span R (Set.range fun i : s => v i)).comap (LinearMap.lsmul R B (∏ i, a i)) :=
      w573381.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => Submodule.mem_comap.2 (by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), LinearMap.lsmul_apply, mul_smul]
        exact Submodule.smul_mem _ _ (ha i))))
    ⟨li.repr.comp ((LinearMap.lsmul R B (∏ i, a i)).codRestrict _ fun b => k trivial), fun b =>
      (Finsupp.sum_fintype _ (fun (i : s) (c : R) => c • v i) (by simp)).symm.trans (li.linearCombination_repr ⟨_, k trivial⟩)⟩
  refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.2 fun i _ => a0 i, fun β => (of fun i j : s => ∑ q, C (l (β q * v j) i) * X q).det,
    fun x x0 => ?_⟩
  generalize ∏ i, a i = h at l1 x0
  have w079641 : ∀ i j : s, l (v j) i = if i = j then h else 0 := fun i j =>
    Fintype.linearIndependent_iffₛ.1 li _ (fun i => if i = j then h else 0) (by simp [l1]) i
  let _ := (V.subtype.comp x).toAlgebra
  have := w420516 (R := R) (B := B) p0 e
  have := Algebra.FormallyEtale.of_formallyUnramified_of_field ℂ (ℂ ⊗[R] B)
  have : IsArtinianRing (ℂ ⊗[R] B) := .of_finite ℂ _
  have := Fintype.ofFinite (PrimeSpectrum (ℂ ⊗[R] B))
  have Θ := Algebra.FormallyEtale.equivPiOfIsSepClosed ℂ (ℂ ⊗[R] B)
  have h0 : algebraMap R ℂ h ≠ 0 := fun c => x0 (Subtype.ext c)
  have t : ∀ b, ∑ i, algebraMap R ℂ (l b i) • ((1 : ℂ) ⊗ₜ[R] v i) = algebraMap R ℂ h • ((1 : ℂ) ⊗ₜ[R] b) := fun b => by
    simp only [algebraMap_smul, ← tmul_smul, ← tmul_sum, l1]
  let b := Module.Basis.mk (R := ℂ) (v := fun i : s => (1 : ℂ) ⊗ₜ[R] v i) (Fintype.linearIndependent_iff.2 fun c o i => by
      simpa [w079641, apply_ite (algebraMap R ℂ), h0] using congrArg (LinearMap.liftBaseChange ℂ
        (Algebra.linearMap R ℂ ∘ₗ Finsupp.lapply i ∘ₗ l)) o) fun y _ => by
    induction y with
    | add y z a b => exact add_mem (a trivial) (b trivial)
    | tmul c y =>
      rw [tmul_eq_smul_one_tmul]
      exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ h0).1 (t y ▸ sum_mem fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  let b' := (Pi.basisFun ℂ _).map Θ.symm.toLinearEquiv
  let w := fun k => (((Pi.evalAlgHom ℂ _ k).comp Θ.toAlgHom).restrictScalars R).comp Algebra.TensorProduct.includeRight
  have w821038 : ∀ k i, b'.toMatrix b k i = w k (v i) := fun k i => by simp [b, b', w, Module.Basis.toMatrix_apply]
  have m : ∀ k y, w k y ∈ V := fun k y => by
    let _ := x.toAlgebra
    have := IsScalarTower.of_algebraMap_eq' (R := R) (S := V) (A := ℂ) rfl
    obtain ⟨c, o⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (((Algebra.IsIntegral.isIntegral (R := R) y).map (w k)).tower_top (A := V))
    exact o ▸ c.2
  refine ⟨_, this, fun k => (w k).toRingHom.codRestrict V (m k), fun k k' o => by_contra fun c => ?_, fun x' => ⟨fun o => ?_,
    fun ⟨k, o⟩ => o ▸ RingHom.ext fun r => Subtype.ext ((w k).commutes r)⟩, fun β => map_injective _ V.subtype_injective ?_⟩
  · have := congrArg (· ᵥ* b.toMatrix b') (show b'.toMatrix b k = b'.toMatrix b k' from funext fun i => by
      rw [w821038, w821038]; exact congrArg Subtype.val (DFunLike.congr_fun o _))
    simpa [← mul_apply_eq_vecMul, one_apply, Ne.symm c] using congrFun this k
  · obtain ⟨k, hk⟩ := AlgHom.eq_piEvalAlgHom ((Algebra.TensorProduct.lift (.id ℂ ℂ) ⟨V.subtype.comp x', fun r =>
      congrArg Subtype.val (DFunLike.congr_fun o r)⟩ fun _ _ => .all _ _).comp Θ.symm.toAlgHom)
    exact ⟨k, RingHom.ext fun y => Subtype.ext (by simpa [w] using! (DFunLike.congr_fun hk (Θ (1 ⊗ₜ y))).symm)⟩
  have w674330 := congrArg (Matrix.map · (C (σ := κ))) (b.toMatrix_mul_toMatrix_flip b')
  have w399631 := congrArg (Matrix.map · (C (σ := κ))) (b'.toMatrix_mul_toMatrix_flip b)
  simp only [Matrix.map_mul, Matrix.map_one _ C_0 C_1] at w674330 w399631
  rw [map_prod, ← det_diagonal, ← det_conj_of_mul_eq_one w674330 w399631, MvPolynomial.map_map, RingHom.map_det, Matrix.mul_assoc,
    ← Matrix.one_mul (RingHom.mapMatrix _ _), ← w674330, Matrix.mul_assoc]
  congr 2
  refine Matrix.ext fun k j => ?_
  have := fun q => congrArg (fun y => (C (w k y) : MvPolynomial κ ℂ) * X q) (l1 (β q * v j))
  simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, Finset.sum_mul] at this
  simp only [diagonal_mul, mul_apply (M := (b'.toMatrix b).map _), map_apply, w821038, RingHom.mapMatrix_apply, of_apply, map_sum,
    map_mul, map_C, map_X, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ((Finset.sum_congr rfl fun i _ => ?_).trans (this q)).trans ?_
  · exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  · exact (mul_assoc _ _ _).trans ((congrArg _ (mul_right_comm _ _ _)).trans (mul_assoc _ _ _).symm)

end w581521.w568236
