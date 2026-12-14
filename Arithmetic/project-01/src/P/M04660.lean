import Mathlib
set_option autoImplicit false

namespace w675311.w931614
open TensorProduct Polynomial
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem w857491 (w : A) : (LinearIndependent K fun n : ℕ => w ^ n) ↔ Transcendental K w := by
  have := linearIndependent_powers_iff_aeval (Algebra.lmul K A w) (1 : A)
  simp only [← map_pow, aeval_algHom_apply] at this
  simpa [transcendental_iff] using this

theorem v163401 {t : A} (h : Transcendental K t) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (ρ : A →ₐ[K] Ω), Transcendental K (ρ t) := by
  obtain ⟨P, _, e⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective (f := (aeval t : K[X] →ₐ[K] A).toRingHom)
    (transcendental_iff_injective.1 h) ⊥ (by rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl)
  refine ⟨P.ResidueField, inferInstance, inferInstance, IsScalarTower.toAlgHom K A _, transcendental_iff.2 fun p z => ?_⟩
  rw [aeval_algHom_apply] at z
  exact e.le ((Ideal.algebraMap_residueField_eq_zero (I := P)).1 z)

theorem v456095 {L : Type} [Field L] [Algebra K L] {w : L} (h : Transcendental K w) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra L Ω) (j : L →+* Ω),
    (∀ c : K, j (algebraMap K L c) = algebraMap L Ω (algebraMap K L c)) ∧ Transcendental L (j w) := by
  have b : LinearIndependent L fun n : ℕ => ((1 : L) ⊗ₜ[K] w) ^ n := by
    simpa only [Algebra.TensorProduct.tmul_pow, one_pow] using Module.Flat.linearIndependent_one_tmul (S := L) ((w857491 w).2 h)
  obtain ⟨Ω, _, _, ρ, t⟩ := v163401 ((w857491 _).1 b)
  refine ⟨Ω, inferInstance, inferInstance, ρ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := L)).toRingHom, fun c => ?_, t⟩
  rw [← ρ.commutes, ← IsScalarTower.algebraMap_apply K L (L ⊗[K] L)]
  exact congrArg ρ (AlgHom.commutes _ c)

theorem v152324 {L Ω : Type} [Field L] [Field Ω] {r : ℕ} (i j : L →+* Ω) {M : Matrix (Fin r) (Fin r) L} (h : M.det ≠ 0) :
    ∃ g : Matrix (Fin r) (Fin r) Ω, g.det ≠ 0 ∧ ∀ (c : L) (ν v : Fin r → L), (∀ a, j (ν a) = i (ν a)) → v = c • M.mulVec ν →
      ∃ c' : Ω, (fun u => j (v u)) = c' • g.mulVec fun u => i (v u) := by
  have d : ∀ f : L →+* Ω, IsUnit (M.map f).det := fun f => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (IsUnit.mk0 _ h).map f
  have e : ∀ (f : L →+* Ω) (c : L) (ν : Fin r → L), (fun u => f ((c • M.mulVec ν) u)) = f c • (M.map f).mulVec (f ∘ ν) := fun f c ν => funext fun u => by
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, RingHom.map_mulVec]
  refine ⟨M.map j * (M.map i)⁻¹, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact ((d j).mul (Matrix.isUnit_nonsing_inv_det _ (d i))).ne_zero
  · rintro c ν _ q rfl
    refine ⟨j c / i c, ?_⟩
    rw [e, e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right _ _ (d i), smul_smul, show j ∘ ν = i ∘ ν from funext q]
    by_cases z : c = 0
    · simp [z]
    · rw [div_mul_cancel₀ _ ((map_ne_zero i).2 z)]

theorem v105279 {k E L Ω : Type} [Field k] [Field E] [Field L] [Field Ω] [Algebra k E] [Algebra E Ω] [Algebra L Ω] (δ : Derivation L Ω Ω)
    (h : ∀ c : k, δ (algebraMap E Ω (algebraMap k E c)) = 0) (f : Ω →ₗ[E] E) : ∃ D : Derivation k E E, ∀ e, D e = f (δ (algebraMap E Ω e)) := by
  have m : ∀ a b, f (δ (algebraMap E Ω (a * b))) = a • f (δ (algebraMap E Ω b)) + b • f (δ (algebraMap E Ω a)) := fun a b => by
    rw [map_mul, Derivation.leibniz, algebraMap_smul, algebraMap_smul, map_add, map_smul, map_smul]
  refine ⟨Derivation.mk' ⟨⟨fun e => f (δ (algebraMap E Ω e)), fun a b => by simp only [map_add]⟩, fun c e => ?_⟩ m, fun _ => rfl⟩
  show f (δ (algebraMap E Ω (c • e))) = c • f (δ (algebraMap E Ω e))
  rw [Algebra.smul_def, m, h, map_zero, smul_zero, add_zero, algebraMap_smul]

end w675311.w931614
