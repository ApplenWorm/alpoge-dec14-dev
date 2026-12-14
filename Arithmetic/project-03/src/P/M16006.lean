module
public import P.M99738
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

namespace w729997

variable {A B H ι : Type*} [CommRing A] [CommRing B] [CommRing H] [IsDomain H] [Algebra A B]
  [Algebra A H] [Fintype ι] [DecidableEq ι]

theorem w664481 [Algebra.FormallySmooth A B] [Algebra B H]
    [IsScalarTower A B H] (hinj : Function.Injective (algebraMap B H)) (x : ι → B) (u : B)
    (hu : u ≠ 0)
    (hx : (MvPolynomial.aeval (fun i ↦ algebraMap B (Localization.Away u) (x i)) :
      MvPolynomial ι A →ₐ[A] Localization.Away u).toRingHom.Etale)
    (d : ι → Derivation A B H) (w557112 : (Matrix.of fun a j ↦ d a (x j)).det ≠ 0)
    (ω : Ω[B⁄A]) (hω : ∀ a, (d a).liftKaehlerDifferential ω = 0) : ω = 0 := by
  have : IsDomain B := hinj.isDomain (algebraMap B H)
  obtain ⟨bas, w156263⟩ := w255107 (B := A)
    (C := Localization.Away u) _ hx
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers u)
    (fun j ↦ bas.repr (KaehlerDifferential.map A A B (Localization.Away u) ω) j)
  choose b hb using hs
  have key : KaehlerDifferential.map A A B (Localization.Away u) ((s : B) • ω) =
      KaehlerDifferential.map A A B (Localization.Away u)
        (∑ j, b j • KaehlerDifferential.D A B (x j)) := by
    rw [map_smul, ← bas.sum_repr (KaehlerDifferential.map A A B (Localization.Away u) ω),
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, KaehlerDifferential.map_D, ← w156263, ← smul_assoc, ← hb j, algebraMap_smul]
  obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers u) key
  rw [Submonoid.smul_def, Submonoid.smul_def] at ht
  have hw : (fun j ↦ algebraMap B H ((t : B) * b j)) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero w557112 (funext fun a ↦ ?_)
    have := congrArg (d a).liftKaehlerDifferential ht
    simp only [map_smul, hω, Finset.smul_sum, map_sum,
      Derivation.liftKaehlerDifferential_comp_D, smul_smul, Algebra.smul_def, map_mul] at this
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this.symm
  have w082701 : ((t : B) * s) • ω = 0 := by
    rw [mul_smul, ht, Finset.smul_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_smul, hinj.eq_iff.mp ((congrFun hw j).trans (map_zero _).symm), zero_smul]
  have w713276 : ((t : B) * s) ≠ 0 := by
    obtain ⟨_, m, rfl⟩ := t
    obtain ⟨_, n, rfl⟩ := s
    exact mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hu)
  exact (Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero' w713276)) (w082701.trans (smul_zero _).symm)

theorem w086239 {Θ : Type*} [Algebra.FormallySmooth A B]
    (φ : B →ₐ[A] H) (hφ : Function.Injective φ) (θ : Θ → B) (W : (ι → Θ) → B)
    (d : ι → Derivation A H H) (c : H)
    (hW : ∀ f, φ (W f) = c * (Matrix.of fun a j ↦ d a (φ (θ (f j)))).det)
    (f₀ : ι → Θ) (hf₀ : W f₀ ≠ 0) (u : B) (hu : u ≠ 0)
    (hx : (MvPolynomial.aeval (fun i ↦ algebraMap B (Localization.Away u) (θ (f₀ i))) :
      MvPolynomial ι A →ₐ[A] Localization.Away u).toRingHom.Etale) (f : ι → Θ) (a : Θ) :
    W f • KaehlerDifferential.D A B (θ a) =
      ∑ i, W (Function.update f i a) • KaehlerDifferential.D A B (θ (f i)) := by
  let : Algebra B H := φ.toRingHom.toAlgebra
  have : IsScalarTower A B H := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  let d' : ι → Derivation A B H := fun i ↦ (d i).compAlgebraMap B
  set M : Matrix ι ι H := Matrix.of fun a' j ↦ d a' (φ (θ (f j))) with hM
  set v : ι → H := fun a' ↦ d a' (φ (θ a))
  have w500772 (i : ι) :
      (Matrix.of fun a' j ↦ d a' (φ (θ (Function.update f i a j)))) = M.updateCol i v := by
    ext a' j
    by_cases h : j = i
    · subst h; simp [M, v]
    · simp [M, v, h]
  have w557112 : (Matrix.of fun a' j ↦ d' a' (θ (f₀ j))).det ≠ 0 := by
    intro h0
    exact hf₀ (hφ (by rw [hW, map_zero]; exact mul_eq_zero_of_right c h0))
  rw [← sub_eq_zero]
  refine w664481 (H := H) hφ (fun j ↦ θ (f₀ j)) u hu hx d' w557112 _
    fun a' ↦ ?_
  have w652731 : ∑ i, d a' (φ (θ (f i))) * (M.updateCol i v).det = M.det * d a' (φ (θ a)) := by
    simpa [Matrix.mulVec, dotProduct, Matrix.cramer_apply, M, v] using
      congrFun (Matrix.mulVec_cramer M v) a'
  simp only [map_sub, map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  simp only [d', Derivation.compAlgebraMap_apply, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, hW, w500772]
  rw [sub_eq_zero, ← hM, mul_assoc, ← w652731, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end w729997
