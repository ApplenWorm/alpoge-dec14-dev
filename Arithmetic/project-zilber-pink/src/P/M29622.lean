module
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

open TensorProduct

namespace w729997

private lemma w160246 {A M M' : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [AddCommGroup M'] [Module A M'] (S : Submonoid A) (f : M →ₗ[A] M')
    [IsLocalizedModule S f] (hS : ∀ s : S, Function.Bijective fun m : M ↦ (s : A) • m) :
    Function.Bijective f := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := S) hxy
    exact (hS c).1 (by simpa [Submonoid.smul_def] using hc)
  · obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj S f y
    obtain ⟨m', rfl⟩ := (hS s).2 m
    refine ⟨m', ?_⟩
    have hu := (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units f s)
    apply hu.1
    simp only [Module.algebraMap_end_apply] at hms ⊢
    rw [← map_smul]
    exact hms.symm.trans (by simp [Submonoid.smul_def])

theorem w306460 {A R R' k : Type*} [CommRing A] [CommRing R]
    [CommRing R'] [CommRing k] [Algebra A R] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R']
    [Algebra A k] (a : A) [IsLocalization.Away (algebraMap A R a) R']
    (ha : IsUnit (algebraMap A k a)) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom A R R') :
      k ⊗[A] R →ₐ[k] k ⊗[A] R') := by
  let g : R →ₗ[A] R' := (IsScalarTower.toAlgHom A R R').toLinearMap
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid R (Submonoid.powers a)) R' := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    infer_instance
  have : IsLocalizedModule (Submonoid.powers a) g :=
    isLocalizedModule_iff_isLocalization.mpr hloc
  have hunit : IsUnit (algebraMap A (R ⊗[A] k) a) := by
    rw [← (Algebra.TensorProduct.includeRight : k →ₐ[A] R ⊗[A] k).commutes a]
    exact ha.map _
  have h1 : Function.Bijective (AlgebraTensorModule.rTensor A k g) := by
    refine w160246 (Submonoid.powers a) _ fun ⟨s, hs⟩ ↦ ?_
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hs
    have hu : IsUnit (algebraMap A (R ⊗[A] k) (a ^ n)) := by
      rw [map_pow]
      exact hunit.pow n
    convert hu.unit.mulLeft_bijective using 1
    funext z
    simp [Algebra.smul_def]
  have h2 : ⇑(Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom A R R')) =
      TensorProduct.comm A R' k ∘ AlgebraTensorModule.rTensor A k g ∘ TensorProduct.comm A k R := by
    funext x
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp [g]
    | add x y hx hy => simp_all
  rw [h2]
  exact (TensorProduct.comm A R' k).bijective.comp (h1.comp (TensorProduct.comm A k R).bijective)

end w729997
