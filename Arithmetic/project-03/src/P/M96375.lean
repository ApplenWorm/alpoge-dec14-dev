module
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Ring.Hom.InjSurj

@[expose] public section

open TensorProduct

namespace w729997

theorem w026850 {A S R k : Type*} [CommRing A] [CommRing S]
    [CommRing R] [CommRing k] [Algebra A S] [Algebra A R] [Algebra A k] (ψ : S →ₐ[A] R)
    (hψ : Function.Injective ψ) (g : S) (hg : ∀ r : R, ∃ m : ℕ, ψ g ^ m * r ∈ ψ.range)
    [IsDomain (k ⊗[A] S)] (h0 : (1 : k) ⊗ₜ[A] g ≠ 0)
    (hreg : (1 : k) ⊗ₜ[A] ψ g ∈ nonZeroDivisors (k ⊗[A] R)) : IsDomain (k ⊗[A] R) := by
  let w682062 := Localization.Away (ψ g)
  let : Algebra S w682062 := ((algebraMap R w682062).comp ψ.toRingHom).toAlgebra
  have hS (s : S) : algebraMap S w682062 s = algebraMap R w682062 (ψ s) := rfl
  have : IsScalarTower A S w682062 := IsScalarTower.of_algebraMap_eq fun a => by
    rw [hS, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have : IsLocalization.Away g w682062 := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      rw [hS, map_pow, map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := w682062) (ψ g)).pow n
    · intro z
      obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (ψ g)) z
      have hz' : z * algebraMap R w682062 (ψ g ^ n) = algebraMap R w682062 r := hz
      obtain ⟨m, s, hs⟩ := hg r
      have hs' : ψ s = ψ g ^ m * r := hs
      refine ⟨⟨s, ⟨g ^ (m + n), m + n, rfl⟩⟩, ?_⟩
      change z * algebraMap R w682062 (ψ (g ^ (m + n))) = algebraMap R w682062 (ψ s)
      rw [hs', map_pow, pow_add, map_mul (algebraMap R w682062), mul_left_comm, hz', map_mul]
    · intro x y h
      obtain ⟨⟨_, n, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (ψ g)) h
      refine ⟨⟨g ^ n, n, rfl⟩, hψ ?_⟩
      rw [map_mul, map_mul, map_pow]
      exact hc
  have hle : Submonoid.powers ((1 : k) ⊗ₜ[A] g) ≤ nonZeroDivisors (k ⊗[A] S) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away ((1 : k) ⊗ₜ[A] g)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  let e₁ := IsLocalization.Away.tensorProductEquivTMulRight A k g w682062
  let e₂ := IsLocalization.Away.tensorProductEquivTMulRight A k (ψ g) w682062
  have hinj : Function.Injective
      (algebraMap (k ⊗[A] R) (Localization.Away ((1 : k) ⊗ₜ[A] ψ g))) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr hreg)
  exact Function.Injective.isDomain
    ((e₁.toRingHom.comp e₂.symm.toRingHom).comp
      (algebraMap (k ⊗[A] R) (Localization.Away ((1 : k) ⊗ₜ[A] ψ g))))
    (e₁.injective.comp (e₂.symm.injective.comp hinj))

end w729997
