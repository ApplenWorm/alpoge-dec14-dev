import Mathlib
import P.M33870

namespace v648205

namespace w507089

open NumberField

private theorem w721768 {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (b : Module.Basis ι R S) (I : Ideal R) {z : S} (hz : z ∈ I.map (algebraMap R S)) (i : ι) :
    b.repr z i ∈ I := by
  have hz' : z ∈ I • (⊤ : Submodule R S) := by
    rw [Ideal.smul_top_eq_map]
    exact hz
  refine Submodule.smul_induction_on (p := fun z => b.repr z i ∈ I) hz' ?_ ?_
  · intro r hr n _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ hr
  · intro x y hx hy
    rw [map_add, Finsupp.add_apply]
    exact I.add_mem hx hy

private theorem w735569 {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S] (I : Ideal R) {y : S}
    (h : y - 1 ∈ I.map (algebraMap R S)) : Algebra.norm R y - 1 ∈ I := by
  classical
  let b := Module.Free.chooseBasis R S
  rw [← Ideal.Quotient.eq, Algebra.norm_eq_matrix_det b, RingHom.map_det, map_one]
  have hM : (Ideal.Quotient.mk I).mapMatrix (Algebra.leftMulMatrix b y) = 1 := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Matrix.one_apply]
    have key := w721768 b I (Ideal.mul_mem_right (b j) _ h) i
    rw [sub_mul, one_mul, map_sub, Finsupp.sub_apply, b.repr_self, Finsupp.single_apply,
      ← Ideal.Quotient.eq] at key
    rw [key]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  rw [hM, Matrix.det_one]

theorem w228202 {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (m : Ideal (𝓞 K)) {a : 𝓞 E} (h : a - 1 ∈ m.map (algebraMap (𝓞 K) (𝓞 E))) :
    Algebra.intNorm (𝓞 K) (𝓞 E) a - 1 ∈ m := by
  classical
  apply Ideal.mem_of_localization_maximal
  intro P hP
  let w765278 := Localization.AtPrime P
  let w467740 := Localization (Algebra.algebraMapSubmonoid (𝓞 E) P.primeCompl)
  rw [map_sub, map_one,
    Algebra.intNorm_eq_of_isLocalization (Aₘ := w765278) (Bₘ := w467740) P.primeCompl a,
    Algebra.intNorm_eq_norm]
  apply w735569
  have h' := Ideal.mem_map_of_mem (algebraMap (𝓞 E) w467740) h
  rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq (𝓞 K) w765278 w467740,
    ← Ideal.map_map, map_sub, map_one] at h'

end w507089

end v648205
