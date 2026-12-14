module
public import P.M10082
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open w439130.v587466 TensorProduct

variable {A B K ι : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (c : ι)

private theorem w200736 {t : K} (ht : t ∈ w667821 A y c) : t ∈ w667821 B y c := by
  refine (Subalgebra.mem_restrictScalars A).1 (Algebra.adjoin_le ?_ ht)
  rintro _ ⟨a, rfl⟩
  exact (Subalgebra.mem_restrictScalars _).2 (w834210 y a c)

private abbrev w143665 : Algebra (w667821 A y c) (w667821 B y c) :=
  ((w667821 A y c).val.toRingHom.codRestrict (w667821 B y c)
    fun t => w200736 y c t.2).toAlgebra

attribute [local instance] w143665

private theorem w060539 (t : w667821 A y c) :
    ((algebraMap (w667821 A y c) (w667821 B y c) t : w667821 B y c) : K) = t :=
  RingHom.codRestrict_apply _ _ _ t

private instance : IsScalarTower A (w667821 A y c) (w667821 B y c) :=
  IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext (by simp [w060539])

private theorem w968582 {z : K} (hz : z ∈ w667821 B y c) :
    ∃ m ∈ M, algebraMap A K m * z ∈ w667821 A y c := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨1, M.one_mem, by simpa using w834210 y a c⟩
  | algebraMap b =>
    obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M b
    refine ⟨m, m.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply A B K, ← map_mul, mul_comm, h,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  | add x z _ _ hx hz =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hz⟩ := hz
    refine ⟨m * n, M.mul_mem hm hn, ?_⟩
    have h : algebraMap A K (m * n) * (x + z) =
        algebraMap A K n * (algebraMap A K m * x) + algebraMap A K m * (algebraMap A K n * z) := by
      rw [map_mul]; ring
    rw [h]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ n) hx)
      (mul_mem (Subalgebra.algebraMap_mem _ m) hz)
  | mul x z _ _ hx hz =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hz⟩ := hz
    refine ⟨m * n, M.mul_mem hm hn, ?_⟩
    have h : algebraMap A K (m * n) * (x * z) = algebraMap A K m * x * (algebraMap A K n * z) := by
      rw [map_mul]; ring
    rw [h]
    exact mul_mem hx hz

private theorem w948239 :
    IsLocalization (Algebra.algebraMapSubmonoid (w667821 A y c) M) (w667821 B y c) := by
  refine (isLocalization_iff _ _).mpr ⟨?_, fun z => ?_, fun {s t} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, m, hm, rfl⟩
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B]
    exact (IsLocalization.map_units B ⟨m, hm⟩).map _
  · obtain ⟨m, hm, h⟩ := w968582 M y c z.2
    exact ⟨⟨⟨_, h⟩, ⟨_, m, hm, rfl⟩⟩, Subtype.ext (by simp [w060539, mul_comm])⟩
  · have h' := congrArg Subtype.val h
    rw [w060539, w060539] at h'
    rw [OneMemClass.coe_one, one_mul, one_mul]
    exact Subtype.ext h'

theorem w657479 : w145729 := by
  intro A B K ι _ _ _ _ _ _ _ M _ y c
  have := w948239 (B := B) M y c
  have : Algebra.IsPushout A B (w667821 A y c) (w667821 B y c) :=
    (Algebra.isPushout_of_isLocalization M B _ _).symm
  exact ⟨Algebra.IsPushout.equiv _ _ _ _, fun t => by
    simp [Algebra.IsPushout.equiv_tmul, w060539]⟩

end w439130.w611278.w141474
