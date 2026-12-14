module
public import P.M50270
public import Mathlib.RingTheory.Localization.BaseChange

public section

noncomputable section

namespace w439130.w611278.w141474

open w439130.v587466 TensorProduct

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private def w684558 (y : ι → K) (c : ι) : Submonoid (w667821 B y c) :=
  Submonoid.closure (Set.range fun a => (⟨y a / y c, w834210 y a c⟩ : w667821 B y c))

private theorem w968582 {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) {z : K}
    (hz : z ∈ w208618 B y) : ∃ s ∈ w684558 (B := B) y c, (s : K) * z ∈ w667821 B y c := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    refine ⟨⟨y b / y c, w834210 y b c⟩, Submonoid.subset_closure ⟨b, rfl⟩, ?_⟩
    convert w834210 (B := B) y a c using 1
    field_simp [hy b, hy c]
  | algebraMap b =>
    exact ⟨1, one_mem _, by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', mul_mem hs hs', ?_⟩
    convert add_mem (mul_mem s'.2 h) (mul_mem s.2 h') using 1
    push_cast
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', mul_mem hs hs', ?_⟩
    convert mul_mem h h' using 1
    push_cast
    ring

private theorem w751941 {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) :
    let := (w950279 B y c).toAlgebra
    IsLocalization (w684558 (B := B) y c) (w208618 B y) := by
  let := (w950279 B y c).toAlgebra
  refine ⟨⟨fun s => ?_, fun z => ?_, fun {u v} h => ?_⟩⟩
  · have hle : w684558 (B := B) y c ≤
        (IsUnit.submonoid (w208618 B y)).comap (algebraMap (w667821 B y c) (w208618 B y)) := by
      refine Submonoid.closure_le.2 ?_
      rintro _ ⟨a, rfl⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨y c / y a, w106943 B y c a⟩, Subtype.ext ?_⟩
      change y a / y c * (y c / y a) = 1
      field_simp [hy a, hy c]
    exact hle s.2
  · obtain ⟨s, hs, h⟩ := w968582 hy c z.2
    refine ⟨(⟨_, h⟩, ⟨s, hs⟩), Subtype.ext ?_⟩
    change (z : K) * s = s * z
    ring
  · exact ⟨1, by rw [Subalgebra.inclusion_injective _ h]⟩

theorem w764161 : w925967 := by
  intro B K ι T _ _ _ _ _ y hy hr c
  let := (w950279 B y c).toAlgebra
  have : IsScalarTower B (w667821 B y c) (w208618 B y) :=
    .of_algebraMap_eq fun b => ((w950279 B y c).commutes b).symm
  have := w751941 (B := B) hy c
  let : Algebra (T ⊗[B] w667821 B y c) (T ⊗[B] w208618 B y) :=
    (Algebra.TensorProduct.map (AlgHom.id T T) (w950279 B y c)).toAlgebra
  have : IsScalarTower T (T ⊗[B] w667821 B y c) (T ⊗[B] w208618 B y) :=
    .of_algebraMap_eq fun t => by simp [RingHom.algebraMap_toAlgebra]
  have := IsLocalization.tensorProduct_tensorProduct_right B T (w684558 (B := B) y c)
    (w208618 B y) (by ext; simp [RingHom.algebraMap_toAlgebra])
  refine IsLocalization.injective (T ⊗[B] w208618 B y) (M := (w684558 y c).map
    (Algebra.TensorProduct.includeRight (R := B) (A := T))) ?_
  refine Submonoid.map_le_iff_le_comap.2 (Submonoid.closure_le.2 ?_)
  rintro _ ⟨a, rfl⟩
  exact hr a c

end w439130.w611278.w141474
