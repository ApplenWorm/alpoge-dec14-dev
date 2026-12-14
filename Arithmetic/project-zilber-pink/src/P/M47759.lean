module

public import P.M80787

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
universe u

section act
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ]

theorem w216599 (f : μ → ι) (t : Matrix μ ι R) (h₁ : ∀ k, t k (f k) = 1)
    (h₀ : ∀ k i, i ≠ f k → t k i = 0)
    (x : ι → W) : v089970 W t x = fun k => x (f k) := by
  funext k
  rw [w830422, Finset.sum_eq_single (f k) (fun i _ hi => by rw [h₀ k i hi, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), h₁, one_smul]

end act

namespace v747052.Sub
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem w998530 {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Sub.ext h

theorem w432579 {A B : M.Sub ι} : A ≤ B ↔ ∀ x, x ∈ A.1 → x ∈ B.1 := Iff.rfl

theorem v900321 (x : ι → M.W) : x ∈ (⊤ : M.Sub ι).1 := by
  rw [Sub.v909321]; exact Submodule.mem_top

theorem v860310 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := by
  rw [Sub.v254729, Submodule.mem_bot]

theorem v695908 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊓ B).1 ↔ x ∈ A.1 ∧ x ∈ B.1 := Iff.rfl

theorem v041526 {A B : M.Sub ι} {x : ι → M.W} :
    x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x := by
  rw [Sub.v836936, Submodule.mem_sup]

theorem v750146 {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} :
    A.map t ≤ B ↔ A ≤ B.v663963 t :=
  Sub.w122697

theorem w583701 {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) :
    A.map (c • t) = A.map t := by
  obtain ⟨u, rfl⟩ := hc
  ext y
  rw [Sub.v501117, Sub.v501117]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(u : R) • x, A.1.smul_mem _ hx, by rw [w744018, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨((u⁻¹ : Rˣ) : R) • x, A.1.smul_mem _ hx, ?_⟩
    rw [w744018, map_smul, smul_smul, Units.mul_inv, one_smul]

theorem w956577 {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (B : M.Sub κ) :
    B.v663963 (c • t) = B.v663963 t := by
  obtain ⟨u, rfl⟩ := hc
  ext x
  rw [Sub.v205885, Sub.v205885, w744018]
  refine ⟨fun h => ?_, fun h => B.1.smul_mem _ h⟩
  have := B.1.smul_mem ((u⁻¹ : Rˣ) : R) h
  rwa [smul_smul, Units.inv_mul, one_smul] at this

omit [Fintype ι] in
theorem w791961 [IsEmpty ι] (A B : M.Sub ι) : A = B :=
  Sub.ext fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true A.1.zero_mem B.1.zero_mem

end v747052.Sub

end w357961
