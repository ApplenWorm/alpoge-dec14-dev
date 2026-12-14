module
public import Mathlib

@[expose] public section

open scoped TensorProduct
noncomputable section
namespace w357961.w080701.w669686
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def v405171 (K P : Type) [Field K] [CommRing P] [Algebra K P] : Prop :=
  ∀ p : P, (∀ φ : P →ₐ[K] K, φ p = 0) → p = 0

def push (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : P ⊗[K] A →ₐ[K] R ⊗[K] A :=
  Algebra.TensorProduct.map φ (AlgHom.id K A)

@[simp] theorem w118101 (φ : P →ₐ[K] R) (p : P) (a : A) : push A φ (p ⊗ₜ a) = φ p ⊗ₜ a := rfl

section Contract
variable {M : Type} [AddCommGroup M] [Module K M]

def v606587 (P : Type) [CommRing P] [Algebra K P] (f : Module.Dual K M) : P ⊗[K] M →ₗ[P] P :=
  (TensorProduct.AlgebraTensorModule.rid K P P).toLinearMap ∘ₗ LinearMap.baseChange P f

@[simp] theorem w071362 (f : Module.Dual K M) (p : P) (x : M) : v606587 P f (p ⊗ₜ x) = f x • p := by
  simp [v606587]

theorem w948019 {z : P ⊗[K] M} (h : ∀ f : Module.Dual K M, v606587 P f z = 0) : z = 0 := by
  let b := Module.Free.chooseBasis K M
  refine (Algebra.TensorProduct.basis P b).forall_coord_eq_zero_iff.mp fun i => ?_
  rw [← h (b.coord i)]
  clear h
  induction z with
  | tmul p x => simp [Algebra.TensorProduct.basis_repr_tmul, Algebra.smul_def, mul_comm]
  | add u v hu w573381 => simp only [map_add, hu, w573381]
end Contract

theorem w781531 (φ : P →ₐ[K] R) (f : Module.Dual K A) (z : P ⊗[K] A) :
    v606587 R f (push A φ z) = φ (v606587 P f z) := by
  induction z with
  | tmul p a => simp
  | add u v hu w573381 => simp only [map_add, hu, w573381]

theorem v405171.ext (hP : v405171 K P) {z z' : P ⊗[K] A} (h : ∀ φ : P →ₐ[K] K, push A φ z = push A φ z') : z = z' := by
  refine sub_eq_zero.mp (w948019 fun f => hP _ fun φ => ?_)
  rw [← w781531, map_sub, h, sub_self, map_zero]

def den (K : Type) [Field K] : MvPolynomial (Fin 4) K := MvPolynomial.X 0 * MvPolynomial.X 1

theorem v037104 : den K ≠ 0 :=
  mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)

abbrev v893965 (K : Type) [Field K] : Type := Localization.Away (den K)

def v779970 (x : Fin 4 → R) (h : IsUnit (x 0 * x 1)) : v893965 K →ₐ[K] R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (den K)) (f := MvPolynomial.aeval x)
    (by rintro ⟨_, n, rfl⟩; simpa [den] using h.pow n)

theorem w901518 (x : Fin 4 → R) (h : IsUnit (x 0 * x 1)) (p : MvPolynomial (Fin 4) K) :
    v779970 x h (algebraMap _ (v893965 K) p) = MvPolynomial.aeval x p := by
  simp [v779970]

theorem w860632 [Infinite K] : v405171 K (v893965 K) := by
  intro p hp
  obtain ⟨⟨q, _, n, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (den K)) p
  dsimp only at hp
  suffices q = 0 by simp [this]
  refine mul_left_cancel₀ v037104 (MvPolynomial.funext fun x => ?_)
  by_cases hx : x 0 * x 1 = 0
  · simp [den, hx]
  have e := congrArg (v779970 x (isUnit_iff_ne_zero.mpr hx)) (IsLocalization.mk'_spec (v893965 K) q
    ⟨den K ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩)
  rw [map_mul, hp, zero_mul, w901518] at e
  have hq : MvPolynomial.eval x q = 0 := e.symm
  simp [hq]

theorem w278811 (s t : Rˣ) (a b : R) : ∃ (φ : v893965 K →ₐ[K] R) (s' t' : (v893965 K)ˣ) (a' b' : v893965 K),
    Units.map (φ : v893965 K →* R) s' = s ∧ Units.map (φ : v893965 K →* R) t' = t ∧ φ a' = a ∧ φ b' = b := by
  have hu : IsUnit (algebraMap (MvPolynomial (Fin 4) K) (v893965 K) (.X 0) *
      algebraMap (MvPolynomial (Fin 4) K) (v893965 K) (.X 1)) := by
    simpa [den] using IsLocalization.Away.algebraMap_isUnit (S := v893965 K) (den K)
  refine ⟨v779970 ![(s : R), t, a, b] (s * t).isUnit, (isUnit_of_mul_isUnit_left hu).unit,
    (isUnit_of_mul_isUnit_right hu).unit, algebraMap (MvPolynomial (Fin 4) K) _ (.X 2),
    algebraMap (MvPolynomial (Fin 4) K) _ (.X 3), ?_, ?_, ?_, ?_⟩
  all_goals try (ext; simp only [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec])
  all_goals exact (w901518 (K := K) _ _ (.X _)).trans (MvPolynomial.aeval_X _ _)
end w357961.w080701.w669686
