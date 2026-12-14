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
  let b := Module.Basis.ofVectorSpace K M
  have key : ∀ (z : P ⊗[K] M) i, (Algebra.TensorProduct.basis P b).repr z i = v606587 P (b.coord i) z := by
    intro z i
    induction z using TensorProduct.inductionOn with
    | tmul p x => simp [Algebra.TensorProduct.basis_repr_tmul, Algebra.smul_def, mul_comm]
    | add x y hx hy => simp [hx, hy]
  apply (Algebra.TensorProduct.basis P b).repr.injective
  ext i
  rw [key, h]
  simp
end Contract

theorem w781531 (φ : P →ₐ[K] R) (f : Module.Dual K A) (z : P ⊗[K] A) :
    v606587 R f (push A φ z) = φ (v606587 P f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul p x => simp
  | add x y hx hy => simp [hx, hy]

theorem v405171.ext (hP : v405171 K P) {z z' : P ⊗[K] A} (h : ∀ φ : P →ₐ[K] K, push A φ z = push A φ z') : z = z' := by
  rw [← sub_eq_zero]
  refine w948019 fun f => hP _ fun φ => ?_
  rw [← w781531, map_sub, h, sub_self, map_zero]

def den (K : Type) [Field K] : MvPolynomial (Fin 4) K := MvPolynomial.X 0 * MvPolynomial.X 1

theorem v037104 : den K ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)

abbrev v893965 (K : Type) [Field K] : Type := Localization.Away (den K)

def v779970 (x : Fin 4 → R) (h : IsUnit (x 0 * x 1)) : v893965 K →ₐ[K] R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (den K)) (f := MvPolynomial.aeval x) (by
    rintro ⟨_, n, rfl⟩
    simpa [den] using h.pow n)

theorem w901518 (x : Fin 4 → R) (h : IsUnit (x 0 * x 1)) (p : MvPolynomial (Fin 4) K) :
    v779970 x h (algebraMap _ (v893965 K) p) = MvPolynomial.aeval x p := by
  simp [v779970]

theorem w860632 [Infinite K] : v405171 K (v893965 K) := by
  intro z hz
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (Submonoid.powers (den K)) z
  have hp : p * den K = 0 := by
    apply MvPolynomial.funext
    intro x
    by_cases hx : x 0 * x 1 = 0
    · simp [den, hx]
    · have := congrArg (v779970 (K := K) x (IsUnit.mk0 _ hx)) hpq
      rw [map_mul, hz, zero_mul, w901518] at this
      have h0 : MvPolynomial.eval x p = 0 := by simpa [MvPolynomial.aeval_eq_eval] using this.symm
      simp [h0]
  have hp0 : p = 0 := (mul_eq_zero.1 hp).resolve_right v037104
  rw [hp0, map_zero] at hpq
  exact (IsLocalization.map_units (v893965 K) q).mul_left_eq_zero.1 hpq

theorem w278811 (s t : Rˣ) (a b : R) : ∃ (φ : v893965 K →ₐ[K] R) (s' t' : (v893965 K)ˣ) (a' b' : v893965 K),
    Units.map (φ : v893965 K →* R) s' = s ∧ Units.map (φ : v893965 K →* R) t' = t ∧ φ a' = a ∧ φ b' = b := by
  have hu : IsUnit (algebraMap (MvPolynomial (Fin 4) K) (v893965 K) (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
    IsLocalization.Away.algebraMap_isUnit (den K)
  rw [map_mul, IsUnit.mul_iff] at hu
  have hx : IsUnit ((![s, t, a, b] : Fin 4 → R) 0 * (![s, t, a, b] : Fin 4 → R) 1) := by simp
  refine ⟨v779970 _ hx, hu.1.unit, hu.2.unit, algebraMap _ _ (MvPolynomial.X 2 : MvPolynomial (Fin 4) K),
    algebraMap _ _ (MvPolynomial.X 3 : MvPolynomial (Fin 4) K), ?_, ?_, ?_, ?_⟩
  · ext; simp [w901518]
  · ext; simp [w901518]
  · simp [w901518]
  · simp [w901518]
end w357961.w080701.w669686
