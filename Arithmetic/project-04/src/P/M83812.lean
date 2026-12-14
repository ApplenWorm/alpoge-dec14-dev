module
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

namespace w729997

open MvPolynomial

section w166748

variable {k P σ : Type*} [CommRing k] [CommRing P] [Algebra k P]

private noncomputable def w084059 (D : Derivation k P P) (f : MvPolynomial σ P) :
    MvPolynomial σ P :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange D D.map_zero f.coeff)

private theorem w740527 (D : Derivation k P P) (f : MvPolynomial σ P) (m : σ →₀ ℕ) :
    (w084059 D f).coeff m = D (f.coeff m) := rfl

private noncomputable def w581951 (D : Derivation k P P) :
    Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
  Derivation.mk'
    { toFun := w084059 D
      map_add' := fun f g => by ext m; simp [w740527]
      map_smul' := fun c f => by ext m; simp [w740527] }
    (fun f g => by
      classical
      ext m
      change (w084059 D (f * g)).coeff m = (f * w084059 D g + g * w084059 D f).coeff m
      rw [mul_comm g, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, w740527, coeff_mul, coeff_mul, coeff_mul, map_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [w740527, smul_eq_mul, mul_comm])

private theorem w095765 (D : Derivation k P P) (f : MvPolynomial σ P)
    (m : σ →₀ ℕ) : (w581951 D f).coeff m = D (f.coeff m) := rfl

private theorem w377821 (D : Derivation k P P) (p : P) :
    w581951 (σ := σ) D (C p) = C (D p) := by
  classical
  ext m
  rw [w095765, coeff_C, coeff_C]
  split_ifs <;> simp

private theorem w715651 (D : Derivation k P P) (i : σ) :
    w581951 D (X i : MvPolynomial σ P) = 0 := by
  classical
  ext m
  rw [w095765, coeff_X]
  split_ifs <;> simp

end w166748

theorem w149971 {k P C σ : Type*} [CommRing k] [CommRing P]
    [CommRing C] [Algebra k P] [Algebra k C] [Algebra P C] [IsScalarTower k P C]
    (φ : MvPolynomial σ P →ₐ[P] C) (hφ : Function.Surjective φ)
    (D : Derivation k P P) (E : Derivation k C C)
    (hE : ∀ p, E (algebraMap P C p) = algebraMap P C (D p)) :
    ∃ E' : Derivation k (MvPolynomial σ P) (MvPolynomial σ P),
      (∀ p, E' (MvPolynomial.C p) = MvPolynomial.C (D p)) ∧ ∀ s, φ (E' s) = E (φ s) := by
  let y : σ → MvPolynomial σ P := fun j => Function.surjInv hφ (E (φ (X j)))
  have hy : ∀ j, φ (y j) = E (φ (X j)) := fun j => Function.surjInv_eq hφ _
  let E' : Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
    w581951 D + (mkDerivation P y).restrictScalars k
  have w747311 : ∀ p, E' (MvPolynomial.C p) = MvPolynomial.C (D p) := fun p => by
    simp [E', Derivation.restrictScalars_apply, w377821, derivation_C]
  have w423923 : ∀ j, E' (X j) = y j := fun j => by
    simp [E', Derivation.restrictScalars_apply, w715651, mkDerivation_X]
  have w744408 : ∀ p, φ (MvPolynomial.C p) = algebraMap P C p := fun p => by
    rw [← algebraMap_eq, AlgHom.commutes]
  refine ⟨E', w747311, fun s => ?_⟩
  induction s using MvPolynomial.induction_on with
  | C p => rw [w747311, w744408, w744408, hE]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f j hf =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, w423923, hy, hf,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

end w729997
