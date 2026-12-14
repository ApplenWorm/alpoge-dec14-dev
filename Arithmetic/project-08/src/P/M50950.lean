module
public import P.M48012

@[expose] public section

noncomputable section
namespace w387988.w897473

namespace w897914

variable {E M : Type} [CommRing E]

def w084059 (D : E → E) (p : MvPolynomial M E) : MvPolynomial M E :=
  ∑ β ∈ p.support, MvPolynomial.monomial β (D (p.coeff β))

theorem w740527 (D : E → E) (hD : D 0 = 0) (p : MvPolynomial M E) (β : M →₀ ℕ) :
    (w084059 D p).coeff β = D (p.coeff β) := by
  classical
  unfold w084059
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, hD]

theorem w310506 {E' : Type} [CommRing E'] (D : E → E) (D' : E' → E') (φ : E →+* E') (hD : D 0 = 0)
    (hD' : D' 0 = 0) (h : ∀ g, D' (φ g) = φ (D g)) (p : MvPolynomial M E) :
    MvPolynomial.map φ (w084059 D p) = w084059 D' (MvPolynomial.map φ p) := by
  ext β
  rw [MvPolynomial.coeff_map, w740527 _ hD, w740527 _ hD', MvPolynomial.coeff_map, h]

theorem w720558 [Fintype M] {E' : Type} [CommRing E'] (D : M → E → E) (D' : M → E' → E')
    (φ : E →+* E') (hD : ∀ i, D i 0 = 0) (hD' : ∀ i, D' i 0 = 0) (h : ∀ i g, D' i (φ g) = φ (D i g))
    (p : MvPolynomial M E) :
    MvPolynomial.map φ (w669333 D p) = w669333 D' (MvPolynomial.map φ p) := by
  change MvPolynomial.map φ (∑ i, MvPolynomial.X i * w084059 (D i) p) =
    ∑ i, MvPolynomial.X i * w084059 (D' i) (MvPolynomial.map φ p)
  simp only [map_sum, map_mul, MvPolynomial.map_X, w310506 _ _ φ (hD _) (hD' _) (h _)]

variable [Algebra ℚ E]

def w581951 (D : Derivation ℚ E E) :
    Derivation ℚ (MvPolynomial M E) (MvPolynomial M E) :=
  Derivation.mk'
    { toFun := w084059 D
      map_add' := fun p q => by
        ext β
        simp [w740527]
      map_smul' := fun r p => by
        ext β
        simp [w740527] }
    (fun p q => by
      classical
      ext β
      change (w084059 D (p * q)).coeff β = (p * w084059 D q + q * w084059 D p).coeff β
      rw [w740527 _ (map_zero D), MvPolynomial.coeff_mul, map_sum, ← MvPolynomial.lcoeff_apply,
        map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply, mul_comm q, MvPolynomial.coeff_mul,
        MvPolynomial.coeff_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Derivation.leibniz, w740527 _ (map_zero D), w740527 _ (map_zero D), smul_eq_mul,
        smul_eq_mul]
      ring)

end w897914

open w897914 in
theorem w061000 : w897914 := by
  intro E M _ _ _ D
  refine ⟨⟨∑ i, (MvPolynomial.X i : MvPolynomial M E) • w581951 (D i), fun p => ?_⟩, ?_⟩
  · rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]
    rfl
  · intro E' _ _ D' φ h f m
    have key : ∀ n, MvPolynomial.map φ ((fun g => w669333 (fun i => D i) g + f * g)^[n] 1) =
        (fun g => w669333 (fun i => D' i) g + MvPolynomial.map φ f * g)^[n] 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_add, map_mul,
          w720558 _ _ φ (fun i => map_zero (D i)) (fun i => map_zero (D' i)) h]
    simp only [v224228, PowerSeries.coeff_mk, map_rat_smul, key]

end w387988.w897473
