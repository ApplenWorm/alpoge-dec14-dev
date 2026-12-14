module
public import P.M64776

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

omit [IsAlgClosed k] [w523590 k F] in
theorem w709298 (p : ℕ) [CharP F p] (d : Derivation k F F) (c : F) :
    d (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [w523590 k F] in
private theorem w937910 (P : v921748 k F) {f : F} (w029106 : f ≠ 0) {n : ℤ}
    (hf : P.1 f ≤ WithZero.exp n) : -P.v121985 f ≤ n := by
  rwa [v921748.w719894 P w029106, WithZero.exp_le_exp] at hf

variable {x : F} (hx : w903725 k x) (P : v921748 k F)
include hx

theorem w356437 (f : F) :
    P.1 (w093574 k x f) = P.1 (w093574 k P.u f) * WithZero.exp (w963748 k x P) := by
  have hu := w847504 P
  have w713276 : w093574 k P.u x ≠ 0 := (w646193 hu).1 hx
  rw [w534764 hu hx f, map_mul, v921748.w719894 P w713276, w038727 hx, w084503, mul_right_comm,
    ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]

theorem w905198 {f : F} (hf : P.1 f ≤ 1) :
    P.1 (w093574 k x f) ≤ WithZero.exp (w963748 k x P) := by
  rw [w356437 hx P]
  simpa using mul_le_mul_left (w182509 P hf) (WithZero.exp (w963748 k x P))

theorem w218014 {f : F} {n : ℤ} (hf : P.1 f ≤ WithZero.exp n) :
    P.1 (w093574 k x f) ≤ WithZero.exp (n + 1 + w963748 k x P) := by
  rcases eq_or_ne f 0 with rfl | w029106
  · simp
  have h1 := w937910 P w029106 hf
  rw [w356437 hx P, WithZero.exp_add]
  gcongr
  exact (w852390 P w029106).trans (WithZero.exp_le_exp.2 (by omega))

theorem w024825 {f : F} (hf : ((P.v121985 f : ℤ) : k) ≠ 0) :
    P.1 (w093574 k x f) = P.1 f * WithZero.exp (1 + w963748 k x P) := by
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp [v921748.v121985] at hf
  obtain ⟨hd, w472461⟩ := w603569 P w029106 hf
  rw [w356437 hx P, v921748.w719894 P hd, v921748.w719894 P w029106, w472461, ← WithZero.exp_add,
    ← WithZero.exp_add]
  congr 1
  ring

theorem w953014 (p : ℕ) [Fact p.Prime] [CharP F p] {f : F} {a : ℤ}
    (hf : P.1 f ≤ WithZero.exp ((p : ℤ) * a)) :
    P.1 (w093574 k x f) ≤ WithZero.exp ((p : ℤ) * a + w963748 k x P) := by
  rcases eq_or_ne f 0 with rfl | w029106
  · simp
  have h1 := w937910 P w029106 hf
  obtain ⟨-, hu1, hu0⟩ := v921748.w622521 P
  set v := f * P.u ^ ((p : ℤ) * a) with w895335
  have w961853 : v ≠ 0 := mul_ne_zero w029106 (zpow_ne_zero _ hu0)
  have hcp : (P.u ^ (-a)) ^ p = P.u ^ (-((p : ℤ) * a)) := by
    rw [← zpow_natCast, ← zpow_mul]
    ring_nf
  have hfv : f = (P.u ^ (-a)) ^ p * v := by
    rw [hcp, w895335, mul_left_comm, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero, mul_one]
  have hv1 : P.1 v ≤ 1 := by
    rw [← v921748.w866371, w895335, v921748.v232594 P w029106 (zpow_ne_zero _ hu0), v921748.w674486, hu1]
    omega
  have hD : w093574 k P.u f = (P.u ^ (-a)) ^ p * w093574 k P.u v := by
    conv_lhs => rw [hfv]
    rw [Derivation.leibniz, w709298 p, smul_zero, add_zero, smul_eq_mul]
  rw [w356437 hx P, hD, map_mul, hcp, v921748.w719894 P (zpow_ne_zero _ hu0), v921748.w674486,
    hu1, WithZero.exp_add]
  simp only [mul_one, neg_neg]
  gcongr
  simpa using mul_le_mul_left (w182509 P hv1) (WithZero.exp ((p : ℤ) * a))

end w439130.w250134
