module
public import P.M81398
import P.M89171

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private lemma w251028 {c a b a' b' : ℂ} (hc : c ≠ 0) (ha : a' = c ^ 12 * a)
    (hb : b' = c ^ 12 * b) : a' / b' = a / b := by
  rw [ha, hb, mul_div_mul_left _ _ (pow_ne_zero _ hc)]

theorem w688565 (k : Fin 3) {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) (z : ℂ) :
    w568242 k L' z = w568242 k L (c * z) := by
  obtain ⟨hP, hg₂, hg₃⟩ := w780898 L L' c hc h
  fin_cases k <;> simp only [w568242] <;> rw [hg₂, hg₃, hP] <;>
    exact w251028 hc (by ring) (by ring)

end w387988.v622112
