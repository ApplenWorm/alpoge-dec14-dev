module
public import P.M96245

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open MvPolynomial Matrix

variable {c B : Type} [CommRing B]

private def w061216 (m : ℤ) : MvPolynomial c B →ₗ[B] MvPolynomial c B :=
  if 0 ≤ m then homogeneousComponent m.toNat else 0

private theorem w903028 (m : ℤ) (p : MvPolynomial c B) (e : c →₀ ℕ) :
    (w061216 m p).coeff e = if (e.degree : ℤ) = m then p.coeff e else 0 := by
  by_cases hm : 0 ≤ m
  · simp only [w061216, hm, ite_true, coeff_homogeneousComponent]
    congr 1
    exact propext (by omega)
  · rw [ite_eq_right (by omega)]
    simp [w061216, hm]

private theorem w928062 {f : MvPolynomial c B} {n : ℕ} (hf : f.IsHomogeneous n)
    (m : ℤ) (q : MvPolynomial c B) :
    w061216 (n + m) (f * q) = f * w061216 m q := by
  classical
  ext e
  rw [w903028, coeff_mul, coeff_mul]
  simp only [w903028]
  split_ifs with he
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [ite_eq_left (by omega)]
    · simp [hf.coeff_eq_zero hd]
  · refine (Finset.sum_eq_zero fun x hx => ?_).symm
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [ite_eq_right (by omega), mul_zero]
    · simp [hf.coeff_eq_zero hd]

private theorem w327403 {κ : Type} (t : κ → ℤ) (d : ℤ)
    (v : κ → MvPolynomial c B) (l : κ) :
    w588491 t d v l = w061216 (d - t l) (v l) := by
  by_cases h : t l ≤ d <;> simp [w588491, w061216, h]

private theorem w919911 {μ κ : Type} [Fintype κ] {ta : μ → ℤ} {tb : κ → ℤ}
    {D : Matrix μ κ (MvPolynomial c B)} (hD : w750473 ta tb D) (d : ℤ)
    (v : κ → MvPolynomial c B) :
    D *ᵥ w588491 tb d v = fun k => w061216 (d - ta k) ((D *ᵥ v) k) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, map_sum, w327403]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : D k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := hD k l h
  rw [show d - ta k = n + (d - tb l) by omega, w928062 hh]

theorem w604285 : w567676 := by
  intro c B μ κ _ _ ta tb D hD v w573381 d
  rw [w919911 hD, w573381]
  funext k
  simp

end w439130.w611278.w451509
