module
public import P.M15964

public section

universe u

namespace w439130.w611278.v100749

open MvPolynomial

variable {ι B : Type*} [CommRing B]

private noncomputable def w061216 (m : ℤ) : MvPolynomial ι B →ₗ[B] MvPolynomial ι B :=
  if 0 ≤ m then homogeneousComponent m.toNat else 0

private theorem w903028 (m : ℤ) (p : MvPolynomial ι B) (e : ι →₀ ℕ) :
    (w061216 m p).coeff e = if (e.degree : ℤ) = m then p.coeff e else 0 := by
  by_cases hm : 0 ≤ m
  · simp only [w061216, hm, ite_true, coeff_homogeneousComponent]
    congr 1
    exact propext (by omega)
  · rw [ite_eq_right (by omega)]
    simp [w061216, hm]

private theorem w341244 {m : ℤ} {p : MvPolynomial ι B}
    (h : w061216 m p ≠ 0) :
    ∃ n : ℕ, (n : ℤ) = m ∧ (w061216 m p).IsHomogeneous n := by
  by_cases hm : 0 ≤ m
  · refine ⟨m.toNat, by omega, ?_⟩
    simpa only [w061216, hm, ite_true] using homogeneousComponent_isHomogeneous m.toNat p
  · simp [w061216, hm] at h

private theorem w928062 {f : MvPolynomial ι B} {n : ℕ} (hf : f.IsHomogeneous n)
    (m : ℤ) (q : MvPolynomial ι B) :
    w061216 (n + m) (f * q) = f * w061216 m q := by
  classical
  ext e
  rw [w903028, coeff_mul, coeff_mul]
  simp only [w903028]
  split_ifs with he
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.mem_antidiagonal.1 hx]
      rw [ite_eq_left (by omega)]
    · simp [hf.coeff_eq_zero hd]
  · refine (Finset.sum_eq_zero fun x hx => ?_).symm
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.mem_antidiagonal.1 hx]
      rw [ite_eq_right (by omega), mul_zero]
    · simp [hf.coeff_eq_zero hd]

variable {a b : ℕ}

private noncomputable def w588491 (t : Fin b → ℤ) (d : ℤ) (v : Fin b → MvPolynomial ι B) :
    Fin b → MvPolynomial ι B :=
  fun l => w061216 (d - t l) (v l)

private def w223244 (t : Fin b → ℤ) (v : Fin b → MvPolynomial ι B) : Finset ℤ :=
  Finset.univ.biUnion fun l => (v l).support.image fun e => (e.degree : ℤ) + t l

private theorem w711142 (t : Fin b → ℤ) (v : Fin b → MvPolynomial ι B) :
    ∑ d ∈ w223244 t v, w588491 t d v = v := by
  funext l
  ext e
  have w500537 : ∀ d : ℤ, (e.degree : ℤ) = d - t l ↔ e.degree + t l = d := fun d => by omega
  simp only [Finset.sum_apply, coeff_sum, w588491, w903028, w500537,
    Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_contra w713276
    exact h (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _,
      Finset.mem_image.2 ⟨e, mem_support_iff.2 (Ne.symm w713276), rfl⟩⟩)

private theorem w919911 {D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)}
    {ta : Fin a → ℤ} {tb : Fin b → ℤ}
    (hD : ∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n)
    (d : ℤ) (v : Fin b → MvPolynomial ι B) :
    D.mulVec (w588491 tb d v) = w588491 ta d (D.mulVec v) := by
  funext k
  simp only [w588491, Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : D k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := hD k l h
  rw [show d - ta k = n + (d - tb l) by omega, w928062 hh]

theorem w431894 : w647892.{u} := by
  intro ι B _ _ _ a b D ta tb hD
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (LinearMap.ker D.mulVecLin)
  have w441061 : ∀ v ∈ s, D.mulVec v = 0 := fun v w573381 => by
    simpa using (hs ▸ Submodule.subset_span w573381 : v ∈ LinearMap.ker D.mulVecLin)
  let P := s.sigma fun v => w223244 tb v
  let e := P.equivFin
  let col : Fin P.card → Fin b → MvPolynomial ι B :=
    fun j => w588491 tb (e.symm j).1.2 (e.symm j).1.1
  have hcol : ∀ j, D.mulVec (col j) = 0 := fun j => by
    have w573381 : (e.symm j).1.1 ∈ s := (Finset.mem_sigma.1 (e.symm j).2).1
    simp only [col, w919911 hD, w441061 _ w573381]
    funext k
    simp [w588491]
  refine ⟨P.card, fun j => (e.symm j).1.2, Matrix.of fun l j => col j l, ?_, ?_, ?_⟩
  · intro k j h
    obtain ⟨n, hn, hh⟩ := w341244 h
    exact ⟨n, hn, hh⟩
  · refine Matrix.ext fun k j => ?_
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hcol j) k
  · intro v w573381
    have hmem : v ∈ Submodule.span (MvPolynomial ι B) (s : Set (Fin b → MvPolynomial ι B)) := by
      rw [hs]
      simpa using w573381
    obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.1 hmem
    refine ⟨fun j => f (e.symm j).1.1, ?_⟩
    have hsum : ∑ x ∈ s, f x • x = ∑ j, f (e.symm j).1.1 • col j := by
      calc ∑ x ∈ s, f x • x = ∑ x ∈ P, f x.1 • w588491 tb x.2 x.1 := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only
            rw [← Finset.smul_sum, w711142]
        _ = ∑ j, f (e.symm j).1.1 • col j := by
            rw [← Finset.sum_coe_sort P]
            exact (e.symm.sum_comp fun x => f x.1.1 • w588491 tb x.1.2 x.1.1).symm
    rw [hsum]
    funext l
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, col, mul_comm]

end w439130.w611278.v100749
