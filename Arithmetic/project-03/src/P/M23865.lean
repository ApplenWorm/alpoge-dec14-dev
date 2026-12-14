module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem w650343 (f : w101355 p) (n : ℕ) :
    (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)).coeff n = pderiv 0 (f.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all

theorem w686998 (b : ℕ) (f : w101355 p) (n : ℕ) :
    (w908460 p b f).coeff n = pderiv 0 (f.coeff n) -
      C (b : w646443 p) * X 1 ^ p * X 0 ^ (p - 1) * (f.coeff (n + 1) * ((n : w669257 p) + 1)) := by
  rw [w908460, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, w650343]

theorem w572957 (b : ℕ) (f g : w101355 p) : w908460 p b (f + g) = w908460 p b f + w908460 p b g := by
  refine Polynomial.ext fun n => ?_
  simp only [w686998, Polynomial.coeff_add, map_add]
  ring

theorem w116441 (b : ℕ) (f g : w101355 p) : w908460 p b (f * g) = w908460 p b f * g + f * w908460 p b g := by
  have hD : ((f * g).sum fun j q => Polynomial.monomial j (pderiv 0 q)) =
      (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)) * g +
        f * (g.sum fun j q => Polynomial.monomial j (pderiv 0 q)) := by
    refine Polynomial.ext fun n => ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul, w650343, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [w908460]
  rw [hD, Polynomial.derivative_mul]
  ring

theorem w854916 (b : ℕ) (f : w101355 p) : (w908460 p b f).natDegree ≤ f.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [w686998, Polynomial.coeff_eq_zero_of_natDegree_lt hN,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < N + 1)]
  simp

end

theorem w960278 {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

theorem w851479 {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) (hn : n < w i) :
    pderiv i φ = 0 := by
  ext m
  rw [coeff_pderiv, MvPolynomial.coeff_zero]
  by_contra hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

section
variable {p : ℕ} [Fact p.Prime]

theorem w662621 {a b E : ℕ} {f : w101355 p} (hf : w239030 p a b E f) : w239030 p a b (E - a) (w908460 p b f) := by
  have hp := (Fact.out : p.Prime).pos
  have hw0 : w439130.v447140.wt a b 0 = a := rfl
  intro j
  obtain ⟨h1, h2⟩ := hf j
  obtain ⟨h3, h4⟩ := hf (j + 1)
  have hsplit : p * (a + b) * (j + 1) = p * (a + b) * j + p * a + p * b := by ring
  have hpa : a ≤ p * a := Nat.le_mul_of_pos_left a hp
  rw [w686998]
  constructor
  · have hd : (pderiv 0 (f.coeff j)).IsWeightedHomogeneous (w439130.v447140.wt a b) (E - a - p * (a + b) * j) := by
      have := w960278 h1 0
      rwa [hw0, Nat.sub_right_comm] at this
    by_cases hE : p * (a + b) * (j + 1) ≤ E
    · have hB : (C (b : w646443 p) * X 1 ^ p * X 0 ^ (p - 1) : w669257 p).IsWeightedHomogeneous (w439130.v447140.wt a b)
          (p * b + (p - 1) * a) := by
        have := ((isWeightedHomogeneous_C (w439130.v447140.wt a b) (b : w646443 p)).mul
          ((isWeightedHomogeneous_X (w646443 p) (w439130.v447140.wt a b) 1).pow p)).mul
          ((isWeightedHomogeneous_X (w646443 p) (w439130.v447140.wt a b) 0).pow (p - 1))
        simpa [w439130.v447140.wt, smul_eq_mul] using this
      have hn : ((j : w669257 p) + 1) = C ((j : w646443 p) + 1) := by simp
      have hc : (f.coeff (j + 1) * ((j : w669257 p) + 1)).IsWeightedHomogeneous (w439130.v447140.wt a b)
          (E - p * (a + b) * (j + 1)) := by
        rw [hn]
        simpa using h3.mul (isWeightedHomogeneous_C (w439130.v447140.wt a b) ((j : w646443 p) + 1))
      have w728137 := hB.mul hc
      have hwt : p * b + (p - 1) * a + (E - p * (a + b) * (j + 1)) = E - a - p * (a + b) * j := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        have e1 : (q + 1) * (a + b) * (j + 1) = (q + 1) * (a + b) * j + (q + 1) * b + (q + 1 - 1) * a + a := by
          simp only [Nat.add_sub_cancel]; ring
        omega
      rw [hwt] at w728137
      exact (mem_weightedHomogeneousSubmodule _ _ _ _).1
        (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hd)
          ((mem_weightedHomogeneousSubmodule _ _ _ _).2 w728137))
    · rw [h4 (by omega), zero_mul, mul_zero, sub_zero]
      exact hd
  · intro hlt
    have w922698 : f.coeff (j + 1) = 0 := h4 (by omega)
    have w333658 : pderiv 0 (f.coeff j) = 0 := by
      by_cases hE : E < p * (a + b) * j
      · rw [h2 hE, map_zero]
      · exact w851479 h1 0 (by rw [hw0]; omega)
    rw [w333658, w922698]
    simp

end

theorem w793110 : w732475 := fun _ _ _ b _ f g =>
  ⟨w662621, w854916 b f, w116441 b f g, w572957 b f g⟩

end w439130.v447140.w851393
