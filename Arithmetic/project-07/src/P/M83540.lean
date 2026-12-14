module
public import P.M15303
public import P.M73279

@[expose] public section

noncomputable section
namespace w387988.w530595
open Polynomial

namespace w957346

variable {k : Type} [Field k] [CharZero k]

theorem w176238 {R : Type} [Semiring R] (f : ℕ → R) (d : ℕ) (hf : ∀ j, d < j → f j = 0) (m : ℕ) :
    (∑ j ∈ Finset.range (d + 1), monomial j (f j)).coeff m = f m := by
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hf m (by simpa [Nat.lt_succ_iff] using h)).symm

def w975882 (φ : k →ₗ[ℚ] ℚ) (p : k[X]) : ℚ[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), monomial j (φ (p.coeff j))

theorem w006763 (φ : k →ₗ[ℚ] ℚ) (p : k[X]) (j : ℕ) : (w975882 φ p).coeff j = φ (p.coeff j) :=
  w176238 _ _ (fun j hj => by rw [coeff_eq_zero_of_natDegree_lt hj, map_zero]) j

def w528331 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) : ℚ[X][X] :=
  ∑ i ∈ Finset.range (H.natDegree + 1), monomial i (w975882 φ (H.coeff i))

theorem w036902 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) (i j : ℕ) :
    ((w528331 φ H).coeff i).coeff j = φ ((H.coeff i).coeff j) := by
  rw [w528331, w176238, w006763]
  intro i hi
  ext j
  rw [w006763, coeff_eq_zero_of_natDegree_lt hi]
  simp

theorem w692898 {R : Type} [CommRing R] (p : R[X][X]) (x y : R) {N M : ℕ} (hN : p.natDegree < N)
    (hM : ∀ i, (p.coeff i).natDegree < M) :
    p.evalEval x y = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, (p.coeff i).coeff j * x ^ j * y ^ i := by
  rw [evalEval, eval_eq_sum_range' hN]
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_eq_sum_range' (hM i), Finset.sum_mul]

theorem w538538 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) : (w528331 φ H).natDegree ≤ H.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    ext j
    rw [w036902, coeff_eq_zero_of_natDegree_lt hi]
    simp

theorem w169571 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) (i : ℕ) :
    ((w528331 φ H).coeff i).natDegree ≤ (H.coeff i).natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rw [w036902, coeff_eq_zero_of_natDegree_lt hj, map_zero]

theorem w030162 (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) {n : ℕ} (hn : ∀ i, (H.coeff i).natDegree ≤ n)
    (a b : ℚ) : (w528331 φ H).evalEval a b = φ (H.evalEval (a : k) (b : k)) := by
  rw [w692898 H _ _ (N := H.natDegree + 1) (M := n + 1) (Nat.lt_succ_self _)
      (fun i => Nat.lt_succ_of_le (hn i)),
    w692898 (w528331 φ H) a b (N := H.natDegree + 1) (M := n + 1)
      (Nat.lt_succ_of_le (w538538 φ H))
      (fun i => Nat.lt_succ_of_le ((w169571 φ H i).trans (hn i)))]
  simp only [map_sum, w036902]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (H.coeff i).coeff j * (a : k) ^ j * (b : k) ^ i = (a ^ j * b ^ i) • (H.coeff i).coeff j := by
    rw [Rat.smul_def]
    push_cast
    ring
  rw [h, map_smul, smul_eq_mul]
  ring

theorem w501002 {Q : ℚ[X][X]} {n : ℕ} (hQ : Q.natDegree ≤ n) (hc : ∀ i, (Q.coeff i).natDegree ≤ n) :
    w439130.w979832.w569116.w384671 Q (2 * n) := by
  intro i j hij
  by_cases hi : n < i
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hi)]
    simp
  · exact coeff_eq_zero_of_natDegree_lt (by have := hc i; omega)

end w957346

open w957346 in
theorem w123524 : w957346 := by
  intro k _ _ n P H _ hP w773064 hH w767865 w691000
  classical
  obtain ⟨i, hi⟩ : ∃ i, H.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hH (Polynomial.ext fun i => by simp [h i])
  obtain ⟨j, hj⟩ : ∃ j, (H.coeff i).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (Polynomial.ext fun j => by simp [h j])
  obtain ⟨φ, hφ⟩ : ∃ φ : k →ₗ[ℚ] ℚ, φ ((H.coeff i).coeff j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  set G := w528331 φ H with w281082
  have w736210 : G ≠ 0 := fun h => hφ (by rw [← w036902, ← w281082, h]; simp)
  have w944467 : G.natDegree ≤ H.natDegree := w538538 φ H
  have w568790 : ∀ i, (G.coeff i).natDegree ≤ n := fun i => (w169571 φ H i).trans (w691000 i)
  have hdvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h w736210
    omega
  have key := w439130.w979832.w569116.w461436 (2 * n) P G hP hdvd (w501002 w773064.1 w773064.2)
    (w501002 (by have := w773064.1; omega) w568790)
  let f : (Fin 2 → ℤ) → ℚ × ℚ := fun z => ((z 0 : ℚ), (z 1 : ℚ))
  have hinj : Set.InjOn f {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : k) (z 1 : k) = 0} :=
    fun z _ w _ h => by
      simp only [f, Prod.mk.injEq, Int.cast_inj] at h
      funext a
      fin_cases a
      exacts [h.1, h.2]
  rw [← hinj.encard_image]
  refine (Set.encard_le_encard ?_).trans (key.trans ?_)
  · rintro _ ⟨z, ⟨w922698, hz2⟩, rfl⟩
    refine ⟨w922698, ?_⟩
    simp only [f, w281082, w030162 φ H w691000, Rat.cast_intCast, hz2, map_zero]
  · norm_num
    ring_nf
    rfl

end w387988.w530595
