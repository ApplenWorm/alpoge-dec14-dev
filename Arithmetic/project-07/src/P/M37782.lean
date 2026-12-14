module

public import P.M01098

@[expose] public section

noncomputable section
namespace w439130.w979832.w993584
open MvPolynomial w387988.w233111

private def w220306 (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) (v : Fin 2 ⊕ Fin 10 → ℚ)
    (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) : ℚ :=
  ∑ l, v l * aeval P (pderiv (.inr l) p)

private lemma w828871 (P v) (p q : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    w220306 P v (p + q) = w220306 P v p + w220306 P v q := by
  simp [w220306, mul_add, Finset.sum_add_distrib]

private lemma w356784 (P v) (p q : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    w220306 P v (p - q) = w220306 P v p - w220306 P v q := by
  simp [w220306, mul_sub, Finset.sum_sub_distrib]

private lemma w070460 (P v) : w220306 P v 1 = 0 := by
  simp [w220306]

private lemma w796928 (P v) (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    w220306 P v (p ^ 2) = 2 * aeval P p * w220306 P v p := by
  simp only [w220306, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sq, Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul]
  ring

private lemma w553902 (P v) (j : Fin 4) : w220306 P v (X (.inl j)) = 0 := by
  simp [w220306]

private lemma w391307 (P v) (l₀ : Fin 2 ⊕ Fin 10) : w220306 P v (X (.inr l₀)) = v l₀ := by
  rw [w220306, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl
    rw [pderiv_X_of_ne (by simpa [eq_comm] using hl)]
    simp
  · simp

private lemma w675742 (P) (l₀ : Fin 2 ⊕ Fin 10) (p : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    aeval P (pderiv (.inr l₀) p) = w220306 P (Pi.single l₀ 1) p := by
  rw [w220306, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

private def w499530 : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2]

private lemma w795545 (c : Fin 3) (P v) :
    w220306 P v (w951426 c 0) = 2 * ∑ i, P (.inr (w262911 c i)) * v (w262911 c i) := by
  simp [w951426, w828871, w356784, w796928, w553902, w391307, Fin.sum_univ_three]
  ring

private lemma w931392 (c : Fin 3) (P v) (k : Fin 9) :
    w220306 P v (w951426 c k.succ) = v (.inr k.succ) - v (w262911 c (w499530 k)) := by
  fin_cases k <;>
    simp [w951426, w499530, w828871, w356784, w070460, w553902, w391307]

private lemma w159371 (c i : Fin 3) (k : Fin 9) : w262911 c i ≠ .inr k.succ := by
  fin_cases c <;> fin_cases i <;> simp [w262911, eq_comm, Fin.succ_ne_zero]

private lemma w330616 (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) :
    ((Matrix.of fun i j => aeval P (pderiv (.inr (.inr j)) (w951426 c i))).submatrix Fin.succ Fin.succ).det
      = 1 := by
  rw [← Matrix.det_one (n := Fin 9) (R := ℚ)]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply, w675742, w931392,
    Matrix.one_apply]
  simp [Pi.single_apply, w159371]

private lemma w564304 (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) (k : Fin 9) :
    aeval P (pderiv (.inr (.inr k.succ)) (w951426 c 0)) = 0 := by
  simp [w675742, w795545, w159371]

private lemma w155729 (c : Fin 3) : w262911 c c = .inr 0 := by
  fin_cases c <;> rfl

private lemma w262511 {c i : Fin 3} (h : i ≠ c) : w262911 c i ≠ .inr 0 := by
  fin_cases c <;> fin_cases i <;> simp_all [w262911]

private lemma w060333 (c : Fin 3) (P : Fin 4 ⊕ (Fin 2 ⊕ Fin 10) → ℚ) :
    aeval P (pderiv (.inr (.inr 0)) (w951426 c 0)) = 2 * P (.inr (.inr 0)) := by
  rw [w675742, w795545, Finset.sum_eq_single c]
  · rw [w155729, Pi.single_eq_same, mul_one]
  · intro i _ hi
    simp [w262511 hi]
  · simp

private lemma w648232 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : w703729 c x x₀ (w262911 c i) = x i := by
  fin_cases c <;> fin_cases i <;> rfl

private def w188624 (c : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) (j : Fin 3) : ℚ :=
  if j = w406231 c a then 1 else if j = c then -(x (w406231 c a) : ℚ) / x c else 0

private def w818290 (c : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) : Fin 2 ⊕ Fin 10 → ℚ :=
  Sum.elim (fun t => w188624 c x a (w406231 c t))
    (Fin.cons (w188624 c x a c) fun k => w188624 c x a (w499530 k))

private lemma w714587 (c i : Fin 3) (x : Fin 3 → ℤ) (a : Fin 2) :
    w818290 c x a (w262911 c i) = w188624 c x a i := by
  fin_cases c <;> fin_cases i <;> rfl

theorem w517798 : w848665 := by
  intro c m x x₀ hm hc
  have hc' : (x c : ℚ) ≠ 0 := by exact_mod_cast hc
  refine ⟨w818290 c x, ?_, ?_, ?_, ?_⟩
  · have hm' : (x 0 : ℚ) ^ 2 + x 1 ^ 2 + x 2 ^ 2 = m := by
      have h : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = (m : ℤ) := by
        simpa [w248526, dotProduct, Fin.sum_univ_three] using hm
      have h' : ((x 0 * x 0 + x 1 * x 1 + x 2 * x 2 : ℤ) : ℚ) = ((m : ℤ) : ℚ) := by rw [h]
      push_cast at h'
      linear_combination h'
    intro i
    fin_cases c <;> fin_cases i <;>
      simp [w951426, w529601, w703729, w262911, w406231] <;> first | linear_combination hm' | ring
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => ?_]
    · rw [Fin.succAbove_zero, w330616]
      simp only [Matrix.of_apply, w060333, Sum.elim_inr, Fin.val_zero, pow_zero, one_mul, mul_one,
        add_zero]
      exact mul_ne_zero two_ne_zero hc'
    · simp only [Matrix.of_apply, w564304, mul_zero, zero_mul]
  · intro s t
    fin_cases c <;> fin_cases s <;> fin_cases t <;> simp [w818290, w188624, w406231]
  · intro s i
    show w220306 _ (w818290 c x s) (w951426 c i) = 0
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [w795545]
      simp only [Sum.elim_inr, w648232, w714587]
      fin_cases c <;> fin_cases s <;> simp at hc' <;> simp [w188624, w406231, Fin.sum_univ_three] <;>
        field_simp <;> ring
    · rw [w931392, w714587]
      simp [w818290]

end w439130.w979832.w993584
