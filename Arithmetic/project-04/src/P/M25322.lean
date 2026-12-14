module
public import P.M36844

@[expose] public section

namespace w387988.v622112

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private lemma w591855 {n : ℕ} (hn : 0 < n) (h : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => absurd (Nat.le_of_dvd hn hd) (by omega)

private lemma w224434 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have h := (Fact.out : p.Prime).two_le
  exact_mod_cast w591855 (p := p) (n := 2) (by norm_num) (by omega)

private lemma w366011 (w513829 : w903213 J) : J 1 1 = -J 0 0 := by
  have h := w513829.1
  rw [Matrix.trace_fin_two] at h
  linear_combination h

private lemma w004466 (w513829 : w903213 J) : J 0 1 * J 1 0 ≠ 0 := by
  intro h0
  apply w513829.2 (J 0 0)
  rw [Matrix.det_fin_two, w366011 w513829]
  linear_combination -h0

private lemma w767396 : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 :=
  Matrix.one_apply_ne (by decide)

private lemma w874515 : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 :=
  Matrix.one_apply_ne (by decide)

theorem w903213.v547905 (w513829 : w903213 J) (hp : p ≠ 2) :
    (1 + J).det ≠ 0 ∧ (1 + J).trace ≠ 0 ∧ ¬ w503992 (1 + J) := by
  have w206190 := w366011 w513829
  refine ⟨?_, ?_, ?_⟩
  · have e : (1 + J).det = 1 ^ 2 + J.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, w767396, w874515, w206190]
      ring
    rw [e]
    exact w513829.2 1
  · have e : (1 + J).trace = 2 := by
      rw [Matrix.trace_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, w206190]
      ring
    rw [e]
    exact w224434 hp
  · rintro ⟨s, hs⟩
    have e := congrFun (congrFun hs 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, w767396, smul_eq_mul, mul_zero,
      zero_add] at e
    exact w004466 w513829 (by rw [e, zero_mul])

theorem w903213.w264156 (w513829 : w903213 J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : α * J = -(J * α)) : (α.adjugate * (1 + J)).trace = 0 := by
  have w206190 := w366011 w513829
  have w614099 := congrFun (congrFun h 0) 0
  have w704676 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, w206190] at w614099 w704676
  have w592256 : α 0 0 + α 1 1 = 0 := by
    have e : J 0 1 * (α 0 0 + α 1 1) = 0 := by linear_combination w704676
    exact (mul_eq_zero.1 e).resolve_left (left_ne_zero_of_mul (w004466 w513829))
  rw [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply_eq,
    w767396, w874515, w206190, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination (1 + J 0 0) * w592256 - w614099

private lemma w913704 (w513829 : w903213 J) (h2 : (2 : ZMod p) ≠ 0) (t : ZMod p)
    (ht : t ≠ 0) (h1 : 1 + t ^ 2 * (J 0 1 * J 1 0) ≠ 0) :
    ∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K) ∧ (1 + K).det ≠ 0 ∧ (1 + K).trace ≠ 0 ∧
      ¬ w503992 (1 + K) ∧ ∀ y : ZMod p, ((y • J).adjugate * (1 + K)).trace = 0 := by
  have w206190 := w366011 w513829
  have hbc := w004466 w513829
  refine ⟨!![0, t * J 0 1; -(t * J 1 0), 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (!![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
        t ^ 2 * (J 0 1 * J 1 0) := by
      rw [Matrix.det_fin_two_of]
      ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero 2 ht) hbc
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, w206190] <;> ring
  · have e : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
        1 + t ^ 2 * (J 0 1 * J 1 0) := by
      rw [Matrix.det_fin_two]
      simp
      ring
    rw [e]
    exact h1
  · have e : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).trace = 2 := by
      rw [Matrix.trace_fin_two]
      simp
      norm_num
    rw [e]
    exact h2
  · rintro ⟨s, hs⟩
    have e := congrFun (congrFun hs 0) 1
    have e1 : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = t * J 0 1 := by
      simp
    have e2 : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) 0 1 = 0 := by
      simp
    rw [e1, e2] at e
    exact mul_ne_zero ht (left_ne_zero_of_mul hbc) e
  · intro y
    rw [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, w206190]
    ring

theorem w903213.w163532 (w513829 : w903213 J) (hp : 5 ≤ p) :
    ∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K) ∧ (1 + K).det ≠ 0 ∧ (1 + K).trace ≠ 0 ∧
      ¬ w503992 (1 + K) ∧ ∀ y : ZMod p, ((y • J).adjugate * (1 + K)).trace = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := w224434 (by omega)
  by_cases h1 : 1 + J 0 1 * J 1 0 = 0
  · refine w913704 w513829 h2 2 h2 ?_
    intro h0
    have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := w591855 (by norm_num) (by omega)
    apply h3
    push_cast
    linear_combination 4 * h1 - h0
  · exact w913704 w513829 h2 1 one_ne_zero (by rwa [one_pow, one_mul])

end w387988.v622112
