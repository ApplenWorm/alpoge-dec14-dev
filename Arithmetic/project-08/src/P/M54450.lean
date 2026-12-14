module
public import P.M94832

@[expose] public section

namespace w439130.v262029.v131027

open w387988 Matrix

private lemma w016505 {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hcard
  refine ⟨u, ?_⟩
  have w570746 : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have w713276 : (u : ZMod p) ≠ 1 := by
    intro h
    rw [Units.val_eq_one.1 h, orderOf_one] at hu
    norm_num at hu
  have w728137 : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 := by
    linear_combination w570746
  rcases mul_eq_zero.1 w728137 with h | h
  · exact absurd (sub_eq_zero.1 h) w713276
  · exact h

private lemma w214799 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J) :
    J 1 0 ≠ 0 := by
  intro hc
  have w592256 : J 1 1 = -J 0 0 := by
    have := w513829.1
    rw [trace_fin_two] at this
    linear_combination this
  apply w513829.2 (J 0 0)
  rw [det_fin_two, hc, w592256]
  ring

private lemma w309638 {p : ℕ} [Fact p.Prime] {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J)
    (hcomm : g * J = J * g) : ∃ x y : ZMod p, g = x • 1 + y • J := by
  have hc := w214799 w513829
  have w592256 : J 1 1 = -J 0 0 := by
    have := w513829.1
    rw [trace_fin_two] at this
    linear_combination this
  have w614099 := congrFun (congrFun hcomm 0) 0
  have w931234 := congrFun (congrFun hcomm 1) 0
  simp only [mul_apply, Fin.sum_univ_two] at w614099 w931234
  refine ⟨g 0 0 - J 0 0 * (g 1 0 / J 1 0), g 1 0 / J 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · ring
  · linear_combination w614099
  · linear_combination w931234

private lemma w254906 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w592256 : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have w206190 : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at w592256
    linear_combination w592256
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, det_fin_two, w206190] <;> ring

private lemma w051720 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w592256 : J.trace = 0)
    (x y : ZMod p) : (x • 1 + y • J).det = x ^ 2 + J.det * y ^ 2 := by
  have w206190 : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at w592256
    linear_combination w592256
  simp [det_fin_two, w206190]
  ring

private lemma w577493 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w592256 : J.trace = 0)
    (x y : ZMod p) : (x • 1 + y • J) ^ 3 =
      (x ^ 3 - 3 * J.det * x * y ^ 2) • 1 + (3 * x ^ 2 * y - J.det * y ^ 3) • J := by
  have w303204 := w254906 w592256
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul, smul_smul, w303204, mul_assoc]
  module

theorem w041087 : w190013 := by
  intro p _ hp J g w513829 w557112 w997474 w570746
  have hcomm : g * J = J * g := by
    rcases w997474 with h | h
    · exact h
    have hsq : g ^ 2 * J = J * g ^ 2 := by
      rw [pow_two, mul_assoc, h, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]
    have hg : g = g ^ 2 * g ^ 2 := by
      rw [← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ, w570746, one_mul]
    rw [hg, mul_assoc, hsq, ← mul_assoc, hsq, mul_assoc]
  obtain ⟨x, y, rfl⟩ := w309638 w513829 hcomm
  rw [w577493 w513829.1] at w570746
  rw [w051720 w513829.1] at w557112
  have hc := w214799 w513829
  have w614099 := congrFun (congrFun w570746 0) 0
  have w931234 := congrFun (congrFun w570746 1) 0
  simp at w614099 w931234
  have hQ : 3 * x ^ 2 * y - J.det * y ^ 3 = 0 := w931234.resolve_right hc
  rw [hQ, zero_mul, add_zero] at w614099
  by_cases hy : y = 0
  · subst hy
    have hx : x = 1 := by
      linear_combination (-x) * w557112 + w614099
    simp [hx]
  · exfalso
    have hsq : J.det * y ^ 2 = 3 * x ^ 2 := by
      have : y * (3 * x ^ 2 - J.det * y ^ 2) = 0 := by linear_combination hQ
      linear_combination -(mul_eq_zero.1 this).resolve_left hy
    obtain ⟨ω, hω⟩ := w016505 hp
    apply w513829.2 ((2 * ω + 1) * x / y)
    field_simp
    linear_combination (4 * x ^ 2) * hω + hsq

end w439130.v262029.v131027
