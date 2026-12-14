module
public import P.M94832

@[expose] public section

namespace w439130.v262029.v131027

open w387988 Matrix

private lemma w356476 {p : ℕ} [Fact p.Prime]
    {J N : Matrix (Fin 2) (Fin 2) (ZMod p)} (w513829 : w903213 J) (hc : N * J = J * N)
    (hd : N.det = 0) : N = 0 := by
  obtain ⟨w592256, hns⟩ := w513829
  rw [Matrix.trace_fin_two] at w592256
  rw [Matrix.det_fin_two] at hd
  have w213934 : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := Matrix.det_fin_two J
  have w206190 : J 1 1 = -J 0 0 := by linear_combination w592256
  have w450995 : J 1 0 ≠ 0 := by
    intro h0
    apply hns (J 0 0)
    rw [w213934, w206190, h0]
    ring
  have w931234 := congrFun (congrFun hc 1) 0
  have w614099 := congrFun (congrFun hc 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at w931234 w614099
  rw [w206190] at w931234
  have hsq : (J 1 0 * N 0 0 - J 0 0 * N 1 0) ^ 2 + J.det * N 1 0 ^ 2 = 0 := by
    rw [w213934, w206190]
    linear_combination (J 1 0) ^ 2 * hd - (J 1 0 * N 0 0) * w931234 + (J 1 0 * N 1 0) * w614099
  have w681292 : N 1 0 = 0 := by
    by_contra hn
    apply hns ((J 1 0 * N 0 0 - J 0 0 * N 1 0) / N 1 0)
    rw [div_pow]
    field_simp
    linear_combination hsq
  rw [w681292] at hsq w931234 w614099
  have w804507 : N 0 0 = 0 := by
    have : (J 1 0 * N 0 0) ^ 2 = 0 := by linear_combination hsq
    exact (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)).resolve_left w450995
  have w253953 : N 0 1 = 0 := by
    have : J 1 0 * N 0 1 = 0 := by linear_combination w614099
    exact (mul_eq_zero.mp this).resolve_left w450995
  have w480292 : N 1 1 = 0 := by
    have : J 1 0 * N 1 1 = 0 := by linear_combination w931234 + J 1 0 * w804507
    exact (mul_eq_zero.mp this).resolve_left w450995
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w804507, w253953, w681292, w480292]

private lemma w697268 {p : ℕ} [Fact p.Prime] {J g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (w513829 : w903213 J) (hc : g * J = J * g) (hg : g ^ p = 1) : g = 1 := by
  have w133564 : (g - 1) * J = J * (g - 1) := by rw [sub_mul, mul_sub, hc, one_mul, mul_one]
  have w462571 : (g - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right g), hg, one_pow, sub_self]
  have w557112 : (g - 1).det = 0 := by
    have := congrArg Matrix.det w462571
    rw [Matrix.det_pow, Matrix.det_zero] at this
    exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp this
  exact sub_eq_zero.mp (w356476 w513829 w133564 w557112)

private lemma w001955 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : g * J = -(J * g)) (hg : g ^ p = 1) :
    g * J = J * g := by
  have hsq : Commute (g ^ 2) J := by
    show g ^ 2 * J = J * g ^ 2
    rw [pow_two, mul_assoc, ha, mul_neg, ← mul_assoc, ha, neg_mul, neg_neg, mul_assoc]
  have hodd : 2 * ((p + 1) / 2) = p + 1 :=
    Nat.two_mul_div_two_of_even ((Fact.out : p.Prime).odd_of_ne_two hp2).add_one
  have hgg : (g ^ 2) ^ ((p + 1) / 2) = g := by rw [← pow_mul, hodd, pow_succ, hg, one_mul]
  have := (hsq.pow_left ((p + 1) / 2)).eq
  rwa [hgg] at this

theorem w930536 : w735220 := by
  intro p _ hp2 J g w513829 w564648 hg
  rcases w564648 with hc | ha
  · exact w697268 w513829 hc hg
  · have hc := w001955 hp2 ha hg
    have h2 : (2 : ZMod p) • (J * g) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hc]
      rw [ha, neg_add_cancel]
    have htwo : (2 : ZMod p) ≠ 0 := by
      have := ZMod.prime_ne_zero p 2 hp2
      simpa using this
    have w605446 : J * g = 0 := (smul_eq_zero.mp h2).resolve_left htwo
    have w492696 : J.det ≠ 0 := by simpa using w513829.2 0
    have w779381 : g.det = 0 := by
      have := congrArg Matrix.det w605446
      rw [Matrix.det_mul, Matrix.det_zero] at this
      exact (mul_eq_zero.mp this).resolve_left w492696
    have := congrArg Matrix.det hg
    rw [Matrix.det_pow, w779381, zero_pow (Fact.out : p.Prime).ne_zero, Matrix.det_one] at this
    exact absurd this zero_ne_one

end w439130.v262029.v131027
