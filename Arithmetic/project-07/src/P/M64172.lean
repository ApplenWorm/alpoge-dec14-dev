module
public import P.M88718

@[expose] public section

noncomputable section

namespace w439130.v648205.w626428
namespace v384566.w340436

open MvPolynomial
open scoped Polynomial

variable {K : Type*} [Field K]

theorem w288718 (p : K[X][X]) (j k : ℕ) :
    ((Polynomial.Bivariate.swap p).coeff j).coeff k = (p.coeff k).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, Polynomial.coeff_add, hf, hg]
    | monomial m r =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      by_cases hm : m = j <;> by_cases hn : n = k <;> simp [Polynomial.coeff_monomial, hm, hn]

theorem w357857 (c : K[X]) :
    (c.map Polynomial.C - Polynomial.C c).natDegree = c.natDegree := by
  rw [Polynomial.natDegree_sub_C,
    Polynomial.natDegree_map_eq_of_injective (Polynomial.C_injective) c]

theorem w395958 {Φ : K[X][X]} {c : K[X]} {i : ℕ}
    (hi : Φ.coeff i = c) (hc : 0 < c.natDegree)
    (hdvd : Φ ∣ c.map Polynomial.C - Polynomial.C c) : c.natDegree ≤ Φ.natDegree := by
  classical
  set D : K[X][X] := c.map Polynomial.C - Polynomial.C c with hD
  obtain ⟨χ, hχ⟩ := hdvd
  have w797783 : D.natDegree = c.natDegree := w357857 c
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hlc : c.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hc0
  have w486632 : D.leadingCoeff = Polynomial.C c.leadingCoeff := by
    rw [Polynomial.leadingCoeff, w797783, hD, Polynomial.coeff_sub,
      Polynomial.coeff_C_of_ne_zero (Nat.pos_iff_ne_zero.mp hc), sub_zero, Polynomial.coeff_map]
    rfl
  have hD0 : D ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at w797783; omega
  have w599326 : Polynomial.Bivariate.swap D = -D := by
    rw [hD, map_sub, Polynomial.Bivariate.swap_C, Polynomial.Bivariate.swap_map_C, neg_sub]
  have w120671 : Φ ≠ 0 := by rintro rfl; exact hD0 (by simpa using hχ)
  have w549795 : χ ≠ 0 := by rintro rfl; exact hD0 (by simpa using hχ)
  have w249444 : Polynomial.Bivariate.swap Φ ≠ 0 := by
    simpa using (Polynomial.Bivariate.swap (R := K)).injective.ne w120671
  have w522551 : Polynomial.Bivariate.swap χ ≠ 0 := by
    simpa using (Polynomial.Bivariate.swap (R := K)).injective.ne w549795
  have w664572 : c.natDegree ≤ (Polynomial.Bivariate.swap Φ).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    intro h
    have := congrArg (fun q : K[X] => q.coeff i) h
    simp only [w288718, hi, Polynomial.coeff_zero] at this
    exact hlc this
  have w728137 : Polynomial.Bivariate.swap D =
      Polynomial.Bivariate.swap Φ * Polynomial.Bivariate.swap χ := by
    rw [hχ, map_mul]
  have w416158 := congrArg Polynomial.natDegree w728137
  rw [Polynomial.natDegree_mul w249444 w522551, w599326, Polynomial.natDegree_neg, w797783] at w416158
  have w315430 : (Polynomial.Bivariate.swap χ).natDegree = 0 := by omega
  set w := (Polynomial.Bivariate.swap χ).coeff 0 with hw
  have w583293 : Polynomial.Bivariate.swap χ = Polynomial.C w :=
    Polynomial.eq_C_of_natDegree_eq_zero w315430
  have hw0 : w ≠ 0 := by
    intro h; rw [h, map_zero] at w583293; exact w522551 w583293
  have w179762 := congrArg Polynomial.leadingCoeff w728137
  rw [w583293, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, w599326,
    Polynomial.leadingCoeff_neg, w486632] at w179762
  have w642418 : w.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree w179762
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_C,
      Polynomial.natDegree_mul (Polynomial.leadingCoeff_ne_zero.mpr w249444) hw0] at h1
    omega
  obtain ⟨e, he⟩ : ∃ e : K, w = Polynomial.C e := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero w642418⟩
  have he0 : e ≠ 0 := by
    intro h; rw [h, map_zero] at he; exact hw0 he
  have w430986 : χ = Polynomial.C (Polynomial.C e) := by
    rw [← Polynomial.Bivariate.swap_swap_apply χ, w583293, he, Polynomial.Bivariate.swap_C_C]
  have hfin := congrArg Polynomial.natDegree hχ
  rw [w430986, Polynomial.natDegree_mul_C (by simpa using he0), w797783] at hfin
  exact hfin.le

end v384566.w340436

end w439130.v648205.w626428
