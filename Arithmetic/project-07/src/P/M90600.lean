import P.M54061

open scoped BigOperators
namespace w439130.E.w735106
open w357961 MvPolynomial w949381

theorem w625052 {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ) (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

theorem w167399 {ι : Type} [Fintype ι] (n q p : ℕ) (hp : p.Prime)
    (hpq : ¬ (p : ℤ) ∣ q) (y z : ι → ℤ) (e : ι → ℕ) (P : MvPolynomial ι ℤ)
    (hP : aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) P = 0)
    (hz : ∀ l, (q : ℤ) ^ e l * z l ≡ y l [ZMOD (p : ℤ) ^ n]) : (p : ℤ) ^ n ∣ eval z P := by
  have w190203 : (q : ℚ) ≠ 0 := by
    rintro h
    exact hpq (by rw [show q = 0 by exact_mod_cast h]; exact dvd_zero _)
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with w134855
  set N : ℤ := ∑ d ∈ P.support, P.coeff d * ((q : ℤ) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with w902749
  have hN : N = 0 := by
    have h1 : (N : ℚ) = (q : ℚ) ^ D * aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, w902749]
      push_cast
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [algebraMap_int_eq, eq_intCast, mul_left_comm ((q : ℚ) ^ D),
        w625052 (q : ℚ) e d _ D (hW d hd)]
      have hy : ∀ i, (q : ℚ) ^ e i * ((y i : ℚ) / (q : ℚ) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ w190203)
      simp only [hy]
    have h2 : (N : ℚ) = 0 := by rw [h1, hP, mul_zero]
    exact_mod_cast h2
  have hcong : (q : ℤ) ^ D * eval z P ≡ N [ZMOD (p : ℤ) ^ n] := by
    rw [eval_eq', Finset.mul_sum, w902749]
    refine Int.ModEq.sum fun d hd => ?_
    rw [mul_left_comm ((q : ℤ) ^ D), w625052 (q : ℤ) e d z D (hW d hd)]
    exact ((Int.ModEq.prod fun i _ => (hz i).pow (d i)).mul_left _).mul_left _
  have hdvd : (p : ℤ) ^ n ∣ (q : ℤ) ^ D * eval z P := by
    rw [hN] at hcong
    exact (Int.modEq_zero_iff_dvd).mp hcong
  have hcop : IsCoprime ((p : ℤ) ^ n) ((q : ℤ) ^ D) := by
    refine IsCoprime.pow ?_
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => hpq (Int.natCast_dvd_natCast.mpr h))
  exact hcop.dvd_of_dvd_mul_left hdvd

theorem w399896 : w856905 := by
  intro ι κ φ _ _ _ n s k pl w y e ρ q p z hp hpq hρ hw hz
  refine ⟨fun v => ?_, fun c => w167399 n q p hp hpq y z e (ρ c) (hρ c) hz⟩
  intro l
  rcases v with _ | i | ⟨i, g⟩
  · simp [w565859, w339329, w491099]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [w565859, w339329, w491099]
    · simp only [w565859, w339329, w491099, eval_X]
      rw [← hw j j.isLt f]
      exact hz _
    · simp only [w565859, w339329, w491099]
      split_ifs
      · exact hz m
      · simp
    · simp [w565859, w339329, w491099]
  · simp only [w565859, w339329, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;> simp [w491099]

end w439130.E.w735106
