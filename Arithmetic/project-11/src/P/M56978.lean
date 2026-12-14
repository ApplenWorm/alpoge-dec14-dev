import P.M58491

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w980814
open w357961 w439130 w439130.E MvPolynomial w949381 v823908

private theorem w625052 {ι R : Type} [Fintype ι] [CommMonoid R] (q : R)
    (e d : ι → ℕ) (x : ι → R) (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

private theorem w167399 {ι : Type} [Finite ι] (n q p : ℕ) (hp : p.Prime)
    (hpq : ¬ (p : ℤ) ∣ q) (y z : ι → ℤ) (e : ι → ℕ) (P : MvPolynomial ι ℤ)
    (hP : aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) P = 0)
    (hz : ∀ l, (q : ℤ) ^ e l * z l ≡ y l [ZMOD (p : ℤ) ^ n]) : (p : ℤ) ^ n ∣ eval z P := by
  have := Fintype.ofFinite ι
  have w190203 : (q : ℚ) ≠ 0 := by
    exact_mod_cast fun h : q = 0 => hpq (by simp [h])
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i
  have hD : ∀ d ∈ P.support, ∑ i, e i * d i ≤ D :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set N : ℤ := ∑ d ∈ P.support, P.coeff d * ((q : ℤ) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i)
    with hN
  have w595136 : N = 0 := by
    have h : (N : ℚ) = (q : ℚ) ^ D * aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, hN]
      push_cast
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [algebraMap_int_eq, eq_intCast, mul_left_comm ((q : ℚ) ^ D),
        w625052 (q : ℚ) e d _ D (hD d hd)]
      simp only [mul_div_cancel₀ _ (pow_ne_zero _ w190203)]
    have h0 : (N : ℚ) = 0 := by rw [h, hP, mul_zero]
    exact_mod_cast h0
  have hcong : (q : ℤ) ^ D * eval z P ≡ N [ZMOD (p : ℤ) ^ n] := by
    rw [eval_eq', Finset.mul_sum, hN]
    refine Int.ModEq.sum fun d hd => ?_
    rw [mul_left_comm ((q : ℤ) ^ D), w625052 (q : ℤ) e d z D (hD d hd)]
    exact ((Int.ModEq.prod fun i _ => (hz i).pow (d i)).mul_left _).mul_left _
  have hcop : IsCoprime ((p : ℤ) ^ n) ((q : ℤ) ^ D) := by
    refine IsCoprime.pow ?_
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => hpq (Int.natCast_dvd_natCast.mpr h)
  rw [w595136] at hcong
  exact hcop.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp hcong)

theorem w602794 :
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (pl : ℕ → φ → ι)
      (w : ℕ → φ → ℤ) (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ)
      (q p : ℕ) (z : ι → ℤ),
      p.Prime → ¬ (p : ℤ) ∣ q →
      (∀ i, aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      w093809 q ((p : ℤ) ^ n) y e z →
      (∀ v, w093809 q ((p : ℤ) ^ n) (w061883 (s := s) (k := k) n y w ρ pl v)
          (w479237 (s := s) (k := k) n e pl v)
          (w193424 (s := s) (k := k) n z ρ (fun j f => X (pl j f)) v)) ∧
        ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c) := by
  intro ι κ φ _ _ _ n s k pl w y e ρ q p z hp hpq hρ hw hz
  refine ⟨fun v => ?_, fun c => w167399 n q p hp hpq y z e (ρ c) (hρ c) hz⟩
  intro l
  rcases v with _ | i | ⟨i, g⟩
  · simp [w061883, w479237, w193424]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [w061883, w479237, w193424]
    · simp only [w061883, w479237, w193424, eval_X]
      rw [← hw j j.isLt f]
      exact hz _
    · simp only [w061883, w479237, w193424]
      split_ifs
      · exact hz m
      · simp
    · simp [w061883, w479237, w193424]
  · simp only [w061883, w479237, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;> simp [w193424]

end w403962.w980814
