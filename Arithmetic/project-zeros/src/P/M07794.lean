module
public import P.M10891
public import P.M26687
public import P.M65960
public import P.M44294

@[expose] public section

noncomputable section
namespace w883580.Field.v640539
open w357961
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem v855644 {a : O} (ha : a ≠ 0) (n : ℕ) : B.val (a ^ n) = n * B.val a := by
  have h1 : B.val (1 : O) = 0 := by
    have h := B.v939105 (one_ne_zero (α := O)) (one_ne_zero (α := O))
    rw [mul_one] at h
    omega
  induction n with
  | zero => simpa using h1
  | succ k ih =>
    rw [pow_succ, B.v939105 (pow_ne_zero k ha) ha, ih]
    ring

theorem w612043 (a : O) (e n : ℕ) (k : Unit) (i : Fin e) :
    a ^ n ∣ w904492.w781849 (a, 1) e k i - (w904492.w781849 (a, 1) n * w904492.trunc O n e) k i := by
  simp only [w904492.w781849, w904492.trunc, Matrix.mul_apply, one_pow, mul_one, mul_ite, mul_zero]
  by_cases h : (i : ℕ) < n
  · rw [Finset.sum_eq_single (⟨i, h⟩ : Fin n)]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (Fin.ext hji) hj
    · intro hj
      exact absurd (Finset.mem_univ _) hj
  · rw [Finset.sum_eq_zero]
    · rw [sub_zero]
      exact pow_dvd_pow a (not_lt.1 h)
    · intro j _
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (hji ▸ j.2) h

theorem w137944 {a : O} (ha : a ≠ 0) {e n : ℕ} {Γ : M.Sub (Fin e)} {H : M.Sub (Fin n)}
    (w513829 : Γ.map (w904492.trunc 𝔽 n e) ≤ H) :
    B.v847465 (w904492.w781849 (a, 1) e) (B.w199037 Γ) ≤
      B.v847465 (w904492.w781849 (a, 1) n) (B.w199037 H) ⊔ B.T.w857491 ((n * B.val a : ℕ) : ℝ) (B.T.o.pow Unit) := by
  have hY := B.w087250 Γ
  have h1 := B.w703232 (pow_ne_zero n ha) (w612043 a e n) hY.1.1 hY.1.2.1
  rw [v855644 B ha n] at h1
  refine h1.trans (sup_le_sup_right ?_ _)
  rw [← B.w560156]
  apply (B.w967652 _).monotone_l
  have w592256 : toF (𝔽 := 𝔽) (w904492.trunc O n e) = w904492.trunc 𝔽 n e := by
    ext i j
    simp only [toF, Matrix.map_apply, w904492.trunc]
    split_ifs <;> simp
  calc B.v847465 (w904492.trunc O n e) (B.w199037 Γ) ≤ B.w199037 (Γ.map (toF (𝔽 := 𝔽) (w904492.trunc O n e))) := B.w536965 _ Γ
    _ = B.w199037 (Γ.map (w904492.trunc 𝔽 n e)) := by rw [w592256]
    _ ≤ B.w199037 H := B.w199037.monotone w513829

end w883580.Field.v640539
