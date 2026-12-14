import Mathlib
import P.M81519
import P.M22680

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.V.w858550

open Polynomial

noncomputable section

variable {w131897 : Type} [Field w131897]

theorem w007862 (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (D : Derivation R A A) :
    ∃ φ : B →+ B, (∀ a : A, φ (algebraMap A B a) = algebraMap A B (D a)) ∧
      ∀ x y : B, φ (x * y) = x * φ y + y * φ x := by
  obtain ⟨D', hD', -⟩ := w733392.G.w850572 R A B M D
  exact ⟨D'.toLinearMap.toAddMonoidHom, hD', fun x y => by simp⟩

theorem w253235 (D : Derivation ℤ w131897[X] w131897[X]) :
    ∃ φ : RatFunc w131897 →+ RatFunc w131897,
      (∀ a : w131897[X], φ (algebraMap w131897[X] (RatFunc w131897) a) = algebraMap w131897[X] (RatFunc w131897) (D a)) ∧
      ∀ x y : RatFunc w131897, φ (x * y) = x * φ y + y * φ x :=
  @w007862 ℤ w131897[X] (RatFunc w131897) _ _ _ _ (Ring.toIntAlgebra _) _ _ (nonZeroDivisors w131897[X]) _ D

def w288164 (φ : RatFunc w131897 →+ RatFunc w131897) (h : ∀ a b, φ (a * b) = a * φ b + b * φ a) :
    Derivation ℤ (RatFunc w131897) (RatFunc w131897) where
  toFun := φ
  map_add' := φ.map_add
  map_smul' n z := by
    rw [RingHom.id_apply, Algebra.smul_def, eq_intCast, ← zsmul_eq_mul]
    exact map_zsmul φ n z
  map_one_eq_zero' := by
    have h1 := h 1 1
    simp only [mul_one, one_mul] at h1
    change φ 1 = 0
    linear_combination -h1
  leibniz' a b := by
    change φ (a * b) = a * φ b + b * φ a
    exact h a b

def w287158 : Derivation ℤ (RatFunc w131897) (RatFunc w131897) :=
  w288164 (w253235 ((derivative' (R := w131897)).restrictScalars ℤ)).choose
    (w253235 ((derivative' (R := w131897)).restrictScalars ℤ)).choose_spec.2

theorem w427781 (p : w131897[X]) :
    w287158 (algebraMap w131897[X] (RatFunc w131897) p) = algebraMap w131897[X] (RatFunc w131897) (derivative p) :=
  (w253235 ((derivative' (R := w131897)).restrictScalars ℤ)).choose_spec.1 p

def w237790 (δ : Derivation ℤ w131897 w131897) : Derivation ℤ w131897[X] w131897[X] :=
  @Differential.mapCoeffs w131897 _ ⟨δ⟩

theorem w159833 (δ : Derivation ℤ w131897 w131897) (p : w131897[X]) (i : ℕ) :
    (w237790 δ p).coeff i = δ (p.coeff i) :=
  @Differential.coeff_mapCoeffs w131897 _ ⟨δ⟩ p i

def v426578 (δ : Derivation ℤ w131897 w131897) : Derivation ℤ (RatFunc w131897) (RatFunc w131897) :=
  w288164 (w253235 (w237790 δ)).choose (w253235 (w237790 δ)).choose_spec.2

theorem w759031 (δ : Derivation ℤ w131897 w131897) (p : w131897[X]) :
    v426578 δ (algebraMap w131897[X] (RatFunc w131897) p) = algebraMap w131897[X] (RatFunc w131897) (w237790 δ p) :=
  (w253235 (w237790 δ)).choose_spec.1 p

theorem w591455 (c : w131897) :
    algebraMap w131897[X] (RatFunc w131897) (Polynomial.C c) = algebraMap w131897 (RatFunc w131897) c := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem w432342 : w287158 (RatFunc.X : RatFunc w131897) = 1 := by
  rw [← RatFunc.algebraMap_X, w427781, derivative_X, map_one]

theorem w145917 (c : w131897) : w287158 (algebraMap w131897 (RatFunc w131897) c) = 0 := by
  rw [← w591455, w427781, derivative_C, map_zero]

theorem w630921 (δ : Derivation ℤ w131897 w131897) : v426578 δ (RatFunc.X : RatFunc w131897) = 0 := by
  have h : w237790 δ (X : w131897[X]) = 0 := by
    ext i; rw [w159833, coeff_X]; split_ifs <;> simp
  rw [← RatFunc.algebraMap_X, w759031, h, map_zero]

theorem w625661 (δ : Derivation ℤ w131897 w131897) (c : w131897) :
    v426578 δ (algebraMap w131897 (RatFunc w131897) c) = algebraMap w131897 (RatFunc w131897) (δ c) := by
  have h : w237790 δ (Polynomial.C c) = Polynomial.C (δ c) := by
    ext i; rw [w159833, coeff_C, coeff_C]; split_ifs <;> simp
  rw [← w591455, w759031, h, w591455]

theorem w089394 (δ : Derivation ℤ w131897 w131897) (p : w131897[X]) :
    derivative (w237790 δ p) = w237790 δ (derivative p) := by
  ext i
  rw [coeff_derivative, w159833, w159833, coeff_derivative, Derivation.leibniz]
  have h : δ ((i : w131897) + 1) = 0 := by
    rw [← Nat.cast_succ]; exact δ.map_natCast _
  rw [h, smul_zero, zero_add, smul_eq_mul, mul_comm]

theorem v473848 (δ : Derivation ℤ w131897 w131897) (z : RatFunc w131897) : w287158 (v426578 δ z) = v426578 δ (w287158 z) := by
  have hC : ∀ a b : RatFunc w131897, w287158 (v426578 δ (a * b)) - v426578 δ (w287158 (a * b)) =
      a * (w287158 (v426578 δ b) - v426578 δ (w287158 b)) + b * (w287158 (v426578 δ a) - v426578 δ (w287158 a)) := by
    intro a b
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have hP : ∀ p : w131897[X], w287158 (v426578 δ (algebraMap w131897[X] (RatFunc w131897) p)) -
      v426578 δ (w287158 (algebraMap w131897[X] (RatFunc w131897) p)) = 0 := by
    intro p
    rw [w759031, w427781, w427781, w759031, w089394, sub_self]
  have hd : algebraMap w131897[X] (RatFunc w131897) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap w131897[X] (RatFunc w131897) z.num = z * algebraMap w131897[X] (RatFunc w131897) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := hC z (algebraMap w131897[X] (RatFunc w131897) z.denom)
  rw [← hz, hP, hP, mul_zero, zero_add] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hd)

theorem w031183 (z : RatFunc w131897) : w733392.w053562 z = w287158 z := by
  have hd : algebraMap w131897[X] (RatFunc w131897) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap w131897[X] (RatFunc w131897) z.num = z * algebraMap w131897[X] (RatFunc w131897) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := congrArg w287158 hz
  rw [Derivation.leibniz, w427781, w427781, smul_eq_mul, smul_eq_mul] at h
  rw [w733392.w053562, map_sub, map_mul, map_mul, div_eq_iff (pow_ne_zero 2 hd)]
  linear_combination (algebraMap w131897[X] (RatFunc w131897) z.denom) * h -
    (algebraMap w131897[X] (RatFunc w131897) (derivative z.denom)) * hz

theorem w716400 [CharZero w131897] (z : RatFunc w131897) (hz : w287158 z = 0) :
    ∃ c : w131897, z = algebraMap w131897 (RatFunc w131897) c := by
  by_cases w333658 : z = 0
  · exact ⟨0, by rw [w333658, map_zero]⟩
  have w549597 : z.num ≠ 0 := fun h => w333658 (RatFunc.num_eq_zero_iff.mp h)
  rw [← w031183, w733392.w053562, div_eq_zero_iff] at hz
  have h1 : derivative z.num * z.denom - z.num * derivative z.denom = 0 := by
    rcases hz with h | h
    · exact (map_eq_zero_iff _ (RatFunc.algebraMap_injective w131897)).mp h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h)
        (RatFunc.algebraMap_ne_zero z.denom_ne_zero)
  have w815542 : derivative z.num = 0 := by
    by_contra w713276
    have hdvd : z.num ∣ derivative z.num :=
      (RatFunc.isCoprime_num_denom z).dvd_of_dvd_mul_right ⟨derivative z.denom, sub_eq_zero.mp h1⟩
    have hle := natDegree_le_of_dvd hdvd w713276
    have w795580 : z.num.natDegree ≠ 0 := fun h0 => w713276 (by rw [eq_C_of_natDegree_eq_zero h0]; simp)
    exact absurd (natDegree_derivative_lt w795580) (not_lt.mpr hle)
  have w594804 : derivative z.denom = 0 := by
    rw [w815542, zero_mul, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left w549597
  obtain ⟨a, ha⟩ : ∃ a, z.num = Polynomial.C a := ⟨_, eq_C_of_derivative_eq_zero w815542⟩
  obtain ⟨b, hb⟩ : ∃ b, z.denom = Polynomial.C b := ⟨_, eq_C_of_derivative_eq_zero w594804⟩
  refine ⟨a / b, ?_⟩
  rw [← RatFunc.num_div_denom z, ha, hb, w591455, w591455, map_div₀]

end

end w733392.V.w858550
