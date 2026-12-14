module
public import P.M28044
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

@[expose] public section

noncomputable section
namespace w387988.w875162
open MvPowerSeries IsLocalRing Finsupp

section Ring
variable {R R' : Type} [CommRing R] [CommRing R']

theorem w325197 (μ : Fin 2 →₀ ℕ) : μ.degree = μ 0 + μ 1 := by rw [degree_eq_sum, Fin.sum_univ_two]

theorem w206394 {F : w599573 R} {T : ℕ} : (T : ℕ∞) ≤ F.order ↔ ∀ μ : Fin 2 →₀ ℕ, μ 0 + μ 1 < T → coeff μ F = 0 :=
  ⟨fun h μ hμ => coeff_of_lt_order (lt_of_lt_of_le (by rw [w325197]; exact_mod_cast hμ) h),
    fun h => nat_le_order fun μ hμ => h μ (w325197 μ ▸ hμ)⟩

theorem w528022 {F : w599573 R} (h : constantCoeff F = 0) : ∃ A B : w599573 R, F = X 0 * A + X 1 * B ∧
    (∀ μ, coeff μ A = coeff (μ + single 0 1) F) ∧ ∀ μ, coeff μ B = if μ 0 = 0 then coeff (μ + single 1 1) F else 0 := by
  obtain ⟨A, hA⟩ : ∃ A : w599573 R, ∀ μ, coeff μ A = coeff (μ + single 0 1) F := ⟨fun μ => coeff (μ + single 0 1) F, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : w599573 R, ∀ μ, coeff μ B = if μ 0 = 0 then coeff (μ + single 1 1) F else 0 :=
    ⟨fun μ => if μ 0 = 0 then coeff (μ + single 1 1) F else 0, fun _ => rfl⟩
  refine ⟨A, B, MvPowerSeries.ext fun μ => ?_, hA, hB⟩
  rw [map_add, X_def, X_def, coeff_monomial_mul, coeff_monomial_mul, one_mul, one_mul, hA, hB]
  by_cases h₀ : single 0 1 ≤ μ
  · have : μ 0 ≠ 0 := Nat.one_le_iff_ne_zero.1 (single_le_iff.1 h₀)
    simp [h₀, this, tsub_add_cancel_of_le h₀]
  · have e₀ : μ 0 = 0 := by simpa using h₀
    by_cases h₁ : single 1 1 ≤ μ
    · simp [h₀, h₁, e₀, tsub_add_cancel_of_le h₁]
    · obtain rfl : μ = 0 := Finsupp.ext (Fin.forall_fin_two.2 ⟨e₀, by simpa using h₁⟩)
      simpa using h

theorem w029867 {F : w599573 R} {T : ℕ} : (T : ℕ∞) ≤ F.order ↔ F ∈ Ideal.span {(X 0 : w599573 R), X 1} ^ T := by
  induction T generalizing F with
  | zero => simp
  | succ T ih =>
    rw [pow_succ']
    refine ⟨fun h => ?_, fun h => Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb =>
      (le_min ha hb).trans min_order_le_add⟩
    · rw [w206394] at h
      obtain ⟨A, B, e, hA, hB⟩ := w528022 (F := F) (h 0 T.succ_pos)
      refine e ▸ add_mem (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (ih.1 (w206394.2 fun μ hμ => ?_)))
        (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (ih.1 (w206394.2 fun μ hμ => ?_)))
      · exact (hA μ).trans (h _ (by simp; omega))
      · rw [hB, h _ (by simp; omega), ite_self]
    · obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 ha
      rw [Nat.cast_succ, add_comm]
      exact (add_le_add (one_le_order_iff_constCoeff_eq_zero.2 (by simp)) (ih.2 hb)).trans le_order_mul

theorem v797423 (K : Type) [Field K] : maximalIdeal (w599573 K) = Ideal.span {X 0, X 1} := by
  ext F
  rw [← pow_one (Ideal.span _), ← w029867, Nat.cast_one, one_le_order_iff_constCoeff_eq_zero, mem_maximalIdeal,
    mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

theorem w505742 (i j : Fin 2) (F : w599573 R) : pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  · ext μ
    simp only [coeff_pderiv, Finsupp.add_apply, single_eq_of_ne h, single_eq_of_ne h.symm, add_zero, add_right_comm μ]
    ring

theorem v718749 (i : Fin 2) (a b : w599573 R) : pderiv i (a * b) = a * pderiv i b + pderiv i a * b := by
  simp only [Derivation.leibniz, smul_eq_mul, mul_comm b]

theorem w029806 (i : Fin 2) (a b : w599573 R) : pderiv i (a + b) = pderiv i a + pderiv i b := map_add _ a b

theorem w646330 (i : Fin 2) (k : ℕ) (F : w599573 R) (μ : Fin 2 →₀ ℕ) :
    coeff μ ((pderiv i)^[k] F) = coeff (μ + single i k) F * ((μ i + 1).ascFactorial k : ℕ) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, coeff_pderiv, Nat.ascFactorial_succ, single_add, ← add_assoc]
    simp only [Finsupp.add_apply, single_eq_same]
    push_cast
    ring

def w830426 (D : R →+ R') : w599573 R →+ w599573 R' where
  toFun F := fun μ => D (coeff μ F)
  map_zero' := funext fun _ => D.map_zero
  map_add' _ _ := funext fun _ => D.map_add _ _

theorem w483769 (D : R →+ R') (F : w599573 R) (μ : Fin 2 →₀ ℕ) : coeff μ (w830426 D F) = D (coeff μ F) := rfl

def v728262 (D : R →+ R) : Prop := ∀ a b, D (a * b) = a * D b + D a * b

theorem v728262.w830426 {D : R →+ R} (h : v728262 D) : v728262 (w830426 D) := fun a b => by
  classical
  ext μ
  simp only [w483769, coeff_mul, map_sum, map_add, h _ _, Finset.sum_add_distrib]

theorem v728262.v042817 {D : R →+ R} (h : v728262 D) {s : Set R} {J : Ideal R} (h₁ : Ideal.span s ≤ J)
    (h₂ : ∀ a ∈ s, D a ∈ J) {a : R} (ha : a ∈ Ideal.span s) : D a ∈ J := by
  induction ha using Submodule.span_induction with
  | mem a ha => exact h₂ a ha
  | zero => simp
  | add a b _ _ ha hb => exact D.map_add a b ▸ J.add_mem ha hb
  | smul c a ha ih => exact (h c a).symm ▸ J.add_mem (J.mul_mem_left _ ih) (J.mul_mem_left _ (h₁ ha))

theorem v728262.pow {D : R →+ R} (h : v728262 D) (x : R) (n : ℕ) : D (x ^ (n + 1)) = (n + 1 : ℕ) * x ^ n * D x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, h, ih]
    push_cast
    ring

theorem v728262.v115335 {D : R →+ R} (h : v728262 D) (unit : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : R)) {J : Ideal R}
    (w513829 : ∀ a ∈ J, D a ∈ J) {x : R} (hx : x ∈ J.radical) : D x ∈ J.radical := by
  obtain ⟨n, hn⟩ := hx
  suffices ∀ n m, x ^ n * D x ^ (m + 1) ∈ J → D x ∈ J.radical from this n 0 (J.mul_mem_right _ hn)
  intro n
  induction n with
  | zero => exact fun m hm => ⟨m + 1, by simpa using hm⟩
  | succ n ih =>
    refine fun m hm => ih (m + 2) ((J.unit_mul_mem_iff_mem (unit n)).1 ?_)
    have := J.sub_mem (J.mul_mem_left (D x) (w513829 _ hm)) (J.mul_mem_left ((m + 1 : ℕ) * D (D x)) hm)
    rw [h, h.pow, h.pow] at this
    convert this using 1
    ring
end Ring

def v809484 (i : Fin 2) : w599573 ℂ →+ w599573 ℂ := (pderiv i : Derivation ℂ (w599573 ℂ) (w599573 ℂ)).toLinearMap.toAddMonoidHom

theorem w722917 (i : Fin 2) (F : w599573 ℂ) : v809484 i F = pderiv i F := rfl

theorem w962410 (i : Fin 2) : v728262 (v809484 i) := v718749 i

theorem w087434 (i : Fin 2) (μ : Fin 2 →₀ ℕ) (F : w599573 ℂ) :
    pderiv i (w721960 μ F) = w721960 μ (pderiv i F) := by
  rw [w721960, w721960, (Function.Commute.iterate_right (w505742 i 0) _).eq,
    (Function.Commute.iterate_right (w505742 i 1) _).eq]

theorem w361718 (i : Fin 2) (μ : Fin 2 →₀ ℕ) (F : w599573 ℂ) :
    w721960 (μ + single i 1) F = pderiv i (w721960 μ F) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp [w721960, Function.iterate_succ_apply', -Function.iterate_succ]
  · rw [w087434]
    simp [w721960]

theorem w278704 {P : (Fin 2 →₀ ℕ) → Prop} (h₀ : P 0) (h : ∀ μ i, P μ → P (μ + single i 1)) (μ : Fin 2 →₀ ℕ) : P μ := by
  have step : ∀ ν i k, P ν → P (ν + single i k) := fun ν i k hν => by
    induction k with
    | zero => simpa using hν
    | succ k ih => rw [single_add, ← add_assoc]; exact h _ _ ih
  have := step _ 1 (μ 1) (step 0 0 (μ 0) h₀)
  rwa [show 0 + single 0 (μ 0) + single 1 (μ 1) = μ from Finsupp.ext (Fin.forall_fin_two.2 (by simp))] at this

theorem w307439 (μ : Fin 2 →₀ ℕ) (F : w599573 ℂ) :
    coeff μ (shift F) = (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ • w721960 μ F := rfl

theorem w965808 (F : w599573 ℂ) : constantCoeff (shift F) = F := by
  simp [← coeff_zero_eq_constantCoeff_apply, w307439, w721960]

theorem w190701 (i : Fin 2) (F : w599573 ℂ) : w830426 (v809484 i) (shift F) = shift (pderiv i F) := by
  refine MvPowerSeries.ext fun μ => ?_
  rw [w483769, w307439, w307439, w722917, Derivation.map_smul, w087434]

theorem w772992 (i : Fin 2) (F : w599573 ℂ) : pderiv i (shift F) = w830426 (v809484 i) (shift F) := by
  refine MvPowerSeries.ext fun μ => ?_
  have e : ((μ + single i 1 : Fin 2 →₀ ℕ) 0).factorial * ((μ + single i 1 : Fin 2 →₀ ℕ) 1).factorial =
      (μ i + 1) * ((μ 0).factorial * (μ 1).factorial) := by
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [Nat.factorial_succ] <;> ring
  rw [coeff_pderiv, w483769, w307439, w307439, w722917, Derivation.map_smul, w361718, e,
    ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_mul (_ + 1), mul_inv,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 (μ i).succ_ne_zero)]

theorem w921419 {y : w599573 (w599573 ℂ)} (h : ∀ i, pderiv i y = w830426 (v809484 i) y) : shift (constantCoeff y) = y := by
  refine MvPowerSeries.ext (w278704 (by simp [w965808]) fun μ i ih => ?_)
  have : ((μ i : w599573 ℂ) + 1) ≠ 0 := fun e => by
    have := congrArg constantCoeff e
    simp only [map_add, map_natCast, map_one, map_zero] at this
    exact Nat.cast_add_one_ne_zero _ this
  refine mul_right_cancel₀ this ?_
  rw [← coeff_pderiv, ← coeff_pderiv, h, w772992, w483769, w483769, ih]

def w930311 : w599573 ℂ →+* w599573 (w599573 ℂ) := RingHom.mk'
  { toFun := shift
    map_one' := (congrArg shift (map_one _).symm).trans (w921419 fun i => by
      have := (w962410 i).w830426 1 1
      rw [one_mul, one_mul, mul_one, left_eq_add] at this
      rw [this, pderiv_one])
    map_mul' := fun a b => by
      rw [← w921419 (y := shift a * shift b) fun i => by
        rw [(w962410 i).w830426, v718749, w772992, w772992], map_mul, w965808,
        w965808] }
  fun a b => by
    change shift _ = shift a + shift b
    rw [← w921419 (y := shift a + shift b) fun i => by rw [w029806, map_add, w772992, w772992], map_add,
      w965808, w965808]

theorem w034158 (μ : Fin 2 →₀ ℕ) (F : w599573 ℂ) :
    constantCoeff (w721960 μ F) = coeff μ F * ((μ 1).factorial * (μ 0).factorial : ℕ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, w721960, w646330, w646330,
    show 0 + single 0 (μ 0) + single 1 (μ 1) = μ from Finsupp.ext (Fin.forall_fin_two.2 (by simp))]
  simp [Nat.one_ascFactorial, mul_assoc]

theorem w879445 : w944816 := by
  refine fun F T => ⟨⟨fun h v k hk => ?_, fun h => w206394.2 fun μ hμ => ?_⟩, v797423 ℂ ▸ w029867⟩
  · induction k generalizing F T with
    | zero => exact w206394.1 h 0 hk
    | succ k ih =>
      refine ih (w578634 v F) (T - 1) (w206394.2 fun μ hμ => ?_) (by omega)
      simp only [w578634, Fin.sum_univ_two, map_add, map_smul, coeff_pderiv]
      rw [w206394.1 h _ (by simp; omega), w206394.1 h _ (by simp; omega)]
      simp
  · let D : Fin 2 → Module.End ℂ (w599573 ℂ) := fun i => (pderiv i : Derivation ℂ (w599573 ℂ) (w599573 ℂ)).toLinearMap
    let P : Polynomial ℂ := ∑ j ∈ Finset.range (μ 0 + μ 1 + 1), Polynomial.monomial j
      (((μ 0 + μ 1).choose j : ℂ) * constantCoeff ((pderiv 0)^[j] ((pderiv 1)^[μ 0 + μ 1 - j] F)))
    have hP : P = 0 := Polynomial.funext fun t => by
      have c : Commute (t • D 0) (D 1) := Commute.smul_left (LinearMap.ext (w505742 0 1)) t
      have e : w578634 ![t, 1] = (t • D 0 + D 1 :) := funext fun G => by simp [w578634, D]
      have := h ![t, 1] _ hμ
      rw [e, ← Module.End.pow_apply, c.add_pow, LinearMap.sum_apply, map_sum] at this
      rw [Polynomial.eval_zero, ← this, Polynomial.eval_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_monomial, ← Nat.cast_comm, smul_pow, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul,
        Module.End.mul_apply, LinearMap.smul_apply, Module.End.pow_apply, Module.End.pow_apply, smul_eq_C_mul, map_mul,
        constantCoeff_C, nsmul_eq_mul, mul_assoc, mul_comm _ (t ^ j)]
      rfl
    have := congrArg (Polynomial.coeff · (μ 0)) hP
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range,
      show μ 0 < μ 0 + μ 1 + 1 by omega, if_true, Nat.add_sub_cancel_left, Polynomial.coeff_zero] at this
    have h₂ := (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne')
    exact (mul_eq_zero.1 ((w034158 μ F).symm.trans h₂)).resolve_right (Nat.cast_ne_zero.2 (by positivity))

end w387988.w875162
