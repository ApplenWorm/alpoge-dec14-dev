module
public import P.M35514

@[expose] public section

namespace w387988.w533159

open NumberField IsDedekindDomain Polynomial WithZero

section Congruence

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀]
  (v : Valuation R Γ₀)

private theorem w514396 [Nontrivial Γ₀] {x y : R} (hx : v x ≤ 1)
    (hy : v y ≤ 1) (hxy : v (x - y) < 1) (n : ℕ) : v (x ^ n - y ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n by ring]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' hx).trans_lt ih
    · exact (mul_le_of_le_one_right' ((v.map_pow _ _).trans_le (pow_le_one' hy _))).trans_lt hxy

private theorem w989047 {P : R[X]} (hP : ∀ k, v (P.coeff k) ≤ 1) {x : R}
    (hx : v x ≤ 1) : v (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine v.map_sum_le fun k _ ↦ ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hP k) (pow_le_one' hx _)

private theorem w737815 [Nontrivial Γ₀] {P : R[X]}
    (hP : ∀ k, v (P.coeff k) ≤ 1) {x y : R} (hx : v x ≤ 1) (hy : v y ≤ 1) (hxy : v (x - y) < 1) :
    v (P.eval x - P.eval y) < 1 := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun k _ ↦ ?_
  rw [← mul_sub, map_mul]
  exact (mul_le_of_le_one_left' (hP k)).trans_lt (w514396 v hx hy hxy k)

end Congruence

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private theorem w127430 {x : ℤᵐ⁰} (hx0 : x ≠ 0) (hx : x < 1) : log x < 0 :=
  (log_lt_iff_lt_exp hx0).2 (by simpa using hx)

private theorem w424115 {x : ℤᵐ⁰} (hx : x ≤ 1) : log x ≤ 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact (log_le_iff_le_exp hx0).2 (by simpa using hx)

private theorem w077162 {y : F} (hy0 : y ≠ 0) (hy : v.valuation F y < 1) :
    1 ≤ w831729 v y := by
  have := w127430 ((Valuation.ne_zero_iff _).2 hy0) hy
  rw [w831729]
  omega

private theorem w888074 {x y r : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : x * y = r ^ 2) :
    log (v.valuation F x) + log (v.valuation F y) = 2 * log (v.valuation F r) := by
  have hxy := congrArg (fun t ↦ log (v.valuation F t)) h
  simp only [map_mul, map_pow, log_pow, nsmul_eq_mul] at hxy
  rw [log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)] at hxy
  exact_mod_cast hxy

private theorem w222427 {τ : F ≃ₐ[ℚ] F} {A B : F[X]} {z a : F}
    (ha : v.valuation F a ≤ 1) (w035608 : v.valuation F (τ a) ≤ 1)
    (hA : ∀ k, v.valuation F (A.coeff k) ≤ 1) (hB : ∀ k, v.valuation F (B.coeff k) ≤ 1)
    (w364312 : w826430 A B a (τ a) = 0) (hsq : ∃ q : ℚ, (z - a) * τ (z - a) = (q : F) ^ 2)
    (hza : z ≠ a) (w472461 : log (v.valuation F (z - a)) = -1) :
    1 < v.valuation F (τ z) ∨ v.valuation F (w826430 A B z (τ z)) < 1 := by
  obtain ⟨q, hq⟩ := hsq
  have w551961 : τ (z - a) ≠ 0 := (map_ne_zero τ).2 (sub_ne_zero.2 hza)
  have heven := w888074 v (sub_ne_zero.2 hza) w551961 hq
  rw [map_sub τ] at heven
  rcases lt_trichotomy (v.valuation F (τ z - τ a)) 1 with hlt | heq | hgt
  · right
    have w369315 : v.valuation F (z - a) < 1 := by
      have h := (log_lt_iff_lt_exp ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hza))).1
        (show log (v.valuation F (z - a)) < 0 by omega)
      simpa using h
    have w445545 : v.valuation F (τ z) ≤ 1 := by
      simpa using Valuation.map_add_le _ hlt.le w035608
    have hL : w826430 A B z (τ z) = (z - a) * A.eval (τ z) +
        a * (A.eval (τ z) - A.eval (τ a)) + (B.eval (τ z) - B.eval (τ a)) := by
      rw [← sub_zero (w826430 A B z (τ z)), ← w364312, w826430, w826430]
      ring
    rw [hL]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [map_mul]
      exact (mul_le_of_le_one_right' (w989047 _ hA w445545)).trans_lt w369315
    · rw [map_mul]
      exact (mul_le_of_le_one_left' ha).trans_lt
        (w737815 _ hA w445545 w035608 hlt)
    · exact w737815 _ hB w445545 w035608 hlt
  · rw [heq, log_one] at heven
    omega
  · left
    by_contra h
    exact absurd hgt (not_lt.2 (Valuation.map_sub_le _ (not_lt.1 h) w035608))

open scoped Classical in
theorem w371001 : w129652 := by
  intro F _ _ τ M p A B v z hR _ hA hB hL hsq w484762 w917961 w562577
  have w718960 : ∀ i, p i ∈ w558453 τ p := fun i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have w272840 : ∀ i, τ (p i) ∈ w558453 τ p := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j ↦ τ (p j)) (Finset.mem_univ i))
  have hS : 0 ≤ ∑ ρ ∈ w558453 τ p \ Finset.univ.image p,
      (if v.valuation F (z - ρ) < 1 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl
  have w333658 : 0 ≤ (if 1 < v.valuation F z then (1 : ℝ) else 0) := ite_nonneg zero_le_one le_rfl
  have w209493 : 0 ≤ (if 1 < v.valuation F (τ z) then (1 : ℝ) else 0) :=
    ite_nonneg zero_le_one le_rfl
  have w262360 : (0 : ℝ) ≤ w831729 v (w826430 A B z (τ z)) := Nat.cast_nonneg _
  have w022392 : (0 : ℝ) ≤ ∑ i, (w831729 v (z - p i) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  by_cases hz : 1 < v.valuation F z
  · simp only [hz, ↓reduceIte]
    linarith
  obtain ⟨ρ, w887066, hρ⟩ := w562577.resolve_left hz
  by_cases w037296 : ρ ∈ Finset.univ.image p
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 w037296
    have hzi : z ≠ p i := fun h ↦ w484762 (h ▸ w718960 i)
    have hi : (w831729 v (z - p i) : ℝ) ≤ ∑ j, (w831729 v (z - p j) : ℝ) :=
      Finset.single_le_sum (f := fun j ↦ (w831729 v (z - p j) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
    have h1 := w077162 v (sub_ne_zero.2 hzi) hρ
    by_cases h2 : 2 ≤ w831729 v (z - p i)
    · have h2' : (2 : ℝ) ≤ w831729 v (z - p i) := by exact_mod_cast h2
      linarith
    have w472461 : log (v.valuation F (z - p i)) = -1 := by
      have := w424115 hρ.le
      rw [w831729] at h1 h2
      omega
    rcases w222427 v (hR _ (w718960 i)) (hR _ (w272840 i)) hA hB (hL i) (hsq i) hzi
      w472461 with w445545 | w980278
    · simp only [w445545, ↓reduceIte]
      linarith
    · have w860464 : (1 : ℝ) ≤ w831729 v (z - p i) := by exact_mod_cast h1
      have w831488 : (1 : ℝ) ≤ w831729 v (w826430 A B     z (τ z)) := by
        exact_mod_cast w077162 v w917961 w980278
      linarith
  · have w653026 := Finset.single_le_sum
      (f := fun ρ ↦ if v.valuation F (z - ρ) < 1 then (1 : ℝ) else 0)
      (fun _ _ ↦ ite_nonneg zero_le_one le_rfl) (Finset.mem_sdiff.2 ⟨w887066, w037296⟩)
    simp only [hρ, ↓reduceIte] at w653026
    linarith

end w387988.w533159
