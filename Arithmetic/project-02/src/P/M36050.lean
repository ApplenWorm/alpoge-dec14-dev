module
public import P.M77983

@[expose] public section

namespace w439130.V.w850248

section Local
variable {K : Type} [Field K] [CharZero K]

theorem w930928 (d : Derivation ℚ K K) {y z : K} (hy : y ≠ 0) (hz : z ≠ 0) :
    d (y * z) / (y * z) = d y / y + d z / z := by
  rw [div_add_div _ _ hy hz, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem w308507 (d : Derivation ℚ K K) {y : K} (hy : y ≠ 0) (n : ℕ) :
    d (y ^ n) / y ^ n = n * (d y / y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, w930928 d (pow_ne_zero n hy) hy, ih]
    push_cast
    ring

theorem w318021 (d : Derivation ℚ K K) {y : K} (hy : y ≠ 0) :
    d y⁻¹ / y⁻¹ = -(d y / y) := by
  have h := w930928 d hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, Derivation.map_one_eq_zero, zero_div] at h
  linear_combination -h

theorem w186518 (d : Derivation ℚ K K) {y : K} (hy : y ≠ 0) (n : ℤ) :
    d (y ^ n) / y ^ n = n * (d y / y) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact w308507 d hy k
  | negSucc k =>
    rw [zpow_negSucc, w318021 d (pow_ne_zero _ hy), w308507 d hy, Int.cast_negSucc]
    push_cast
    ring

theorem w385316 (v : Valuation K (WithZero (Multiplicative ℤ))) (B : Subalgebra ℚ K)
    (hB : ∀ b ∈ B, v b ≤ 1) (r : ℚ) (hr : r ≠ 0) : v (r : K) = 1 := by
  have h1 : v (r : K) ≤ 1 := hB _ (by simpa using B.algebraMap_mem r)
  have h2 : v ((r : K)⁻¹) ≤ 1 := by
    simpa using hB _ (B.algebraMap_mem r⁻¹)
  apply le_antisymm h1
  calc (1 : WithZero (Multiplicative ℤ)) = v ((r : K) * (r : K)⁻¹) := by
        rw [mul_inv_cancel₀ (by exact_mod_cast hr), map_one]
    _ = v (r : K) * v ((r : K)⁻¹) := map_mul v _ _
    _ ≤ v (r : K) * 1 := mul_le_mul_right h2 _
    _ = v (r : K) := mul_one _

theorem w390351 (v : Valuation K (WithZero (Multiplicative ℤ))) (B : Subalgebra ℚ K)
    (hB : ∀ b ∈ B, v b ≤ 1) (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    {q : K} (w190203 : q ≠ 0) (hq : v q < 1) (w877104 : d q = 0) {x : K} (hx : x ≠ 0) :
    ∃ a ∈ B, ∃ b ∈ B, v a = 1 ∧ v b = 1 ∧ v (d x / x) ≤ max (v (d a)) (v (d b)) := by
  obtain ⟨α, hα⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hx)
  obtain ⟨β, hβ⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr w190203)
  have w885866 : Multiplicative.toAdd β < 0 := by
    have h : (β : WithZero (Multiplicative ℤ)) < ((1 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.coe_one, hβ]
      exact hq
    exact WithZero.coe_lt_coe.mp h
  have hw : v (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = 1 := by
    rw [map_mul, map_zpow₀, map_zpow₀, ← hα, ← hβ, ← WithZero.coe_zpow, ← WithZero.coe_zpow, ← WithZero.coe_mul,
      ← WithZero.coe_one, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul]
    ring
  obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit _ hw
  have w055743 : b ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hvb]; exact one_ne_zero)
  have hva : v a = 1 := by rw [← hab, map_mul, hw, hvb, one_mul]
  have ha0 : a ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hva]; exact one_ne_zero)
  have hxe : x ^ (-Multiplicative.toAdd β) ≠ 0 := zpow_ne_zero _ hx
  have w221290 : q ^ Multiplicative.toAdd α ≠ 0 := zpow_ne_zero _ w190203
  have w036682 : d (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) /
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = ((-Multiplicative.toAdd β : ℤ) : K) * (d x / x) := by
    rw [w930928 d hxe w221290, w186518 d hx, w186518 d w190203, w877104]
    simp
  have hquot : x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α = a * b⁻¹ := by
    rw [← hab, mul_assoc, mul_inv_cancel₀ w055743, mul_one]
  have hE : v ((-Multiplicative.toAdd β : ℤ) : K) = 1 := by
    have h := w385316 v B hB ((-Multiplicative.toAdd β : ℤ) : ℚ) (by exact_mod_cast (by omega))
    rwa [Rat.cast_intCast] at h
  refine ⟨a, ha, b, hb, hva, hvb, ?_⟩
  calc v (d x / x) = v (((-Multiplicative.toAdd β : ℤ) : K) * (d x / x)) := by rw [map_mul, hE, one_mul]
    _ = v (d a / a - d b / b) := by
        rw [← w036682, hquot, w930928 d ha0 (inv_ne_zero w055743), w318021      d w055743]
        ring_nf
    _ ≤ max (v (d a / a)) (v (d b / b)) := Valuation.map_sub v _ _
    _ = max (v (d a)) (v (d b)) := by rw [map_div₀, map_div₀, hva, hvb, div_one, div_one]

theorem w476551 (R B : Subalgebra ℚ K) (w544230 : R ≤ B) {u : K} (hu : u ∈ B) (f : Polynomial R) :
    Polynomial.aeval u f ∈ B := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | monomial n c => rw [Polynomial.aeval_monomial]; exact B.mul_mem (w544230 c.2) (B.pow_mem hu n)

theorem w604392 (v : Valuation K (WithZero (Multiplicative ℤ))) (R : Subalgebra ℚ K)
    (d : Derivation ℚ K K) (hR : ∀ r ∈ R, v (d r) ≤ 1) {u : K} (hu : v u ≤ 1) (f : Polynomial R) :
    v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : d (Polynomial.aeval u (p + q)) - Polynomial.aeval u (Polynomial.derivative (p + q)) * d u =
        (d (Polynomial.aeval u p) - Polynomial.aeval u (Polynomial.derivative p) * d u) +
        (d (Polynomial.aeval u q) - Polynomial.aeval u (Polynomial.derivative q) * d u) := by
      simp only [map_add]
      ring
    rw [e]
    exact (Valuation.map_add v _ _).trans (max_le hp hq)
  | monomial n c =>
    have hc : algebraMap R K c = (c : K) := rfl
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul (algebraMap R K), map_natCast (algebraMap R K), hc]
    have e : d ((c : K) * u ^ n) - (c : K) * (n : K) * u ^ (n - 1) * d u = u ^ n * d (c : K) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [e, map_mul, map_pow]
    exact (mul_le_mul' (pow_le_one' hu n) (hR _ c.2)).trans_eq (one_mul 1)

theorem w804499 (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K)
    (w544230 : R ≤ B) (hB : ∀ b ∈ B, v b ≤ 1) (hint : ∀ b ∈ B, IsIntegral R b)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    (hR : ∀ r ∈ R, v (d r) ≤ 1) {q : K} (w190203 : q ≠ 0) (hq : v q < 1) (w877104 : d q = 0)
    {u : K} (hu : u ∈ B) (hvu : v u = 1) (hdu : 1 < v (d u)) :
    ∃ u' ∈ B, v u' = 1 ∧ v (d u) < v (d u') := by
  classical
  have hex : ∃ n, ∃ f : Polynomial R, f.natDegree ≤ n ∧ v (f.coeff n : K) = 1 ∧ v (Polynomial.aeval u f) < 1 := by
    obtain ⟨p, w527694, hp⟩ := hint u hu
    refine ⟨p.natDegree, p, le_rfl, ?_, ?_⟩
    · rw [Polynomial.coeff_natDegree, w527694.leadingCoeff]
      simp
    · rw [Polynomial.aeval_def, hp, map_zero]
      exact zero_lt_one
  have hspec := Nat.find_spec hex
  have w159613 : ∀ m < Nat.find hex, ¬ ∃ f : Polynomial R, f.natDegree ≤ m ∧ v (f.coeff m : K) = 1 ∧
      v (Polynomial.aeval u f) < 1 := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = n at hspec w159613
  obtain ⟨f, w044520, hfc, hfu⟩ := hspec
  cases n with
  | zero =>
    exfalso
    rw [Polynomial.eq_C_of_natDegree_le_zero w044520, Polynomial.aeval_C] at hfu
    exact (ne_of_lt hfu) hfc
  | succ k =>
    have w795580 : (Polynomial.derivative f).natDegree ≤ k :=
      (Polynomial.natDegree_derivative_le f).trans (by omega)
    have hlead : v ((Polynomial.derivative f).coeff k : K) = 1 := by
      rw [Polynomial.coeff_derivative]
      have e : ((f.coeff (k + 1) * ((k : R) + 1) : R) : K) = (f.coeff (k + 1) : K) * (((k + 1 : ℕ) : ℚ) : K) := by
        push_cast
        ring
      rw [e, map_mul, hfc, w385316 v B hB _ (by positivity), one_mul]
    have w067244 : v (Polynomial.aeval u (Polynomial.derivative f)) = 1 :=
      le_antisymm (hB _ (w476551 R B w544230 hu _))
        (not_lt.mp fun h => w159613 k (Nat.lt_succ_self k) ⟨_, w795580, hlead, h⟩)
    have hsub := w604392 v R d hR (le_of_eq hvu) f
    have w728137 : v (Polynomial.aeval u (Polynomial.derivative f) * d u) = v (d u) := by
      rw [map_mul, w067244, one_mul]
    have hlt : v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) <
        v (Polynomial.aeval u (Polynomial.derivative f) * d u) := hsub.trans_lt (by rw [w728137]; exact hdu)
    have w441784 : v (d (Polynomial.aeval u f)) = v (d u) := by
      calc v (d (Polynomial.aeval u f))
          = v ((d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) +
              Polynomial.aeval u (Polynomial.derivative f) * d u) := by rw [sub_add_cancel]
        _ = max (v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u))
              (v (Polynomial.aeval u (Polynomial.derivative f) * d u)) :=
            Valuation.map_add_of_distinct_val v (ne_of_lt hlt)
        _ = v (d u) := by rw [max_eq_right (le_of_lt hlt), w728137]
    have w496664 : v (d u) ≠ 0 := (zero_lt_one.trans hdu).ne'
    have w333658 : Polynomial.aeval u f ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at w441784
      exact w496664 w441784.symm
    have w171124 : 0 < v (Polynomial.aeval u f) := lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr w333658))
    have hgt : v (d u) < v (d (Polynomial.aeval u f) / Polynomial.aeval u f) := by
      rw [map_div₀, w441784, lt_div_iff₀ w171124]
      exact mul_lt_of_lt_one_right (zero_lt_one.trans hdu) hfu
    obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ :=
      w390351 v B hB hunit d w190203 hq w877104 w333658
    rcases le_max_iff.mp hle with h | h
    · exact ⟨a, ha, hva, hgt.trans_le h⟩
    · exact ⟨b, hb, hvb, hgt.trans_le h⟩

theorem w041947 {j : ℤ} {y : WithZero (Multiplicative ℤ)}
    (h : ((Multiplicative.ofAdd j : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) < y) :
    ((Multiplicative.ofAdd (j + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤ y := by
  obtain ⟨γ, rfl⟩ := WithZero.ne_zero_iff_exists.mp ((WithZero.zero_lt_coe _).trans h).ne'
  have h' : j < Multiplicative.toAdd γ := WithZero.coe_lt_coe.mp h
  have h'' : j + 1 ≤ Multiplicative.toAdd γ := by omega
  exact WithZero.coe_le_coe.mpr h''

end Local

theorem w550607 : w761527 := by
  intro K _ _ v R B w544230 hB hint hunit d hR hN q w190203 hq w877104 x
  refine not_lt.mp fun hcon => ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hcon
  obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ := w390351 v B hB hunit d w190203 hq w877104 hx
  obtain ⟨u0, hu0, w433075, w496664⟩ : ∃ u ∈ B, v u = 1 ∧ 1 < v (d u) := by
    rcases lt_max_iff.mp (hcon.trans_le hle) with h | h
    · exact ⟨a, ha, hva, h⟩
    · exact ⟨b, hb, hvb, h⟩
  have w846333 : ∀ n : ℕ, ∃ u ∈ B, v u = 1 ∧
      ((Multiplicative.ofAdd ((n : ℤ) + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤ v (d u) := by
    intro n
    induction n with
    | zero =>
      refine ⟨u0, hu0, w433075, ?_⟩
      have h := w041947 (j := 0) (y := v (d u0)) (by rwa [ofAdd_zero, WithZero.coe_one])
      rwa [Nat.cast_zero]
    | succ n ih =>
      obtain ⟨u, hu, hvu, hle⟩ := ih
      have h1 : (1 : WithZero (Multiplicative ℤ)) < v (d u) := by
        refine lt_of_lt_of_le ?_ hle
        rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
        omega
      obtain ⟨u', hu', w411760, hlt⟩ := w804499 v R B w544230 hB hint hunit d hR w190203 hq w877104 hu hvu h1
      refine ⟨u', hu', w411760, ?_⟩
      rw [Nat.cast_succ]
      exact w041947 (hle.trans_lt hlt)
  obtain ⟨N, hN⟩ := hN
  have w595136 : N ≠ 0 := by
    intro h0
    obtain ⟨u, hu, -, hle⟩ := w846333 0
    have h := hle.trans (hN u hu)
    rw [h0] at h
    exact absurd h (not_le.mpr (WithZero.zero_lt_coe _))
  obtain ⟨γ, rfl⟩ := WithZero.ne_zero_iff_exists.mp w595136
  obtain ⟨u, hu, -, hle⟩ := w846333 (Multiplicative.toAdd γ).toNat
  have h : (((Multiplicative.toAdd γ).toNat : ℕ) : ℤ) + 1 ≤ Multiplicative.toAdd γ :=
    WithZero.coe_le_coe.mp (hle.trans (hN u hu))
  have h2 := Int.self_le_toNat (Multiplicative.toAdd γ)
  omega

end w439130.V.w850248
