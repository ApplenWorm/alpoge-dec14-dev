module
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892.w126703
open scoped WithZero

variable {E K : Type} [Field E] [Field K] [Algebra E K]

private theorem w035543 {a : ℤᵐ⁰} (ha : a < 1) : a ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le'
  rw [← WithZero.exp_log h0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  exact WithZero.exp_le_exp.mpr (by omega)

private theorem w746591 {a : ℤᵐ⁰} (h0 : a ≠ 0) (h : a ≤ 1) : ∃ n : ℕ, a = WithZero.exp (-(n : ℤ)) := by
  have : WithZero.log a ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log h0, WithZero.exp_zero]
    exact h
  refine ⟨(-WithZero.log a).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log h0]

private theorem w241389 {a : ℤᵐ⁰} (h : 1 < a) : ∃ n : ℕ, 0 < n ∧ a = WithZero.exp (n : ℤ) := by
  have h0 : a ≠ 0 := (lt_trans zero_lt_one h).ne'
  have : 0 < WithZero.log a := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log h0, WithZero.exp_zero]
    exact h
  exact ⟨(WithZero.log a).toNat, by omega, by rw [Int.toNat_of_nonneg this.le, WithZero.exp_log h0]⟩

private theorem w732905 {a b : ℤᵐ⁰} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  refine le_antisymm hb (not_lt.mp fun hlt => ?_)
  have : a * b < 1 := lt_of_le_of_lt (mul_le_of_le_one_left' ha) hlt
  exact (ne_of_lt this) h

private theorem w667350 (v : Valuation K ℤᵐ⁰) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1) {e : E}
    (he : e ≠ 0) : v (algebraMap E K e) = 1 := by
  refine le_antisymm (hE e) ?_
  have h := hE e⁻¹
  rw [map_inv₀, map_inv₀] at h
  exact (inv_le_one₀ (v.pos_iff.mpr ((map_ne_zero _).mpr he))).mp h

private theorem w034843 (v : Valuation K ℤᵐ⁰) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1) {x : K}
    (hx : v x ≤ 1) (p : Polynomial E) : v (Polynomial.aeval x p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | monomial n a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (hE a) (pow_le_one' hx n)

private theorem v948391 (δ : Derivation E K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    δ (x * y) / (x * y) = δ x / x + δ y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem v513565 (δ : Derivation E K K) {π : K} (hπ : π ≠ 0) (n : ℕ) :
    δ (π ^ n) / π ^ n = n * (δ π / π) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, v948391 δ (pow_ne_zero _ hπ) hπ, ih]
    push_cast
    ring

theorem w695823 [CharZero E] (v : Valuation K ℤᵐ⁰)
    {π : K} (hπ : v π = WithZero.exp (-1 : ℤ)) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1)
    (hres : ∀ x, v x ≤ 1 → ∃ f : Polynomial E, f ≠ 0 ∧ v (Polynomial.aeval x f) < 1) {D : Derivation E K K}
    {c : K} (hD : D ≠ 0) (hc : c ≠ 0) (w058356 : ∀ x, v x ≤ 1 → v (c * D x) ≤ 1) :
    ∃ δ : Derivation E K K, (∀ x, v x ≤ 1 → v (δ x) ≤ 1) ∧ (∀ x, v x ≤ 1 → x ≠ 0 → v (δ x / x) ≤ 1) ∧
      ∀ s, 1 < v s → 1 < v (δ s) := by
  classical
  have w452736 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have w529472 : v π ≤ 1 := by rw [hπ]; exact WithZero.exp_le_one_iff.mpr (by norm_num)
  have w610826 : v π < 1 := by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  obtain ⟨y, hy⟩ : ∃ y, D y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hD (Derivation.ext h)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (map_zero D)
  obtain ⟨x₁, hx₁, w035487⟩ : ∃ x, v x ≤ 1 ∧ D x ≠ 0 := by
    by_cases hy1 : v y ≤ 1
    · exact ⟨y, hy1, hy⟩
    · refine ⟨y⁻¹, ?_, ?_⟩
      · rw [map_inv₀]
        exact (inv_le_one₀ (v.pos_iff.mpr hy0)).mpr (le_of_lt (not_le.mp hy1))
      · rw [Derivation.leibniz_inv, smul_eq_mul]
        simp [hy0, hy]
  have hc0 : v c ≠ 0 := (map_ne_zero v).mpr hc
  obtain ⟨J, ⟨x₀, hx₀, w367607, hJ₀⟩, w513829⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ x, v x ≤ 1 ∧ D x ≠ 0 ∧ WithZero.log (v (D x)) = n)
    ⟨-WithZero.log (v c), by
      rintro _ ⟨x, hx, w252782, rfl⟩
      have h := w058356 x hx
      rw [map_mul, ← WithZero.exp_log hc0, ← WithZero.exp_log ((map_ne_zero v).mpr w252782), ← WithZero.exp_add,
        WithZero.exp_le_one_iff] at h
      omega⟩
    ⟨_, x₁, hx₁, w035487, rfl⟩
  have w436346 : v (π ^ J) = WithZero.exp (-J) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    simp
  set pa : Derivation E K K := (π ^ J) • D with w740499
  have hpa : ∀ x, pa x = π ^ J * D x := fun x => rfl
  have hP1 : ∀ x, v x ≤ 1 → v (pa x) ≤ 1 := by
    intro x hx
    rw [hpa, map_mul]
    by_cases w252782 : D x = 0
    · rw [w252782, map_zero, mul_zero]
      exact zero_le'
    rw [w436346, ← WithZero.exp_log ((map_ne_zero v).mpr w252782), ← WithZero.exp_add, WithZero.exp_le_one_iff]
    have := w513829 _ ⟨x, hx, w252782, rfl⟩
    omega
  have hP2 : v (pa x₀) = 1 := by
    rw [hpa, map_mul, w436346, ← WithZero.exp_log ((map_ne_zero v).mpr w367607), ← WithZero.exp_add, hJ₀]
    simp
  have hex : ∃ d, ∃ f : Polynomial E, f ≠ 0 ∧ f.natDegree = d ∧ v (Polynomial.aeval x₀ f) < 1 := by
    obtain ⟨f, hf, hfv⟩ := hres x₀ hx₀
    exact ⟨_, f, hf, rfl, hfv⟩
  obtain ⟨f, w029106, hfd, hfv⟩ := Nat.find_spec hex
  have w159613 : ∀ g : Polynomial E, g ≠ 0 → g.natDegree < f.natDegree → 1 ≤ v (Polynomial.aeval x₀ g) := by
    intro g hg hlt
    rw [hfd] at hlt
    by_contra h
    exact Nat.find_min hex hlt ⟨g, hg, rfl, not_le.mp h⟩
  have w795580 : f.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hfv w029106
    rw [Polynomial.aeval_C, w667350 v hE (fun h' => w029106 (by simp [h']))] at hfv
    exact lt_irrefl _ hfv
  have hf' : Polynomial.derivative f ≠ 0 := fun h => w795580 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
  have w832276 : v (Polynomial.aeval x₀ (Polynomial.derivative f)) = 1 :=
    le_antisymm (w034843 v hE hx₀ _) (w159613 _ hf' (Polynomial.natDegree_derivative_lt w795580))
  set z := Polynomial.aeval x₀ f / π with w287964
  have hz : Polynomial.aeval x₀ f = π * z := by rw [w287964, mul_div_cancel₀ _ w452736]
  have w525928 : v z ≤ 1 := by
    rw [w287964, map_div₀, hπ, div_le_one₀ WithZero.exp_pos]
    exact w035543 hfv
  have w233159 : v (pa (π * z)) = 1 := by
    rw [← hz, Derivation.map_aeval, smul_eq_mul, map_mul, w832276, hP2, mul_one]
  have w740289 : v (π * pa z) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hP1 z w525928)) w610826
  have w619423 : v (z * pa π) = 1 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at w233159
    by_contra w713276
    have hlt : v (z * pa π) < 1 :=
      lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one' w525928 (hP1 π w529472)) w713276
    have := (v.map_add _ _).trans_lt (max_lt w740289 hlt)
    rw [w233159] at this
    exact lt_irrefl _ this
  have w595477 : v (pa π) = 1 := by
    rw [map_mul] at w619423
    exact w732905 w525928 (hP1 π w529472) w619423
  set δ : Derivation E K K := π • pa with w276276
  have hδ : ∀ x, δ x = π * pa x := fun x => rfl
  have w146387 : ∀ x, v x ≤ 1 → v (δ x) ≤ WithZero.exp (-1 : ℤ) := by
    intro x hx
    rw [hδ, map_mul, hπ]
    exact mul_le_of_le_one_right' (hP1 x hx)
  have w603626 : WithZero.exp (-1 : ℤ) ≤ 1 := WithZero.exp_le_one_iff.mpr (by norm_num)
  have w707758 : WithZero.exp (-1 : ℤ) < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have w404400 : v (δ π / π) = 1 := by
    rw [hδ, mul_div_cancel_left₀ _ w452736, w595477]
  have w693598 : ∀ n : ℕ, v (π ^ n) = WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [map_pow, hπ, ← WithZero.exp_nsmul]
    simp
  have w083233 : ∀ n : ℕ, v (n : K) ≤ 1 := fun n => by
    rw [← map_natCast (algebraMap E K)]
    exact hE _
  refine ⟨δ, fun x hx => (w146387 x hx).trans w603626, fun x hx hx0 => ?_, fun s hs => ?_⟩
  · obtain ⟨n, hn⟩ := w746591 ((map_ne_zero v).mpr hx0) hx
    set w := x / π ^ n with w032782
    have hw0 : w ≠ 0 := div_ne_zero hx0 (pow_ne_zero _ w452736)
    have hwv : v w = 1 := by
      rw [w032782, map_div₀, hn, w693598, div_self WithZero.exp_ne_zero]
    have hxw : x = π ^ n * w := by rw [w032782, mul_div_cancel₀ _ (pow_ne_zero _ w452736)]
    rw [hxw, v948391 δ (pow_ne_zero _ w452736) hw0, v513565 δ w452736]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, w404400, mul_one]
      exact w083233 n
    · rw [map_div₀, hwv, div_one]
      exact (w146387 w (le_of_eq hwv)).trans w603626
  · obtain ⟨n, w143865, hn⟩ := w241389 hs
    have hs0 : s ≠ 0 := (map_ne_zero v).mp (lt_trans zero_lt_one hs).ne'
    set w := s * π ^ n with w032782
    have hw0 : w ≠ 0 := mul_ne_zero hs0 (pow_ne_zero _ w452736)
    have hwv : v w = 1 := by
      rw [w032782, map_mul, hn, w693598, ← WithZero.exp_add]
      simp
    have hL : δ s / s = δ w / w - n * (δ π / π) := by
      rw [w032782, v948391 δ hs0 (pow_ne_zero _ w452736), v513565 δ w452736]
      ring
    have w867565 : v ((n : K) * (δ π / π)) = 1 := by
      rw [map_mul, w404400, mul_one, ← map_natCast (algebraMap E K)]
      exact w667350 v hE (Nat.cast_ne_zero.mpr w143865.ne')
    have w628883 : v (δ w / w) < 1 := by
      rw [map_div₀, hwv, div_one]
      exact lt_of_le_of_lt (w146387 w (le_of_eq hwv)) w707758
    have w068228 : v (δ s / s) = 1 := by
      rw [hL, Valuation.map_sub_eq_of_lt_right _ (w867565 ▸ w628883), w867565]
    have : δ s = δ s / s * s := by rw [div_mul_cancel₀ _ hs0]
    rw [this, map_mul, w068228, one_mul]
    exact hs

end w387988.w430892.w126703
