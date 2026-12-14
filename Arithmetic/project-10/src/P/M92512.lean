module
public import P.M83014

public section

namespace w387988

open WeierstrassCurve

private lemma w041498 {A B : ℤ} (hD : w160820 A B ≠ 0)
    (hR : w102580 A B) (w831488 : w459879) (hL2 : w050703) {p : ℕ}
    (hp : p ∈ w284169 A B) (Q : w131508 A B) :
    ¬ w116991 p ((58).factorial • Q) := by
  simp only [w284169, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hpd, -⟩, h5, hn⟩ := hp
  have w105227 : (p : ℤ) ∣ w160820 A B := Int.natCast_dvd.mpr hpd
  by_cases hA : (p : ℤ) ∣ A
  · obtain ⟨m, hm⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    rw [hm, mul_smul]
    exact hL2 A B hD p hpp h5 w105227 hA (hR p hpp) (m • Q)
  · obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial
      (show padicValInt p (w160820 A B) + 2 ≤ 58 by omega)
    rw [hm, mul_smul]
    exact w831488 A B hD p hpp h5 w105227 hA (m • Q)

private lemma w341824 {A B : ℤ} (hD : w160820 A B ≠ 0)
    (hR : w102580 A B) (w831488 : w459879) (hL2 : w050703) {p : ℕ}
    (hp : p ∈ w284169 A B) (P : w131508 A B) (c i : ℕ) :
    ¬ w116991 p ((2 ^ i) • ((c * (58).factorial) • P)) := by
  have h : (2 ^ i) • ((c * (58).factorial) • P) = (58).factorial • ((2 ^ i * c) • P) := by
    rw [← mul_smul, ← mul_smul]
    congr 1
    ring
  rw [h]
  exact w041498 hD hR w831488 hL2 hp _

private lemma w217869 {A B : ℤ} {P : w131508 A B}
    (hP : ¬ IsOfFinAddOrder P) {c : ℕ} (hc : 0 < c) : c • P ≠ 0 := fun h ↦
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c, hc, h⟩)

private lemma w041522 {A B : ℤ} {P : w131508 A B} (hP : ¬ IsOfFinAddOrder P)
    {ι : Type} (c : ι → ℕ) (hc : ∀ b, 0 < c b) (hinj : Function.Injective c) :
    Function.Injective fun b ↦ (c b • P).xRep := by
  intro b b' h
  have h' : (c b • P).xRep = (c b' • P).xRep := h
  rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep h' with h'' | h''
  · exact hinj (injective_nsmul_iff_not_isOfFinAddOrder.mpr hP h'')
  · exfalso
    have hb := hc b
    refine hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c b + c b', by omega, ?_⟩)
    rw [add_nsmul, h'', neg_add_cancel]

private lemma w985957 (C : ℝ) :
    ∃ m : ℕ, 1 ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 / 20 -
      |C| * ((4 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) := by
  set N : ℕ := ⌈41 + 160 * |C|⌉₊
  refine ⟨N, ?_⟩
  have hN : 41 + 160 * |C| ≤ (N : ℝ) := Nat.le_ceil _
  have hc : 0 ≤ |C| := abs_nonneg C
  have w462571 : N * (N + 1) ≤ 4 ^ N := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h4 : (4 : ℕ) ^ N = 2 ^ N * 2 ^ N := by
      rw [← mul_pow]
      norm_num
    rw [h4]
    exact Nat.mul_le_mul h1.le h1
  have hn : (N : ℝ) * (N + 1) ≤ (4 : ℝ) ^ N := by exact_mod_cast w462571
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA : 40 + 160 * |C| * (N + 1) ≤ (4 : ℝ) ^ N - 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0 : ℝ) ≤ N + 1)]
  have hB : (1 : ℝ) ≤ 4 ^ N := one_le_pow₀ (by norm_num)
  have w728137 := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 4 ^ N)
  push_cast
  rw [pow_succ]
  nlinarith

private lemma w784369 {a s k S r h w929030 w176785 J : ℝ} (ha : 0 ≤ a) (hK : 0 < (k - 1) * S)
    (w370123 : 0 ≤ k * r) (w513829 : 0 ≤ J) (w829616 : 1 ≤ a / 20 - |w929030| * (k * r))
    (w632629 : 2 * (a * |w176785|) ≤ J) (w291681 : a * s ≤ (k - 1) * (S * h) + w929030 * k * r * J)
    (w749115 : J / 20 - w176785 ≤ s) : 1 / (2 * ((k - 1) * S)) * J ≤ h := by
  have h1 : a * (J / 20 - w176785) ≤ a * s := mul_le_mul_of_nonneg_left w749115 ha
  have h2 : w929030 * (k * r) * J ≤ |w929030| * (k * r) * J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self w929030) w370123) w513829
  have h3 : J ≤ (a / 20 - |w929030| * (k * r)) * J := le_mul_of_one_le_left w513829 w829616
  have h4 : a * w176785 ≤ a * |w176785| := mul_le_mul_of_nonneg_left (le_abs_self w176785) ha
  have h5 : J ≤ 2 * ((k - 1) * S * h) := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

theorem w832411 : w286319 := by
  intro hQ hF _ w831488 hL2 hS
  obtain ⟨w929030, hCF⟩ := hF
  obtain ⟨w176785, hCS⟩ := hS
  obtain ⟨m, hm⟩ := w985957 w929030
  set e := Fintype.equivFin (Fin (m + 1) → Fin 4)
  set c : (Fin (m + 1) → Fin 4) → ℕ := fun b ↦ ((e b : ℕ) + 1) * (58).factorial
  have hcpos : ∀ b, 0 < c b := fun b ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have w985009 : Function.Injective c := by
    intro b b' h
    have h' : ((e b : ℕ) + 1) * (58).factorial = ((e b' : ℕ) + 1) * (58).factorial := h
    have h'' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h'
    exact e.injective (Fin.ext (by omega))
  set S : ℝ := ∑ b, ((c b : ℕ) : ℝ) ^ 2 with w677583
  have w871604 : 0 < S := Finset.sum_pos (fun b _ ↦ by have := hcpos b; positivity)
    Finset.univ_nonempty
  have hk : (4 : ℝ) ≤ 4 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  have hK : 0 < ((4 : ℝ) ^ (m + 1) - 1) * S := mul_pos (by linarith) w871604
  set a : ℝ := (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  refine ⟨1 / (2 * (((4 : ℝ) ^ (m + 1) - 1) * S)), 2 * (a * |w176785|), by positivity, ?_⟩
  intro A B hD hR w632629 P hP
  have hT : ∀ p ∈ w284169 A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ w160820 A B ∧
      ∀ b (i : ℕ), ¬ w116991 p ((2 ^ i) • (c b • P)) := fun p hp ↦ by
    have hp' := Finset.mem_filter.mp hp
    rw [Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1,
      fun b i ↦ w341824 hD hR w831488 hL2 hp P _ i⟩
  have w291681 := hCF A B hD (m + 1) (by omega) (fun b ↦ c b • P)
    (fun b ↦ w217869 hP (hcpos b))
    (w041522 hP c hcpos w985009) (w284169 A B) hT
  have hsum : ∑ b, w633609 (c b • P) = S * w633609 P := by
    rw [w677583, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← natCast_zsmul, hQ A B hD, Int.cast_natCast]
  rw [hsum, Nat.add_sub_cancel] at w291681
  have w513829 : 0 ≤ w444119 A B :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  exact w784369 ha hK (by positivity) w513829 hm w632629 w291681 (hCS A B hD hR)

end w387988
