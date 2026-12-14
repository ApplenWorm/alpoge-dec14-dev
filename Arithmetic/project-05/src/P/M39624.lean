module
public import P.M61903

@[expose] public section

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

private lemma w468937 (C : ℝ) (N : ℕ) (hN : 41 + 160 * |C| ≤ (N : ℝ)) :
    1 ≤ (4 : ℝ) ^ N * ((4 : ℝ) ^ N - 1) / 2 / 20 -
      |C| * ((4 : ℝ) ^ (N + 1) * ((N + 1 : ℕ) : ℝ)) := by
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

private lemma w428536 :
    41 + 160 * |((w768326 : ℕ) : ℝ)| ≤ ((w609154 : ℕ) : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  simp only [w609154, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, le_refl]

private lemma w575994 {a s k S r h w929030 w176785 J : ℝ} (ha : 0 ≤ a) (hK : 0 < (k - 1) * S)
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

private lemma v195959 (m : ℕ) : 0 < ((4 : ℝ) ^ (m + 1) - 1) *
    (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ) := by
  have hk : (4 : ℝ) ≤ 4 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  refine mul_pos (by linarith) (Nat.cast_pos.mpr (Finset.sum_pos (fun i _ ↦ by positivity) ?_))
  exact Finset.nonempty_range_iff.mpr (by positivity)

private lemma w445263 (K m : ℕ) (hQ : w101506)
    (hF : w664018 w768326) (w831488 : w459879) (hL2 : w050703)
    (hS : w647278 (w910806 K))
    (hm : 1 ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 / 20 -
      |((w768326 : ℕ) : ℝ)| * ((4 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)))
    {A B : ℤ} (hD : w160820 A B ≠ 0) (hR : w102580 A B)
    (w632629 : 2 * ((4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 * |((w910806 K : ℕ) : ℝ)|) ≤
      w444119 A B)
    (P : w131508 A B) (hP : ¬ IsOfFinAddOrder P) :
    1 / (2 * (((4 : ℝ) ^ (m + 1) - 1) *
      (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ))) *
        w444119 A B ≤ w633609 P := by
  set e := Fintype.equivFin (Fin (m + 1) → Fin 4)
  set c : (Fin (m + 1) → Fin 4) → ℕ := fun b ↦ ((e b : ℕ) + 1) * Nat.factorial 58
  have hcpos : ∀ b, 0 < c b := fun b ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have w985009 : Function.Injective c := by
    intro b b' h
    have h' : ((e b : ℕ) + 1) * Nat.factorial 58 = ((e b' : ℕ) + 1) * Nat.factorial 58 := h
    have h'' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h'
    exact e.injective (Fin.ext (by omega))
  set S : ℝ := ∑ b, ((c b : ℕ) : ℝ) ^ 2 with w677583
  have hcard : Fintype.card (Fin (m + 1) → Fin 4) = 4 ^ (m + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  have hw : ∑ b, c b ^ 2 =
      ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * Nat.factorial 58) ^ 2 := by
    rw [← hcard]
    exact (Equiv.sum_comp e (fun i ↦ (((i : ℕ) + 1) * Nat.factorial 58) ^ 2)).trans
      (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i + 1) * Nat.factorial 58) ^ 2) _)
  have w429428 : S = (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * Nat.factorial 58) ^ 2 : ℕ))
      : ℝ) := by
    rw [w677583, ← hw, Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ ↦ (Nat.cast_pow _ _).symm
  rw [← w429428]
  have hK : 0 < ((4 : ℝ) ^ (m + 1) - 1) * S := by
    rw [w429428]
    exact v195959 m
  set a : ℝ := (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 with w692773
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have hT : ∀ p ∈ w284169 A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ w160820 A B ∧
      ∀ b (i : ℕ), ¬ w116991 p ((2 ^ i) • (c b • P)) := by
    intro p hp
    have hp' := hp
    simp only [w284169, Finset.mem_filter, Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1,
      fun b i ↦ w341824 hD hR w831488 hL2 hp P _ i⟩
  have w291681 := hF A B hD (m + 1) (by omega) (fun b ↦ c b • P)
    (fun b ↦ w217869 hP (hcpos b))
    (w041522 hP c hcpos w985009) (w284169 A B) hT
  have hsum : ∑ b, w633609 (c b • P) = S * w633609 P := by
    rw [w677583, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← natCast_zsmul, hQ A B hD, Int.cast_natCast]
  rw [hsum, Nat.add_sub_cancel] at w291681
  have w513829 : 0 ≤ w444119 A B :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  exact w575994 ha hK (by positivity) w513829 hm w632629 w291681 (hS A B hD hR)

private lemma w855127 (K m S a : ℕ) (hQ : w101506)
    (hF : w664018 w768326) (w831488 : w459879) (hL2 : w050703)
    (hS : w647278 (w910806 K))
    (hm : 41 + 160 * |((w768326 : ℕ) : ℝ)| ≤ (m : ℝ))
    (w429428 : S = ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2)
    (ha : a = 4 ^ m * (4 ^ m - 1) / 2) :
    w730266 (1 / ((2 * (4 ^ (m + 1) - 1) * S : ℕ) : ℝ))
      ((2 * a * w910806 K : ℕ) : ℝ) := by
  subst w429428 ha
  have h1 : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
  have w860464 : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have hden : ((2 * (4 ^ (m + 1) - 1) *
      ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ) : ℝ) =
      2 * (((4 : ℝ) ^ (m + 1) - 1) *
        (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1]
    push_cast
    ring
  have w286148 : ((4 ^ m * (4 ^ m - 1) / 2 : ℕ) : ℝ) = (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub w860464]
    push_cast
    ring
  have hsize : ((2 * (4 ^ m * (4 ^ m - 1) / 2) * w910806 K : ℕ) : ℝ) =
      2 * ((4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 * |((w910806 K : ℕ) : ℝ)|) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_mul, w286148]
    push_cast
    ring
  refine ⟨?_, fun A B hD hR w632629 P hP ↦ ?_⟩
  · rw [hden]
    exact one_div_pos.mpr (by linarith [v195959 m])
  · rw [hsize] at w632629
    rw [hden]
    exact w445263 K m hQ hF w831488 hL2 hS (w468937 _ _ hm) hD hR w632629 P hP

theorem w290725 : w308025 := by
  intro K hQ hF w831488 hL2 hS
  exact w855127 K w609154 ((fun _ : ℕ ↦ w837201) K)
    ((fun _ : ℕ ↦ w118900) K) hQ hF w831488 hL2 hS w428536 rfl rfl

end w387988
