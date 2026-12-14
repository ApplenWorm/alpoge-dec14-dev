module
public import P.M99718

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473

private lemma w774373 (w : FinitePlace ℚ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), w.val.IsEquiv (Rat.AbsoluteValue.padic p) := by
  have hna : IsNonarchimedean w.val := fun x y => FinitePlace.add_le w x y
  have bdd : ∀ n : ℕ, w.val n ≤ 1 := fun n =>
    hna.apply_natCast_le_one (by simp) (by simp)
  have hnt : w.val.IsNontrivial := by
    obtain ⟨x, hx, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (FinitePlace.maximalIdeal w).ne_bot
    have h := (FinitePlace.norm_lt_one_iff_mem ℚ (FinitePlace.maximalIdeal w) x).2 hx
    rw [FinitePlace.norm_embedding_eq] at h
    refine ⟨algebraMap (𝓞 ℚ) ℚ x, ?_, h.ne⟩
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 ℚ) ℚ)).2 hx0
  exact (Rat.AbsoluteValue.equiv_padic_of_bounded hnt bdd).exists

private lemma w261453 (p : ℕ) [Fact p.Prime] (q : ℚ) (n : ℕ) :
    padicNorm p (q ^ n) = padicNorm p q ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

private lemma w475151 (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (w418967 : ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) (w911673 : padicNorm p 6 = 1) {x u : ℚ}
    (hx : p ∣ x.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2))
    (ha : padicNorm p (u ^ 4 * a) ≤ 1) (hb : padicNorm p (u ^ 6 * b) ≤ 1)
    (hD : padicNorm p (u ^ 12 * ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℚ)) = 1) :
    padicNorm p (u ^ 2 * x) ≤ 1 := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hD
  set D : ℤ := 4 * a ^ 3 + 27 * b ^ 2 with w134855
  obtain ⟨k, hk⟩ := padicNorm.values_discrete (p := p) hu
  have w221587 : 0 < padicNorm p u := lt_of_le_of_ne (padicNorm.nonneg u) (padicNorm.nonzero hu).symm
  obtain ⟨ν, hν⟩ : ∃ ν, padicNorm p u = ν := ⟨_, rfl⟩
  rw [padicNorm.mul, w261453] at ha hb hD ⊢
  rw [hν] at ha hb hD hk w221587 ⊢
  have w446003 := padicNorm.of_int (p := p) D
  rcases lt_trichotomy ν 1 with hlt | heq | hgt
  ·
    have h12 : ν ^ 12 < 1 := pow_lt_one₀ w221587.le hlt (by norm_num)
    have : ν ^ 12 * padicNorm p D < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) w446003) h12
    exact absurd hD this.ne
  ·
    rw [heq, one_pow, one_mul] at hD ⊢
    rw [← Rat.num_div_den x, padicNorm.div]
    by_cases hd : p ∣ x.den
    · have w002752 := (padicNorm.int_lt_one_iff (p := p) (6 * D)).2 (hx hd)
      push_cast at w002752
      rw [padicNorm.mul, w911673, hD, one_mul] at w002752
      exact absurd w002752 (lt_irrefl 1)
    · rw [(padicNorm.nat_eq_one_iff x.den).2 hd, div_one]
      exact padicNorm.of_int x.num
  ·
    exfalso
    have w578897 : 1 ≤ -k := by
      by_contra h
      have : (p : ℚ) ^ (-k) ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le (by omega)
      rw [hk] at hgt
      exact absurd hgt (not_lt.2 this)
    have w054308 : (p : ℚ) ≤ ν := by
      rw [hk]
      simpa using zpow_le_zpow_right₀ hp1.le w578897
    have w157548 : ∀ (n : ℕ) (z : ℤ), ν ^ n * padicNorm p z ≤ 1 → ((p ^ n : ℕ) : ℤ) ∣ z := by
      intro n z h
      rw [padicNorm.dvd_iff_norm_le, zpow_neg, zpow_natCast]
      have hpos : (0 : ℚ) < (p : ℚ) ^ n := by positivity
      have w847432 : (0 : ℚ) < ν ^ n := by positivity
      have hpn : (p : ℚ) ^ n ≤ ν ^ n := pow_le_pow_left₀ (by positivity) w054308 n
      calc padicNorm p z = (ν ^ n)⁻¹ * (ν ^ n * padicNorm p z) := by field_simp
        _ ≤ (ν ^ n)⁻¹ := by simpa using mul_le_mul_of_nonneg_left h (inv_nonneg.2 w847432.le)
        _ ≤ ((p : ℚ) ^ n)⁻¹ := inv_anti₀ hpos hpn
    apply w418967
    exact ⟨by exact_mod_cast w157548 4 a ha, by exact_mod_cast w157548 6 b hb⟩

theorem w313468 {a b : ℤ}
    (w418967 : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) :
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)} ⊆
      w967160 (a : ℚ) (b : ℚ) 1 := by
  rintro ⟨x, y⟩ ⟨hxy, hden⟩
  refine ⟨hxy, fun w u w911673 _ ha hb hD => ?_⟩
  obtain ⟨p, _, hw⟩ := w774373 w
  have hle (r : ℚ) : w r ≤ 1 ↔ padicNorm p r ≤ 1 := by
    rw [FinitePlace.coe_apply, hw.le_one_iff, Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast Iff.rfl
  have heq (r : ℚ) : w r = 1 ↔ padicNorm p r = 1 := by
    rw [FinitePlace.coe_apply, hw.eq_one_iff, Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast Iff.rfl
  rw [heq] at w911673
  have w458281 : ¬ p ∣ 6 := (padicNorm.nat_eq_one_iff 6).1 (by exact_mod_cast w911673)
  have w729210 : 5 ≤ p := by
    have hp := (Fact.out : p.Prime)
    by_contra h
    interval_cases p <;> simp_all +decide
  refine (hle _).2 (w475151 p (w418967 p Fact.out w729210) w911673 (hden p Fact.out)
    ((hle _).1 ha) ((hle _).1 hb) ?_)
  push_cast
  exact (heq _).1 hD

theorem w944851 : w245149 := by
  rintro ⟨N, hN⟩
  refine ⟨N, fun a b hΔ w418967 => ?_⟩
  have w424889 : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  exact le_trans (Set.encard_le_encard (w313468 w418967)) (hN a b w424889)

end w387988.Integral
