module

public import P.M54363

@[expose] public section

namespace w387988.w304991

open w351061

def w367309 (a b : ℕ) : ℤ := -3 * ((a : ℤ) ^ 2 + a * b + b ^ 2)

def w904220 (a b : ℕ) : ℤ := ((a : ℤ) - b) * (2 * a + b) * (a + 2 * b)

theorem w798272 (a b : ℕ) :
    w160820 (w367309 a b) (w904220 a b) = -729 * ((a * b * (a + b) : ℕ) : ℤ) ^ 2 := by
  simp only [w160820, w367309, w904220]; push_cast; ring

theorem w462781 {a b p : ℕ} (hp : p.Prime) (h : a.Coprime b)
    (h1 : p ∣ a * b * (a + b)) (h2 : p ∣ a ^ 2 + a * b + b ^ 2) : False := by
  have key : p ∣ a ∧ p ∣ b := by
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h1 | h1
      · refine ⟨h1, hp.dvd_of_dvd_pow (n := 2) ?_⟩
        exact (Nat.dvd_add_right (by rw [sq, ← mul_add]; exact h1.mul_right _)).1 h2
      · refine ⟨hp.dvd_of_dvd_pow (n := 2) ?_, h1⟩
        rw [add_assoc] at h2
        exact (Nat.dvd_add_left (by rw [sq, ← add_mul]; exact h1.mul_left _)).1 h2
    · have ha : p ∣ a := by
        refine hp.dvd_of_dvd_pow (n := 2) ?_
        have : a ^ 2 + a * b + b ^ 2 = a ^ 2 + (a + b) * b := by ring
        rw [this] at h2
        exact (Nat.dvd_add_left (h1.mul_right _)).1 h2
      exact ⟨ha, (Nat.dvd_add_right ha).1 h1⟩
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h key.1 key.2)

theorem w338800 (a b : ℕ) : (w367309 a b).natAbs = 3 * (a ^ 2 + a * b + b ^ 2) := by
  have : w367309 a b = -((3 * (a ^ 2 + a * b + b ^ 2) : ℕ) : ℤ) := by
    simp only [w367309]; push_cast; ring
  rw [this, Int.natAbs_neg, Int.natAbs_natCast]

theorem w915871 (a b : ℕ) :
    (w160820 (w367309 a b) (w904220 a b)).natAbs = 729 * (a * b * (a + b)) ^ 2 := by
  rw [w798272]; simp [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_add_of_nonneg]

theorem w696952 {a b : ℕ} (h : a.Coprime b) : w102580 (w367309 a b) (w904220 a b) := by
  rintro p hp ⟨h4, w911673⟩
  have hD : (p : ℤ) ^ 12 ∣ w160820 (w367309 a b) (w904220 a b) := by
    unfold w160820
    refine dvd_add (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_left ?_ _)
    · simpa [← pow_mul] using pow_dvd_pow_of_dvd h4 3
    · simpa [← pow_mul] using pow_dvd_pow_of_dvd w911673 2
  have hD' : p ^ 12 ∣ 729 * (a * b * (a + b)) ^ 2 := by
    rw [← w915871]; exact Int.natCast_dvd.1 (by exact_mod_cast hD)
  have hA : p ^ 4 ∣ 3 * (a ^ 2 + a * b + b ^ 2) := by
    rw [← w338800]; exact Int.natCast_dvd.1 (by exact_mod_cast h4)
  have h2 := hp.two_le
  refine w462781 hp h ?_ ?_
  · by_contra hn
    have hc : (p ^ 12).Coprime ((a * b * (a + b)) ^ 2) :=
      Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
    have := Nat.le_of_dvd (by norm_num) (hc.dvd_of_dvd_mul_right hD')
    have := Nat.pow_le_pow_left h2 12
    omega
  · by_contra hn
    have hc : (p ^ 4).Coprime (a ^ 2 + a * b + b ^ 2) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
    have := Nat.le_of_dvd (by norm_num) (hc.dvd_of_dvd_mul_right hA)
    have := Nat.pow_le_pow_left h2 4
    omega

theorem w935750 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    w825106 (w367309 a b) (w904220 a b) ≤ w856042 (a * b * (a + b)) := by
  unfold w825106 w856042
  have hmem : ∀ p ∈ ((w160820 (w367309 a b) (w904220 a b)).natAbs.primeFactors).filter (5 ≤ ·),
      p.Prime ∧ 5 ≤ p ∧ p ∣ a * b * (a + b) := by
    intro p hp
    rw [Finset.mem_filter, w915871] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp.1
    refine ⟨hpp, hp.2, ?_⟩
    rcases (Nat.Prime.dvd_mul hpp).1 (Nat.dvd_of_mem_primeFactors hp.1) with h1 | h1
    · have : p ∣ 3 := hpp.dvd_of_dvd_pow (n := 6) (by simpa using h1)
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · exact hpp.dvd_of_dvd_pow h1
  rw [Finset.prod_congr rfl (g := fun p => p)]
  · refine Finset.prod_le_prod_of_subset_of_one_le ?_ ?_
    · intro p hp
      obtain ⟨h1, _, h3⟩ := hmem p hp
      exact Nat.mem_primeFactors.2 ⟨h1, h3, by positivity⟩
    · intro p hp _
      exact (Nat.prime_of_mem_primeFactors hp).one_le
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := hmem p hp
    have hnd : ¬ (p : ℤ) ∣ w367309 a b := by
      intro hd
      have hd' : p ∣ 3 * (a ^ 2 + a * b + b ^ 2) := by
        rw [← w338800]; exact Int.natCast_dvd.1 hd
      rcases (Nat.Prime.dvd_mul h1).1 hd' with h4 | h4
      · have := Nat.le_of_dvd (by norm_num) h4
        omega
      · exact w462781 h1 h h3 h4
    simp [hnd]

theorem w622466 (m : ℕ) : 1 ≤ w856042 m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_le

theorem w890797 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) (w713276 : a ≠ b) :
    w706682 (w856042 (a * b * (a + b))) (((a + b : ℕ) : ℝ) ^ 6) (w367309 a b) (w904220 a b) := by
  refine ⟨w696952 h, ?_, ?_, ?_, by exact_mod_cast w935750 ha hb h,
    ?_⟩
  · rw [← Int.natAbs_ne_zero, w338800]; positivity
  · unfold w904220
    have : (a : ℤ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast w713276)
    positivity
  · rw [← Int.natAbs_ne_zero, w915871]; positivity
  · have : (a + b) ^ 6 ≤ w326043 (w367309 a b) (w904220 a b) := by
      refine le_trans ?_ (le_max_left _ _)
      rw [w338800, show (a + b) ^ 6 = ((a + b) ^ 2) ^ 3 by ring]
      exact Nat.pow_le_pow_left (by nlinarith) 3
    exact_mod_cast this

theorem w305885 {ε C : ℝ} (hε : 0 < ε)
    (h : ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ), (∀ q ∈ S, w706682 X Z q.1 q.2) →
      (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)) : w481361 ε (max C 2) := by
  rintro a b c ha hb hab rfl
  have hr : (1 : ℝ) ≤ w856042 (a * b * (a + b)) := by exact_mod_cast w622466 _
  have hr' : (1 : ℝ) ≤ (w856042 (a * b * (a + b)) : ℝ) ^ (1 + ε) := Real.one_le_rpow hr (by linarith)
  by_cases w713276 : a = b
  · subst w713276
    have : a = 1 := by simpa using hab
    subst this
    have := le_max_right C 2
    push_cast at *
    nlinarith
  have hc : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a + b)
  have := h _ _ hr (one_le_pow₀ hc) {(w367309 a b, w904220 a b)} (by
    intro q hq; rw [Finset.mem_singleton.1 hq]; exact w890797 ha hb hab w713276)
  have e : (((a + b : ℕ) : ℝ) ^ 6) ^ (-(1 : ℝ) / 6) = ((a + b : ℕ) : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_neg_one]; norm_num
  rw [e, Finset.card_singleton, Nat.cast_one, ← div_eq_mul_inv, le_div_iff₀ (by linarith),
    one_mul] at this
  refine this.trans ?_
  gcongr
  exact le_max_left _ _

theorem w098188 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    (a ^ 2 + a * b + b ^ 2) ^ 3 ≤ w444937 (w367309 a b) (w904220 a b) := by
  set P := a ^ 2 + a * b + b ^ 2 with hP
  set m := a * b * (a + b) with hm
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  have hj : w313913 (w367309 a b) (w904220 a b) = 256 * (P : ℚ) ^ 3 / (m : ℚ) ^ 2 := by
    unfold w313913
    rw [w798272, ← hm]
    simp only [w367309, hP]
    push_cast
    field_simp
    ring
  have hcop : (P ^ 3).Coprime (m ^ 2) := Nat.Coprime.pow _ _
    (Nat.coprime_of_dvd fun p hp h1 h2 => w462781 hp h h2 h1)
  set j := w313913 (w367309 a b) (w904220 a b)
  have hpos : 0 < j := by rw [hj]; positivity
  have hn : 0 < j.num := Rat.num_pos.2 hpos
  have e : j.num.natAbs * m ^ 2 = P ^ 3 * (256 * j.den) := by
    have h1 : (j.num : ℚ) = j * j.den := by
      rw [mul_comm]; exact (Rat.den_mul_eq_num j).symm
    have h2 : ((j.num.natAbs : ℕ) : ℚ) = j.num := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn.le]
    have : ((j.num.natAbs * m ^ 2 : ℕ) : ℚ) = ((P ^ 3 * (256 * j.den) : ℕ) : ℚ) := by
      rw [Nat.cast_mul, h2, h1]
      nth_rewrite 1 [hj]
      push_cast
      field_simp
    exact_mod_cast this
  have hd : P ^ 3 ∣ j.num.natAbs := hcop.dvd_of_dvd_mul_right ⟨_, e⟩
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 hn.ne') hd).trans (le_max_left _ _)

theorem w252606 {ε C : ℝ}
    (h : ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
      (∀ q ∈ S, w102580 q.1 q.2 ∧ w160820 q.1 q.2 ≠ 0 ∧
        (w825106 q.1 q.2 : ℝ) ≤ X ∧ Z ≤ (w444937 q.1 q.2 : ℝ)) →
      (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)) : w481361 ε (2 * C) := by
  rintro a b c ha hb hab rfl
  have hr : (1 : ℝ) ≤ w856042 (a * b * (a + b)) := by exact_mod_cast w622466 _
  have hc : (2 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ a + b)
  have hc' : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) / 2 := by linarith
  have := h _ _ hr (one_le_pow₀ (n := 6) hc') {(w367309 a b, w904220 a b)} (by
    intro q hq
    rw [Finset.mem_singleton.1 hq]
    refine ⟨w696952 hab, ?_, by exact_mod_cast w935750 ha hb hab,
      ?_⟩
    · rw [← Int.natAbs_ne_zero, w915871]; positivity
    · have h1 : (((a ^ 2 + a * b + b ^ 2) ^ 3 : ℕ) : ℝ) ≤ w444937 (w367309 a b) (w904220 a b) := by
        exact_mod_cast w098188 ha hb hab
      refine le_trans ?_ h1
      push_cast
      rw [show (((a : ℝ) + b) / 2) ^ 6 = ((((a : ℝ) + b) / 2) ^ 2) ^ 3 by ring]
      gcongr
      nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ), (by positivity : (0 : ℝ) ≤ a * b)])
  have e : ((((a + b : ℕ) : ℝ) / 2) ^ 6) ^ (-(1 : ℝ) / 6) = (((a + b : ℕ) : ℝ) / 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_neg_one]; norm_num
  rw [e, Finset.card_singleton, Nat.cast_one, ← div_eq_mul_inv, le_div_iff₀ (by linarith),
    one_mul] at this
  linarith

end w387988.w304991
