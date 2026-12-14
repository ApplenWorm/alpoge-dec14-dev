module
public import P.M49683

@[expose] public section

namespace w387988

open Polynomial

private theorem w573052 (Q : ℤ[X]) {S : Finset ℕ} (h : Q.support ⊆ S) :
    w761631 Q = ∑ i ∈ S, (Q.coeff i).natAbs :=
  Finset.sum_subset h fun i _ hi => by simp [Polynomial.notMem_support_iff.mp hi]

private theorem w626986 (Q : ℤ[X]) (i : ℕ) :
    (Q.coeff i).natAbs ≤ w761631 Q := by
  by_cases hi : i ∈ Q.support
  · exact Finset.single_le_sum (f := fun i => (Q.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hi
  · simp [Polynomial.notMem_support_iff.mp hi]

private theorem w804425 (P Q : ℤ[X]) :
    w761631 (P + Q) ≤ w761631 P + w761631 Q := by
  classical
  rw [w573052 (P + Q) (Polynomial.support_add (p := P) (q := Q)),
    w573052 P Finset.subset_union_left,
    w573052 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _

private theorem w612560 (P : ℤ[X]) : w761631 (-P) = w761631 P := by
  simp [w761631]

private theorem w155523 {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) :
    w761631 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w761631 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w761631]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (w804425 _ _).trans (Nat.add_le_add_left ih _)

private theorem w829912 (n : ℕ) (a : ℤ) (Q : ℤ[X]) (k : ℕ) :
    (monomial n a * Q).coeff k = if n ≤ k then a * Q.coeff (k - n) else 0 := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem w355519 (n : ℕ) (a : ℤ) (Q : ℤ[X]) :
    (monomial n a * Q).support ⊆ Q.support.image (· + n) := by
  intro k hk
  rw [Polynomial.mem_support_iff, w829912] at hk
  split_ifs at hk with h
  · refine Finset.mem_image.mpr ⟨k - n, ?_, by omega⟩
    rw [Polynomial.mem_support_iff]
    exact right_ne_zero_of_mul hk
  · exact absurd rfl hk

private theorem w353162 (n : ℕ) (a : ℤ) (Q : ℤ[X]) :
    w761631 (monomial n a * Q) = a.natAbs * w761631 Q := by
  rw [w573052 _ (w355519 n a Q),
    Finset.sum_image (fun x _ y _ h => by simpa using h), w761631, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w829912]
  simp [Int.natAbs_mul]

private theorem w360082 (P Q : ℤ[X]) :
    w761631 (P * Q) ≤ w761631 P * w761631 Q := by
  conv_lhs => rw [P.as_sum_support, Finset.sum_mul]
  refine (w155523 _ _).trans ?_
  rw [w761631, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (w353162 _ _ _).le

private def w176413 (H : ℕ) (e : ℤ) (B : ℚ) (P : ℚ[X]) : Prop :=
  ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ e) • P ∧ (w761631 Q : ℚ) ≤ B

private theorem w176413.v905047 {H : ℕ} {e : ℤ} {B B' : ℚ} {P : ℚ[X]}
    (h : w176413 H e B P) (hB : B ≤ B') : w176413 H e B' P := by
  obtain ⟨Q, hQ, hb⟩ := h
  exact ⟨Q, hQ, hb.trans hB⟩

private theorem w176413.add {H : ℕ} {e : ℤ} {B B' : ℚ} {P P' : ℚ[X]}
    (h : w176413 H e B P) (h' : w176413 H e B' P') : w176413 H e (B + B') (P + P') := by
  obtain ⟨Q, hQ, hb⟩ := h
  obtain ⟨Q', hQ', hb'⟩ := h'
  refine ⟨Q + Q', by rw [Polynomial.map_add, hQ, hQ', smul_add], ?_⟩
  calc (w761631 (Q + Q') : ℚ) ≤ (w761631 Q + w761631 Q' : ℕ) := by
        exact_mod_cast w804425 Q Q'
    _ ≤ B + B' := by push_cast; linarith

private theorem w176413.v078602 {H : ℕ} {e : ℤ} {ι : Type} (s : Finset ι) (B : ι → ℚ)
    (f : ι → ℚ[X]) (h : ∀ i ∈ s, w176413 H e (B i) (f i)) :
    w176413 H e (∑ i ∈ s, B i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp [w761631]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem w176413.v305283 {H : ℕ} {e : ℤ} {B : ℚ} {P : ℚ[X]} (c : ℤ)
    (h : w176413 H e B P) : w176413 H e (c.natAbs * B) (C (c : ℚ) * P) := by
  obtain ⟨Q, hQ, hb⟩ := h
  refine ⟨C c * Q, ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, Polynomial.map_C, mul_smul_comm]
    rfl
  · rw [← monomial_zero_left, w353162]
    push_cast
    exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem w176413.shift {H : ℕ} (hH : 1 ≤ H) {e : ℤ} {B : ℚ} {P : ℚ[X]} (d : ℕ)
    (h : w176413 H e B P) : w176413 H (e + d) ((H : ℚ) ^ d * B) P := by
  obtain ⟨Q, hQ, hb⟩ := h
  have w152520 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨C ((H : ℤ) ^ d) * Q, ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, Polynomial.map_C, zpow_add₀ w152520, zpow_natCast, mul_comm,
      mul_smul]
    simp [Polynomial.smul_eq_C_mul, mul_comm, mul_left_comm]
    ring
  · rw [← monomial_zero_left, w353162]
    push_cast
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem w176413.mul {H : ℕ} (hH : 1 ≤ H) {e f : ℤ} {B B' : ℚ} {P P' : ℚ[X]}
    (h : w176413 H e B P) (h' : w176413 H f B' P') :
    w176413 H (e + f) (B * B') (P * P') := by
  obtain ⟨Q, hQ, hb⟩ := h
  obtain ⟨Q', hQ', hb'⟩ := h'
  have w152520 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨Q * Q', ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, hQ', smul_mul_smul_comm, zpow_add₀ w152520]
  · calc (w761631 (Q * Q') : ℚ) ≤ (w761631 Q * w761631 Q' : ℕ) := by
          exact_mod_cast w360082 Q Q'
      _ ≤ B * B' := by
          push_cast
          exact mul_le_mul hb hb' (by positivity) ((Nat.cast_nonneg _).trans hb)


private theorem w854109 (H : ℕ) : w176413 H 0 1 (1 : ℚ[X]) :=
  by
  refine ⟨1, by simp, ?_⟩
  rw [w573052 1 (S := {0}) fun i hi => Finset.mem_singleton.mpr
    (by simpa [Polynomial.mem_support_iff, Polynomial.coeff_one, eq_comm] using hi)]
  simp

private theorem w176413.w002443 {H : ℕ} (hH : 1 ≤ H) {e : ℤ} {B : ℚ} {P : ℚ[X]} (m : ℕ)
    (h : w176413 H e B (C ((H : ℚ) ^ m) * P)) : w176413 H (e + m) B P := by
  obtain ⟨Q, hQ, hb⟩ := h
  have w152520 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨Q, ?_, hb⟩
  rw [hQ, zpow_add₀ w152520, zpow_natCast, mul_smul, Polynomial.smul_eq_C_mul ((H : ℚ) ^ m)]

theorem w863242 : w271538 := by
  intro H hH
  have w119855 : 1 ≤ H := by omega
  have w152520 : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have w285364 : (2 : ℚ) ≤ H := by exact_mod_cast hH
  have w740734 : (0 : ℚ) < H := by linarith
  have hz : ∀ a b : ℤ, (H : ℚ) ^ (a + b) = (H : ℚ) ^ a * (H : ℚ) ^ b := fun a b => zpow_add₀ w152520 a b
  have hzpos : ∀ a : ℤ, 0 < (H : ℚ) ^ a := fun a => zpow_pos w740734 a
  have hsq : ∀ e : ℤ, (H : ℚ) ^ (2 * (e + 1)) = (H : ℚ) ^ (2 * e) * ((H : ℚ) * H) := by
    intro e
    rw [mul_add, hz, mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, sq]
  have hmono : ∀ (e e' : ℤ) (P : ℚ[X]), e ≤ e' → w854518 H e P → w854518 H e' P := by
    intro e e' P hee h
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hee)
    have w681963 : e' = e + d := by omega
    subst w681963
    refine (w176413.shift w119855 d h).v905047 ?_
    rw [mul_add, hz, show 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (hzpos _).le
  refine ⟨hmono, fun e => ⟨0, by simp, by simpa [w761631] using (hzpos _).le⟩,
    ⟨Polynomial.X, by simp, by simp [w761631]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro c hc
    have h := (((w854109 H).v305283 c).shift w119855 1)
    simp only [mul_one, Nat.cast_one, zero_add] at h
    refine h.v905047 ?_
    have hc' : (c.natAbs : ℚ) ≤ H := by exact_mod_cast hc
    rw [pow_one, show (2 * (1 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    nlinarith
  ·
    intro e f P Q hP hQ
    refine (w176413.mul w119855 hP hQ).v905047 ?_
    rw [mul_add, hz]
  ·
    intro e P Q hP hQ
    refine ((w176413.add hP hQ).shift w119855 1).v905047 ?_
    rw [hsq, pow_one]
    have h2 : 0 ≤ ((H : ℚ) - 2) * H * (H : ℚ) ^ (2 * e) :=
      mul_nonneg (mul_nonneg (by linarith) w740734.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e P ⟨Q, hQ, hb⟩
    exact ⟨-Q, by rw [Polynomial.map_neg, hQ, smul_neg], by rw [w612560]; exact hb⟩
  ·
    intro e c P hc hP
    refine ((w176413.v305283 c hP).shift w119855 1).v905047 ?_
    have hc' : (c.natAbs : ℚ) ≤ H := by exact_mod_cast hc
    rw [hsq, pow_one]
    have h2 : 0 ≤ ((H : ℚ) - c.natAbs) * H * (H : ℚ) ^ (2 * e) :=
      mul_nonneg (mul_nonneg (by linarith) w740734.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e m L P w262360 w546845 hP
    obtain ⟨k, hk⟩ := w546845
    have h := w176413.v305283 k hP
    have w724196 : C (k : ℚ) * (C (L : ℚ) * P) = C ((H : ℚ) ^ m) * P := by
      rw [← mul_assoc, ← C_mul]
      congr 2
      exact_mod_cast (by rw [hk]; ring : (k * L : ℤ) = (H : ℤ) ^ m)
    rw [w724196] at h
    refine (h.w002443 w119855 m).v905047 ?_
    have w815056 : k.natAbs ≤ H ^ m := by
      have h1 : ((H : ℤ) ^ m).natAbs = L.natAbs * k.natAbs := by rw [hk, Int.natAbs_mul]
      rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
      have : 1 ≤ L.natAbs := Int.natAbs_pos.mpr w262360
      rw [h1]
      exact Nat.le_mul_of_pos_left _ this
    have hkm' : (k.natAbs : ℚ) ≤ (H : ℚ) ^ m := by exact_mod_cast w815056
    rw [mul_add, hz, show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have : (H : ℚ) ^ m ≤ (H : ℚ) ^ (2 * m) := pow_le_pow_right₀ (by linarith) (by omega)
    have hp := hzpos (2 * e)
    nlinarith
  ·
    intro e P ⟨Q, hQ, hb⟩
    have hdvd : (Polynomial.X : ℤ[X]) ^ 3 ∣ Q := by
      refine Polynomial.X_pow_dvd_iff.mpr fun d hd => ?_
      have h := congrArg (fun R => Polynomial.coeff R d) hQ
      simpa [coeff_X_pow_mul', show ¬ 3 ≤ d by omega] using h
    obtain ⟨Q', rfl⟩ := hdvd
    refine ⟨Q', ?_, ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 3 (Polynomial.X_ne_zero : (Polynomial.X : ℚ[X]) ≠ 0))
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at hQ
      rw [hQ, mul_smul_comm]
    · rw [Polynomial.X_pow_eq_monomial, w353162] at hb
      simpa using hb
  ·
    intro A B w w' v M hM hA hB w573381 k hk
    rw [PowerSeries.coeff_mul]
    have w220495 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        w176413 H (v k) ((H : ℚ) ^ (2 * v k))
        (PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B) := by
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h := w176413.mul w119855 (hA p.1 (by omega)) (hB p.2 (by omega))
      rw [← hz, ← mul_add] at h
      exact hmono _ _ _ (by rw [← hp]; exact w573381 p.1 p.2 (by omega)) h
    have hs := (w176413.v078602 _ _ _ w220495).shift w119855 1
    refine hs.v905047 ?_
    rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, hsq, pow_one]
    have w578897 : ((k + 1 : ℕ) : ℚ) ≤ H := by exact_mod_cast (by omega : k + 1 ≤ H)
    have h2 : 0 ≤ ((H : ℚ) - ((k + 1 : ℕ) : ℚ)) * H * (H : ℚ) ^ (2 * v k) :=
      mul_nonneg (mul_nonneg (by linarith) w740734.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e E P ⟨Q, hQ, hb⟩ heE
    refine ⟨C ((H : ℤ) ^ (E - e)) * Q, ?_, fun i => ?_⟩
    · rw [Polynomial.map_mul, hQ, Polynomial.map_C, zpow_natCast, mul_smul_comm, map_pow,
        map_natCast, ← Polynomial.smul_eq_C_mul, smul_smul, ← pow_add, Nat.add_sub_cancel' heE]
    · have hb' : w761631 Q ≤ H ^ (2 * e) := by
        have : (H : ℚ) ^ (2 * (e : ℤ)) = ((H ^ (2 * e) : ℕ) : ℚ) := by
          rw [show 2 * (e : ℤ) = ((2 * e : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          push_cast
          ring
        rw [this] at hb
        exact_mod_cast hb
      calc (Polynomial.coeff (C ((H : ℤ) ^ (E - e)) * Q) i).natAbs
          ≤ w761631 (C ((H : ℤ) ^ (E - e)) * Q) := w626986 _ _
        _ = H ^ (E - e) * w761631 Q := by
          rw [← monomial_zero_left, w353162, Int.natAbs_pow, Int.natAbs_natCast]
        _ ≤ H ^ (E - e) * H ^ (2 * e) := Nat.mul_le_mul_left _ hb'
        _ = H ^ (E + e) := by rw [← pow_add]; congr 1; omega

end w387988
