module
public import P.M12944
import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace w439130.V.w121505

section Point

variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

private theorem w557432 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [v294081.val, h]

private theorem v939105 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [w557432 z (z.A.mul_mem ha hb), w557432 z ha, w557432 z hb, ← map_mul]; rfl

private theorem v701206 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [w557432 z (z.A.sub_mem ha hb), w557432 z ha, w557432 z hb, ← map_sub]; rfl

private theorem v854966 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [w557432 z (z.A.add_mem ha hb), w557432 z ha, w557432 z hb, ← map_add]; rfl

private theorem v511997 : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem, ← map_one z.φ]; rfl

private theorem v767216 : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem, ← map_zero z.φ]; rfl

private theorem v245946 (m : ℤ) : z.val (m : K) = m := by
  rw [w557432 z (intCast_mem z.A m), ← map_intCast z.φ m]; rfl

private theorem v009364 (m : ℕ) : z.val (m : K) = m := by
  simpa using v245946 z m

private theorem w213512 (hz : w214750.v547350 z) {y : K} (hy : y ∈ z.A)
    (h0 : z.val y ≠ 0) : y⁻¹ ∈ z.A ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have hi := hz y hy h0
  refine ⟨hi, ?_⟩
  have hy0 : y ≠ 0 := by rintro rfl; exact h0 (v767216 z)
  have h := v939105 z hy hi
  rw [mul_inv_cancel₀ hy0, v511997] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

private theorem w714218 [CharZero F] (hz : w214750.v547350 z) (r : ℚ) :
    (r : K) ∈ z.A ∧ z.val (r : K) = r := by
  have hd : z.val (r.den : K) ≠ 0 := by
    rw [v009364]; exact Nat.cast_ne_zero.2 r.den_ne_zero
  obtain ⟨hi, w573381⟩ := w213512 z hz (natCast_mem z.A r.den) hd
  have hr : (r : K) = (r.num : K) * (r.den : K)⁻¹ := by rw [Rat.cast_def, div_eq_mul_inv]
  rw [hr]
  refine ⟨z.A.mul_mem (intCast_mem z.A r.num) hi, ?_⟩
  rw [v939105 z (intCast_mem z.A r.num) hi, w573381, v245946, v009364, ← div_eq_mul_inv,
    Rat.cast_def]

variable (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
include hw

private theorem w387997 {q j : ℕ} (hq : q.Prime) (hwq : w q < 1) (hj : ¬ q ∣ j) :
    w j = 1 := by
  have hle : ∀ m : ℤ, w m ≤ 1 := fun m =>
    hw.apply_intCast_le_one (by simp) w.map_one (fun x => w.map_neg x)
  have hj1 : w (j : F) ≤ 1 := by exact_mod_cast hle j
  refine le_antisymm hj1 (not_lt.1 fun hlt => ?_)
  obtain ⟨a, b, hab⟩ : IsCoprime (j : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hq).2 hj))
  have h1 : ((a : F) * j + (b : F) * q) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → F) hab
  have h := hw ((a : F) * j) ((b : F) * q)
  rw [h1, w.map_one, map_mul, map_mul] at h
  have ha := hle a
  have hb := hle b
  have ha0 := w.nonneg (a : F)
  have w055743 := w.nonneg (b : F)
  have w190203 := w.nonneg (q : F)
  have hj0 := w.nonneg (j : F)
  rcases le_max_iff.1 h with h | h <;> nlinarith

private def w657546 : Subring K where
  carrier := {y | y ∈ z.A ∧ w (z.val y) ≤ 1}
  mul_mem' := fun {a b} ha hb => ⟨z.A.mul_mem ha.1 hb.1, by
    rw [v939105 z ha.1 hb.1, map_mul]
    nlinarith [w.nonneg (z.val a), w.nonneg (z.val b), ha.2, hb.2]⟩
  one_mem' := ⟨z.A.one_mem, by rw [v511997, w.map_one]⟩
  add_mem' := fun {a b} ha hb => ⟨z.A.add_mem ha.1 hb.1, by
    rw [v854966 z ha.1 hb.1]
    exact (hw _ _).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨z.A.zero_mem, by rw [v767216, w.map_zero]; exact zero_le_one⟩
  neg_mem' := fun {a} ha => ⟨z.A.neg_mem ha.1, by
    rw [← zero_sub, v701206 z z.A.zero_mem ha.1, v767216, zero_sub, w.map_neg]; exact ha.2⟩

private theorem w423984 (hz : w214750.v547350 z) {y : K} (hy : y ∈ z.A)
    (h1 : w (z.val y) = 1) : ∃ h, IsUnit (⟨y, h⟩ : w657546 z w hw) := by
  have h0 : z.val y ≠ 0 := by
    intro h; rw [h, w.map_zero] at h1; exact zero_ne_one h1
  obtain ⟨hi, w573381⟩ := w213512 z hz hy h0
  have hy0 : y ≠ 0 := by rintro rfl; exact h0 (v767216 z)
  refine ⟨⟨hy, h1.le⟩, isUnit_iff_exists_inv.2 ⟨⟨y⁻¹, hi, ?_⟩, Subtype.ext (mul_inv_cancel₀ hy0)⟩⟩
  rw [w573381, map_inv₀, h1, inv_one]

private theorem w113590 (hz : w214750.v547350 z) :
    IsLocalRing (w657546 z w hw) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun ⟨y, hy, hy1⟩ => ?_
  rcases hy1.lt_or_eq with hlt | heq
  · right
    have hm : 1 - y ∈ z.A := z.A.sub_mem z.A.one_mem hy
    have w573381 : w (z.val (1 - y)) = 1 := by
      rw [v701206 z z.A.one_mem hy, v511997]
      refine le_antisymm ?_ ?_
      · have h := hw 1 (-z.val y)
        rw [← sub_eq_add_neg, w.map_one, w.map_neg] at h
        exact h.trans (max_le le_rfl hlt.le)
      · have h := hw (1 - z.val y) (z.val y)
        rw [sub_add_cancel, w.map_one] at h
        rcases le_max_iff.1 h with h | h
        · exact h
        · exact absurd h (not_le.2 hlt)
    obtain ⟨h, hu⟩ := w423984 z w hw hz hm w573381
    exact hu
  · left
    obtain ⟨h, hu⟩ := w423984 z w hw hz hy heq
    exact hu

private theorem w366235 (hz : w214750.v547350 z) (L : Type) [Field L] [Algebra K L] :
    ∃ O : ValuationSubring L, ∀ f ∈ z.A, (w (z.val f) ≤ 1 → algebraMap K L f ∈ O) ∧
      (w (z.val f) < 1 → O.valuation (algebraMap K L f) < 1) ∧
      (w (z.val f) = 1 → O.valuation (algebraMap K L f) = 1) := by
  have := w113590 z w hw hz
  obtain ⟨O, hO, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap K L).comp (w657546 z w hw).subtype)
  refine ⟨O, fun f hf => ⟨fun h => hO ⟨f, hf, h⟩, fun h => ?_, fun h => ?_⟩⟩
  · have hmem : algebraMap K L f ∈ O := hO ⟨f, hf, h.le⟩
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hmem) fun h1 => ?_
    have hu : IsUnit (((algebraMap K L).comp (w657546 z w hw).subtype).codRestrict
        O.toSubring hO ⟨f, hf, h.le⟩) := (O.valuation_eq_one_iff ⟨_, hmem⟩).2 h1
    obtain ⟨⟨g, hgA, w731111⟩, hfg⟩ := (hloc.map_nonunit _ hu).exists_right_inv
    have hfg' : f * g = 1 := congrArg Subtype.val hfg
    have h2 : w (z.val (f * g)) = w (z.val 1) := by rw [hfg']
    rw [v939105 z hf hgA, v511997, map_mul, w.map_one] at h2
    nlinarith [w.nonneg (z.val f), w.nonneg (z.val g)]
  · obtain ⟨hb, hu⟩ := w423984 z w hw hz hf h
    exact (O.valuation_eq_one_iff _).1
      (hu.map (((algebraMap K L).comp (w657546 z w hw).subtype).codRestrict O.toSubring hO))

end Point

section Weight

variable {Ω : Type} [Field Ω] [CharZero Ω] (O : ValuationSubring Ω) (q : ℕ)

private def w986257 (y : Ω) (j a b : ℕ) : Prop :=
  0 < j ∧ ¬ q ∣ j ∧ O.valuation (y ^ j * (q : Ω) ^ b) = O.valuation ((q : Ω) ^ a)

omit [CharZero Ω] in
private theorem w247709 (hq : O.valuation (q : Ω) < 1) (w190203 : (q : Ω) ≠ 0) {y : Ω}
    {j a b j' a' b' : ℕ} (h : w986257 O q y j a b) (h' : w986257 O q y j' a' b') :
    ((a : ℤ) - b) * j' = ((a' : ℤ) - b') * j := by
  have e1 : (q : Ω) ^ (a * j' + b' * j) = ((q : Ω) ^ a) ^ j' * (q : Ω) ^ (b' * j) := by ring
  have e2 : (y ^ j * (q : Ω) ^ b) ^ j' * (q : Ω) ^ (b' * j) =
      (y ^ j' * (q : Ω) ^ b') ^ j * (q : Ω) ^ (b * j') := by ring
  have w694113 : (q : Ω) ^ (a' * j + b * j') = ((q : Ω) ^ a') ^ j * (q : Ω) ^ (b * j') := by ring
  have w573381 : O.valuation ((q : Ω) ^ (a * j' + b' * j)) =
      O.valuation ((q : Ω) ^ (a' * j + b * j')) := by
    rw [e1, w694113, map_mul, map_mul, map_pow O.valuation ((q : Ω) ^ a) j',
      map_pow O.valuation ((q : Ω) ^ a') j, ← h.2.2, ← h'.2.2, ← map_pow, ← map_pow,
      ← map_mul, ← map_mul, e2]
  rw [map_pow, map_pow] at w573381
  have hpos : 0 < O.valuation (q : Ω) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 w190203
  have hn := pow_right_injective₀ hpos (ne_of_lt hq) w573381
  have hz := congrArg (Nat.cast : ℕ → ℤ) hn
  push_cast at hz
  linear_combination hz

private def w509757 : Set Ω := {y | ∃ j a b, w986257 O q y j a b}

open Classical in
private def w781552 (ρ : ℚ) (y : Ω) : ℚ :=
  if h : ∃ j a b, w986257 O q y j a b then
    ρ * ((h.choose_spec.choose : ℚ) - h.choose_spec.choose_spec.choose) / h.choose
  else 0

omit [CharZero Ω] in
private theorem w947717 (hq : O.valuation (q : Ω) < 1) (w190203 : (q : Ω) ≠ 0) (ρ : ℚ)
    {y : Ω} {j a b : ℕ} (h : w986257 O q y j a b) :
    w781552 O q ρ y = ρ * ((a : ℚ) - b) / j := by
  unfold w781552
  split
  swap
  · exact absurd (⟨j, a, b, h⟩ : ∃ j a b, w986257 O q y j a b) ‹_›
  rename_i hex
  have spec := hex.choose_spec.choose_spec.choose_spec
  have key := w247709 O q hq w190203 spec h
  rw [div_eq_div_iff (Nat.cast_ne_zero.2 spec.1.ne') (Nat.cast_ne_zero.2 h.1.ne')]
  have w415429 := congrArg (Int.cast : ℤ → ℚ) key
  push_cast at w415429
  linear_combination ρ * w415429

omit [CharZero Ω] in
private theorem w897956 (w190203 : (q : Ω) ≠ 0) {y : Ω} {j a b : ℕ}
    (h : w986257 O q y j a b) : y ≠ 0 := by
  rintro rfl
  have h2 := h.2.2
  rw [zero_pow h.1.ne', zero_mul, map_zero] at h2
  exact pow_ne_zero a w190203 ((Valuation.zero_iff _).1 h2.symm)

private def w586339 (n : ℕ) (ρ : ℚ) (hq : q.Prime) (hn : n < q) (hqv : O.valuation (q : Ω) < 1)
    (w190203 : (q : Ω) ≠ 0) (hunit : ∀ j : ℕ, ¬ q ∣ j → O.valuation (j : Ω) = 1)
    (hρ : (ρ : Ω) ∈ O) : v413650 O n where
  H := w509757 O q
  ch y := (w781552 O q ρ y : Ω)
  ne_zero := fun ⟨_, _, _, h⟩ => w897956 O q w190203 h rfl
  unit := fun y hy => by
    have hc : w986257 O q y 1 0 0 := ⟨one_pos, hq.not_dvd_one, by simp [hy]⟩
    refine ⟨⟨1, 0, 0, hc⟩, ?_⟩
    rw [w947717 O q hqv w190203 ρ hc]
    simp
  mul := fun y ⟨j, a, b, hy⟩ y' ⟨j', a', b', hy'⟩ => by
    have hc : w986257 O q (y * y') (j * j') (a * j' + a' * j) (b * j' + b' * j) := by
      refine ⟨Nat.mul_pos hy.1 hy'.1, fun hd => (hq.dvd_mul.1 hd).elim hy.2.1 hy'.2.1, ?_⟩
      have e1 : (y * y') ^ (j * j') * (q : Ω) ^ (b * j' + b' * j) =
          (y ^ j * (q : Ω) ^ b) ^ j' * (y' ^ j' * (q : Ω) ^ b') ^ j := by ring
      have e2 : (q : Ω) ^ (a * j' + a' * j) = ((q : Ω) ^ a) ^ j' * ((q : Ω) ^ a') ^ j := by ring
      rw [e1, e2, map_mul, map_mul, map_pow O.valuation (y ^ j * (q : Ω) ^ b) j',
        map_pow O.valuation (y' ^ j' * (q : Ω) ^ b') j, hy.2.2, hy'.2.2,
        map_pow O.valuation ((q : Ω) ^ a) j', map_pow O.valuation ((q : Ω) ^ a') j]
    refine ⟨⟨_, _, _, hc⟩, ?_⟩
    rw [w947717 O q hqv w190203 ρ hc, w947717 O q hqv w190203 ρ hy,
      w947717 O q hqv w190203 ρ hy']
    have hj : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hy.1.ne'
    have hj' : (j' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hy'.1.ne'
    have h0 : ρ * (((a * j' + a' * j : ℕ) : ℚ) - ((b * j' + b' * j : ℕ) : ℚ)) / ((j * j' : ℕ) : ℚ)
        - ρ * ((a : ℚ) - b) / j - ρ * ((a' : ℚ) - b') / j' = 0 := by
      push_cast; field_simp; ring
    rw [← Rat.cast_sub, ← Rat.cast_sub, h0, Rat.cast_zero, map_zero]
    exact zero_lt_one
  inv := fun y ⟨j, a, b, hy⟩ => by
    have hy0 := w897956 O q w190203 hy
    refine ⟨j, b, a, hy.1, hy.2.1, ?_⟩
    calc O.valuation (y⁻¹ ^ j * (q : Ω) ^ a)
        = O.valuation (y⁻¹ ^ j) * O.valuation (y ^ j * (q : Ω) ^ b) := by rw [map_mul, hy.2.2]
      _ = O.valuation (y⁻¹ ^ j * (y ^ j * (q : Ω) ^ b)) := (map_mul _ _ _).symm
      _ = O.valuation ((q : Ω) ^ b) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hy0, one_pow, one_mul]
  root := fun y j' hj' w840965 ⟨j, a, b, hy⟩ =>
    ⟨j' * j, a, b, Nat.mul_pos hj' hy.1,
      fun hd => (hq.dvd_mul.1 hd).elim (Nat.not_dvd_of_pos_of_lt hj' (by omega)) hy.2.1,
      by rw [pow_mul]; exact hy.2.2⟩
  integral := fun y ⟨j, a, b, hy⟩ => by
    rw [w947717 O q hqv w190203 ρ hy]
    have hj : (j : Ω)⁻¹ ∈ O :=
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hunit j hy.2.1, inv_one])
    have he : ((ρ * ((a : ℚ) - b) / j : ℚ) : Ω) = (ρ : Ω) * ((a : Ω) - b) * (j : Ω)⁻¹ := by
      push_cast; ring
    rw [he]
    exact mul_mem (mul_mem hρ (sub_mem (natCast_mem O a) (natCast_mem O b))) hj
  nat := fun j hj hjn => hunit j (Nat.not_dvd_of_pos_of_lt hj (by omega))

private theorem w994175 (n : ℕ) (ρ : ℚ) (hq : q.Prime) (hn : n < q)
    (hqv : O.valuation (q : Ω) < 1) (w190203 : (q : Ω) ≠ 0)
    (hunit : ∀ j : ℕ, ¬ q ∣ j → O.valuation (j : Ω) = 1) (hρ : (ρ : Ω) ∈ O) {y : Ω} {a b : ℕ}
    (h : w986257 O q y 1 a b) :
    y ∈ (w586339 O q n ρ hq hn hqv w190203 hunit hρ).H ∧
      (w586339 O q n ρ hq hn hqv w190203 hunit hρ).ch y = ((ρ * ((a : ℚ) - b) : ℚ) : Ω) := by
  refine ⟨⟨1, a, b, h⟩, ?_⟩
  change ((w781552 O q ρ y : ℚ) : Ω) = _
  rw [w947717 O q hqv w190203 ρ h, Nat.cast_one, div_one]

end Weight

theorem w031990 : w221718 := by
  intro K F _ _ _ _ z n q ρ w hz hq hnq hw hwq w409265
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  obtain ⟨O, hO⟩ := w366235 z w hw hz (AlgebraicClosure K)
  have hgt : ∀ f ∈ z.A, 1 < w (z.val f) → algebraMap K (AlgebraicClosure K) f ∉ O := by
    intro f hf hlt hmem
    have h0 : z.val f ≠ 0 := by
      intro h; rw [h, w.map_zero] at hlt; linarith
    have w029106 : f ≠ 0 := by rintro rfl; exact h0 (v767216 z)
    obtain ⟨hi, w573381⟩ := w213512 z hz hf h0
    have hlt' : O.valuation (algebraMap K (AlgebraicClosure K) f⁻¹) < 1 :=
      (hO _ hi).2.1 (by rw [w573381, map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt)
    have h1 : O.valuation (algebraMap K (AlgebraicClosure K) f) *
        O.valuation (algebraMap K (AlgebraicClosure K) f⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ w029106, map_one, map_one]
    have hle := (O.valuation_le_one_iff _).2 hmem
    have h2 : O.valuation (algebraMap K (AlgebraicClosure K) f) *
        O.valuation (algebraMap K (AlgebraicClosure K) f⁻¹) ≤
        O.valuation (algebraMap K (AlgebraicClosure K) f⁻¹) := mul_le_of_le_one_left zero_le hle
    rw [h1] at h2
    exact lt_irrefl _ (h2.trans_lt hlt')
  have w190203 : (q : AlgebraicClosure K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K))]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hq.ne_zero)
  have w008990 : O.valuation (q : AlgebraicClosure K) < 1 := by
    have h := (hO q (natCast_mem z.A q)).2.1 (by rw [v009364]; exact hwq)
    rwa [map_natCast] at h
  have hunit : ∀ j : ℕ, ¬ q ∣ j → O.valuation (j : AlgebraicClosure K) = 1 := fun j hj => by
    have h := (hO j (natCast_mem z.A j)).2.2
      (by rw [v009364]; exact w387997 w hw hq hwq hj)
    rwa [map_natCast] at h
  have hρ : (ρ : AlgebraicClosure K) ∈ O := by
    obtain ⟨hm, w573381⟩ := w714218 z hz ρ
    have h := (hO _ hm).1 (by rw [w573381]; exact w409265)
    rwa [map_ratCast] at h
  refine ⟨O, w586339 O q n ρ hq hnq w008990 w190203 hunit hρ, fun y => ⟨_, rfl⟩, fun f hf => ?_⟩
  dsimp only
  refine ⟨⟨(hO f hf).1, fun h => not_lt.1 fun h' => hgt f hf h' h⟩, ⟨(hO f hf).2.1, fun h => ?_⟩,
    fun e he => ?_⟩
  · have hle : w (z.val f) ≤ 1 :=
      not_lt.1 fun h' => hgt f hf h' ((O.valuation_le_one_iff _).1 h.le)
    refine lt_of_le_of_ne hle fun h1 => ?_
    rw [(hO f hf).2.2 h1] at h
    exact lt_irrefl _ h
  · have w207256 : w (q : F) ≠ 0 := (w.ne_zero_iff).2 (Nat.cast_ne_zero.2 hq.ne_zero)
    have hab : (e.toNat : ℤ) - ((-e).toNat : ℤ) = e := Int.toNat_sub_toNat_neg e
    have hgA : f * ((q ^ (-e).toNat : ℕ) : K) ∈ z.A := z.A.mul_mem hf (natCast_mem z.A _)
    have w147219 : ((q ^ e.toNat : ℕ) : K) ∈ z.A := natCast_mem z.A _
    have w767044 : z.val ((q ^ e.toNat : ℕ) : K) ≠ 0 := by
      rw [v009364]; exact Nat.cast_ne_zero.2 (pow_ne_zero _ hq.ne_zero)
    have w316762 : w (z.val (f * ((q ^ (-e).toNat : ℕ) : K))) = w (z.val ((q ^ e.toNat : ℕ) : K)) := by
      rw [v939105 z hf (natCast_mem z.A _), v009364, v009364, map_mul, he]
      push_cast
      rw [map_pow, map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ w207256]
      congr 1
      omega
    obtain ⟨hi, w573381⟩ := w213512 z hz w147219 w767044
    have w976842 := z.A.mul_mem hgA hi
    have hk : w (z.val (f * ((q ^ (-e).toNat : ℕ) : K) * ((q ^ e.toNat : ℕ) : K)⁻¹)) = 1 := by
      rw [v939105 z hgA hi, w573381, map_mul, map_inv₀, w316762]
      exact mul_inv_cancel₀ ((w.ne_zero_iff).2 w767044)
    have w182117 := (hO _ w976842).2.2 hk
    have w064842 : algebraMap K (AlgebraicClosure K) ((q ^ e.toNat : ℕ) : K) ≠ 0 :=
      (map_ne_zero _).2 (Nat.cast_ne_zero.2 (pow_ne_zero _ hq.ne_zero))
    have hc : w986257 O q (algebraMap K (AlgebraicClosure K) f) 1 e.toNat (-e).toNat := by
      refine ⟨one_pos, hq.not_dvd_one, ?_⟩
      have hsplit : algebraMap K (AlgebraicClosure K) f ^ 1 * (q : AlgebraicClosure K) ^ (-e).toNat
          = algebraMap K (AlgebraicClosure K)
              (f * ((q ^ (-e).toNat : ℕ) : K) * ((q ^ e.toNat : ℕ) : K)⁻¹) *
            algebraMap K (AlgebraicClosure K) ((q ^ e.toNat : ℕ) : K) := by
        rw [map_mul, map_mul, map_inv₀, mul_assoc, inv_mul_cancel₀ w064842, mul_one, pow_one]
        simp
      rw [hsplit, map_mul, w182117, one_mul]
      simp
    obtain ⟨hH, hch⟩ := w994175 O q n ρ hq hnq w008990 w190203 hunit hρ hc
    refine ⟨hH, hch.trans ?_⟩
    have w060674 : ((e.toNat : ℚ) - ((-e).toNat : ℚ)) = (e : ℚ) := by exact_mod_cast hab
    rw [w060674]

end w439130.V.w121505
