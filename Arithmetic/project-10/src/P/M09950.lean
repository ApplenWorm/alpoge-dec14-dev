module

public import P.M40494

@[expose] public section

namespace w387988.w304991

private theorem w677337 {A : ℤ} (B : ℤ) (hA : A ≠ 0) : 0 < w753557 A B :=
  Nat.gcd_pos_of_pos_left _ (by positivity)

private theorem w341252 (A B : ℤ) : w669077 A B * w753557 A B = 4 * A ^ 3 := by
  refine Int.ediv_mul_cancel (Int.natCast_dvd.mpr ?_)
  simpa [w753557, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _

private theorem w850333 (A B : ℤ) :
    w802660 A B * w753557 A B = 27 * B ^ 2 := by
  refine Int.ediv_mul_cancel (Int.natCast_dvd.mpr ?_)
  simpa [w753557, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _

private theorem w943629 {A B : ℤ} {a b : ℕ} (hA : A ≠ 0) (h : w884578 A B = (a, b)) :
    (w669077 A B = a ∧ w802660 A B = b) ∨ (w669077 A B = -b ∧ w802660 A B = a + b) ∨
      (w669077 A B = -(a + b) ∧ w802660 A B = a) := by
  have w573381 : 0 ≤ w802660 A B := by
    have h1 := w850333 A B
    have h2 : (0 : ℤ) < w753557 A B := by exact_mod_cast w677337 B hA
    nlinarith [sq_nonneg B]
  unfold w884578 w386036 at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem w584088 {A : ℤ} (B : ℤ) (hA : A ≠ 0) (p : ℕ) :
    (4 : ℕ).factorization p + 3 * A.natAbs.factorization p =
      (w669077 A B).natAbs.factorization p + (w753557 A B).factorization p := by
  have h : (w669077 A B).natAbs * w753557 A B = 4 * A.natAbs ^ 3 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (w341252 A B)
  have hA' : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hu : (w669077 A B).natAbs ≠ 0 := by
    rintro hu; simp [hu, hA] at h
  have := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul hu (w677337 B hA).ne', Nat.factorization_mul
    (by norm_num : (4 : ℕ) ≠ 0) (pow_ne_zero 3 hA'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  omega

private theorem w229285 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (p : ℕ) :
    (27 : ℕ).factorization p + 2 * B.natAbs.factorization p =
      (w802660 A B).natAbs.factorization p + (w753557 A B).factorization p := by
  have h : (w802660 A B).natAbs * w753557 A B = 27 * B.natAbs ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (w850333 A B)
  have hB' : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have w573381 : (w802660 A B).natAbs ≠ 0 := by
    rintro w573381; simp [w573381, hB] at h
  have := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul w573381 (w677337 B hA).ne', Nat.factorization_mul
    (by norm_num : (27 : ℕ) ≠ 0) (pow_ne_zero 2 hB'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  omega

private theorem w478866 {A B : ℤ} (hr : w102580 A B) (hA : A ≠ 0)
    (hB : B ≠ 0) {p : ℕ} (hp : p.Prime) :
    ¬ (4 ≤ A.natAbs.factorization p ∧ 6 ≤ B.natAbs.factorization p) := by
  rintro ⟨h4, w911673⟩
  refine hr p hp ⟨?_, ?_⟩
  · rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hA)).mpr h4
  · rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hB)).mpr w911673

private theorem w589525 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) {p : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (w828910 : ¬ (p : ℤ) ∣ w669077 A B * w802660 A B * w386036 A B) :
    p ∣ w756046 A B ↔ 2 ≤ A.natAbs.factorization p ∧ 3 ≤ B.natAbs.factorization p := by
  have hA' : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hB' : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hu : (w669077 A B).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      w828910 (((Int.natCast_dvd.mpr h).mul_right _).mul_right _)
  have w573381 : (w802660 A B).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      w828910 (((Int.natCast_dvd.mpr h).mul_left _).mul_right _)
  have h4 : (4 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have w353514 : (27 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 3 by norm_num; exact h))
    omega
  have hc := w584088 B hA p
  have hs := w229285 hA hB p
  have hgcd : Nat.gcd A.natAbs B.natAbs ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  unfold w756046
  rw [Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hq
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq.1.1).mp hpq
    have h1 := (hp.dvd_iff_one_le_factorization hA').mp (hq.1.2.1.trans (Nat.gcd_dvd_left _ _))
    omega
  · rintro ⟨h2, -⟩
    refine ⟨p, ?_, dvd_rfl⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨hp, Nat.dvd_gcd ?_ ?_, hgcd⟩, h5, w828910⟩
    · exact (hp.dvd_iff_one_le_factorization hA').mpr (by omega)
    · exact (hp.dvd_iff_one_le_factorization hB').mpr (by omega)

private theorem w744079 {A B A' B' : ℤ} (hr : w102580 A B) (hr' : w102580 A' B')
    (hA : A ≠ 0) (hB : B ≠ 0) (hA' : A' ≠ 0) (hB' : B' ≠ 0)
    (hu : w669077 A B = w669077 A' B') (w573381 : w802660 A B = w802660 A' B')
    (w997474 : 0 < B ↔ 0 < B')
    (w473831 : ∀ p : ℕ, p.Prime →
      (2 ≤ A.natAbs.factorization p ∧ 3 ≤ B.natAbs.factorization p ↔
        2 ≤ A'.natAbs.factorization p ∧ 3 ≤ B'.natAbs.factorization p)) :
    A = A' ∧ B = B' := by
  have hg : w753557 A B = w753557 A' B' := by
    refine Nat.eq_of_factorization_eq (w677337 B hA).ne' (w677337 B' hA').ne' fun p => ?_
    by_cases hp : p.Prime
    · have := w584088 B hA p
      have := w584088 B' hA' p
      have := w229285 hA hB p
      have := w229285 hA' hB' p
      have := w478866 hr hA hB hp
      have := w478866 hr' hA' hB' hp
      have := w473831 p hp
      rw [hu, w573381] at *
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have w570746 := w341252 A B
  have hsq := w850333 A B
  rw [hu, w573381, hg, w341252] at *
  rw [hg, w850333] at hsq
  refine ⟨(Odd.strictMono_pow (by decide : Odd 3)).injective (by linarith), ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : B ^ 2 = B' ^ 2) with h | h <;> omega

theorem w830831 : w302035 := by
  classical
  intro w629714 a b s F hF
  set P := (6 * a * b * (a + b)).primeFactors with w799076
  set T : Finset (ℤ × ℤ) := {((a : ℤ), (b : ℤ)), (-(b : ℤ), (a : ℤ) + b), (-((a : ℤ) + b), (a : ℤ))}
  let key : ℤ × ℤ → (ℤ × ℤ) × Bool × Finset ℕ := fun q =>
    ((w669077 q.1 q.2, w802660 q.1 q.2), decide (0 < q.2),
      P.filter fun p => 2 ≤ q.1.natAbs.factorization p ∧ 3 ≤ q.2.natAbs.factorization p)
  have hmaps : Set.MapsTo key F
      ((T ×ˢ ((Finset.univ : Finset Bool) ×ˢ P.powerset) : Finset _) : Set _) := by
    intro q hq
    obtain ⟨-, hA, -, -, hab, -⟩ := hF q (Finset.mem_coe.mp hq)
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_powerset,
      Finset.filter_subset, and_true, key, T, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    exact w943629 hA hab
  have hinj : Set.InjOn key F := by
    intro q hq q' hq' w036682
    obtain ⟨hr, hA, hB, hD, hab, hs⟩ := hF q (Finset.mem_coe.mp hq)
    obtain ⟨hr', hA', hB', -, hab', hs'⟩ := hF q' (Finset.mem_coe.mp hq')
    simp only [key, Prod.mk.injEq, decide_eq_decide] at w036682
    obtain ⟨⟨hu, w573381⟩, w997474, w780468⟩ := w036682
    have ha := (w629714 q.1 q.2 hA hB hD).1
    have hb := (w629714 q.1 q.2 hA hB hD).2.1
    rw [hab] at ha hb
    have hn : 6 * a * b * (a + b) ≠ 0 := by positivity
    refine Prod.ext_iff.mpr (w744079 hr hr' hA hB hA' hB' hu w573381 w997474 fun p hp => ?_)
    by_cases hpP : p ∈ P
    · have := congrArg (p ∈ ·) w780468
      simpa [hpP] using this
    have w392499 : ¬ p ∣ 6 * a * b * (a + b) := fun h => hpP (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)
    have h5 : 5 ≤ p := by
      have h2 : p ≠ 2 := by rintro rfl; exact w392499 ⟨3 * a * b * (a + b), by ring⟩
      have h3 : p ≠ 3 := by rintro rfl; exact w392499 ⟨2 * a * b * (a + b), by ring⟩
      have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
      have := hp.two_le
      omega
    have w828910 : ¬ (p : ℤ) ∣ w669077 q.1 q.2 * w802660 q.1 q.2 * w386036 q.1 q.2 := by
      intro h
      apply w392499
      have w728137 : w669077 q.1 q.2 * w802660 q.1 q.2 * w386036 q.1 q.2 =
          ((a * b * (a + b) : ℕ) : ℤ) ∨
          w669077 q.1 q.2 * w802660 q.1 q.2 * w386036 q.1 q.2 =
          -((a * b * (a + b) : ℕ) : ℤ) := by
        unfold w386036
        rcases w943629 hA hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [h1, h2] <;> push_cast
        · left; ring
        · right; ring
        · left; ring
      have : p ∣ a * b * (a + b) := by
        rcases w728137 with h' | h' <;> rw [h'] at h
        · exact Int.natCast_dvd_natCast.mp h
        · exact Int.natCast_dvd_natCast.mp (dvd_neg.mp h)
      exact this.trans ⟨6, by ring⟩
    have w033419 : ¬ (p : ℤ) ∣ w669077 q'.1 q'.2 * w802660 q'.1 q'.2 * w386036 q'.1 q'.2 := by
      simpa only [w386036, hu, w573381] using w828910
    rw [← w589525 hA hB hp h5 w828910, ← w589525 hA' hB' hp h5 w033419, hs, hs']
  calc F.card ≤ (T ×ˢ (Finset.univ ×ˢ P.powerset)).card :=
        Finset.card_le_card_of_injOn key hmaps hinj
    _ ≤ 3 * (2 * 2 ^ P.card) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool,
          Finset.card_powerset]
        exact Nat.mul_le_mul_right _ Finset.card_le_three
    _ = 6 * 2 ^ P.card := by ring

end w387988.w304991
