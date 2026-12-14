module
public import P.M40494

public section

namespace w387988.w304991

open w351061

private theorem w616476 {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod fun p hp => (hS p hp).ne_zero, Finset.sum_apply',
    Finset.sum_congr rfl fun p hp => by rw [(hS p hp).factorization, Finsupp.single_apply]]
  simp

private theorem w527666 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℤ}
    (hD : (p : ℤ) ∣ w160820 A B) (hA : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have w903077 := Nat.prime_iff_prime_int.mp hp
  have w353514 : (p : ℤ) ∣ 27 * B ^ 2 :=
    (dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hA three_ne_zero) 4)).mp hD
  rcases w903077.dvd_or_dvd w353514 with h | h
  · have h3 : p ∣ 3 ^ 3 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
    omega
  · exact w903077.dvd_of_dvd_pow h

private theorem w753583 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℤ}
    (hD : (p : ℤ) ∣ w160820 A B) (hB : (p : ℤ) ∣ B) : (p : ℤ) ∣ A := by
  have w903077 := Nat.prime_iff_prime_int.mp hp
  have h4 : (p : ℤ) ∣ 4 * A ^ 3 :=
    (dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hB two_ne_zero) 27)).mp hD
  rcases w903077.dvd_or_dvd h4 with h | h
  · have h2 : p ∣ 2 ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    omega
  · exact w903077.dvd_of_dvd_pow h

private theorem w684703 {q : ℕ} (hq : q.Prime) (k c : ℕ) {m : ℕ}
    (hm : m ≠ 0) (p : ℕ) :
    (q ^ k * m ^ c).factorization p = (if q = p then k else 0) + c * m.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero k hq.ne_zero) (pow_ne_zero c hm), Finsupp.add_apply,
    hq.factorization_pow, Finsupp.single_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul]

private theorem w721378 {p r s k n α β δ u v w G : ℕ} (hp : p = 2 ∨ p = 3 ∨ 5 ≤ p)
    (hr : r ≤ 1 ∧ (1 ≤ r → 1 ≤ u + v + w))
    (hs : s ≤ 1 ∧ (1 ≤ s → 5 ≤ p ∧ 1 ≤ α ∧ 1 ≤ β ∧ u + v + w = 0))
    (hu : u + G = (if 2 = p then 2 else 0) + 3 * α)
    (w573381 : v + G = (if 3 = p then 3 else 0) + 2 * β) (hw : w + G = δ)
    (hG : G = min ((if 2 = p then 2 else 0) + 3 * α) ((if 3 = p then 3 else 0) + 2 * β))
    (w418967 : ¬ (4 ≤ α ∧ 6 ≤ β)) (w053627 : p = 2 → 12 ≤ k) (w809222 : p = 3 → 14 ≤ k)
    (hn1 : 5 ≤ p → 1 ≤ δ → 1 ≤ n) (hn2 : 5 ≤ p → 1 ≤ δ → 1 ≤ α → 2 ≤ n)
    (hab : 5 ≤ p → 1 ≤ δ → 1 ≤ α → 1 ≤ β) (hba : 5 ≤ p → 1 ≤ δ → 1 ≤ β → 1 ≤ α) :
    r + G + s ≤ k + n + α + β := by
  rcases hp with rfl | rfl | h5
  · norm_num at hu w573381 hG
    have := w053627 rfl
    clear w809222 hn1 hn2 hab hba hw
    omega
  · norm_num at hu w573381 hG
    have := w809222 rfl
    clear w053627 hn1 hn2 hab hba hw
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hG
    rw [ite_eq_right (by omega)] at hu
    rw [ite_eq_right (by omega)] at w573381
    clear w053627 w809222
    rcases Nat.eq_zero_or_pos δ with hδ | hδ
    · clear hn1 hn2 hab hba
      omega
    · have := hn1 h5 hδ
      replace hn2 := hn2 h5 hδ
      replace hab := hab h5 hδ
      replace hba := hba h5 hδ
      omega

theorem w009859 : w218979 := by
  intro w026443 A B w418967 hA hB hD
  obtain ⟨-, -, -, -, w629714⟩ := w026443 A B hA hB hD
  have ha : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hb : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hd : (w160820 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have w427030 : 2 ^ 2 * A.natAbs ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)
  have w347809 : 3 ^ 3 * B.natAbs ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
  have hg : w753557 A B ≠ 0 := Nat.gcd_ne_zero_left (by norm_num at w427030 ⊢; exact w427030)
  have hgA : (w753557 A B : ℤ) ∣ 4 * A ^ 3 := by
    rw [Int.natCast_dvd]
    simpa [w753557, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _
  have hgB : (w753557 A B : ℤ) ∣ 27 * B ^ 2 := by
    rw [Int.natCast_dvd]
    simpa [w753557, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _
  have hU : (w669077 A B).natAbs * w753557 A B = 2 ^ 2 * A.natAbs ^ 3 := by
    have h := congrArg Int.natAbs (Int.ediv_mul_cancel hgA)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  have hV : (w802660 A B).natAbs * w753557 A B = 3 ^ 3 * B.natAbs ^ 2 := by
    have h := congrArg Int.natAbs (Int.ediv_mul_cancel hgB)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  have hW : (w386036 A B).natAbs * w753557 A B = (w160820 A B).natAbs := by
    have h : w386036 A B * w753557 A B = w160820 A B := by
      rw [w386036, add_mul, w669077, w802660, Int.ediv_mul_cancel hgA,
        Int.ediv_mul_cancel hgB, w160820]
    rw [← h, Int.natAbs_mul, Int.natAbs_natCast]
  have habc : (w884578 A B).1 * (w884578 A B).2 * ((w884578 A B).1 + (w884578 A B).2) =
      (w669077 A B).natAbs * (w802660 A B).natAbs * (w386036 A B).natAbs := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hg) 3) ?_
    rw [w629714, ← hW]
    norm_num at hU hV
    rw [← hU, ← hV]
    ring
  rw [habc]
  set U := (w669077 A B).natAbs
  set V := (w802660 A B).natAbs
  set W := (w386036 A B).natAbs
  set g := w753557 A B
  have w416294 : U ≠ 0 := left_ne_zero_of_mul (hU ▸ w427030)
  have hV0 : V ≠ 0 := left_ne_zero_of_mul (hV ▸ w347809)
  have w547309 : W ≠ 0 := left_ne_zero_of_mul (hW ▸ hd)
  have w792136 : U * V * W ≠ 0 := mul_ne_zero (mul_ne_zero w416294 hV0) w547309
  have hr : w856042 (U * V * W) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hs : w756046 A B ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  have hN : w825106 A B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => by
    have w190203 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    split_ifs
    exacts [pow_ne_zero 2 w190203, w190203]
  have hK : w452801 ≠ 0 := by norm_num [w452801]
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero (by positivity)) ((Nat.factorization_le_iff_dvd
    (mul_ne_zero (mul_ne_zero hr hg) hs) (by positivity)).mp (Finsupp.le_def.mpr fun p => ?_))
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul (mul_ne_zero hr hg) hs, Nat.factorization_mul hr hg,
    Nat.factorization_mul (by positivity) hb, Nat.factorization_mul (by positivity) ha,
    Nat.factorization_mul hK hN]
  simp only [Finsupp.add_apply]
  have w311062 : (U * V * W).factorization p =
      U.factorization p + V.factorization p + W.factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero w416294 hV0) w547309, Nat.factorization_mul w416294 hV0]
    rfl
  have w940602 : p ∣ U * V * W ↔
      1 ≤ U.factorization p + V.factorization p + W.factorization p := by
    rw [hp.dvd_iff_one_le_factorization w792136, w311062]
  have w787450 : ∀ {z : ℤ}, z ≠ 0 → ((p : ℤ) ∣ z ↔ 1 ≤ z.natAbs.factorization p) := fun hz => by
    rw [Int.natCast_dvd, hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hz)]
  have w062432 : (w856042 (U * V * W)).factorization p ≤ 1 ∧ (1 ≤ (w856042 (U * V * W)).factorization p →
      1 ≤ U.factorization p + V.factorization p + W.factorization p) := by
    rw [w856042, w616476 fun q hq => Nat.prime_of_mem_primeFactors hq]
    split_ifs with h
    · exact ⟨le_rfl, fun _ => w940602.mp (Nat.dvd_of_mem_primeFactors h)⟩
    · exact ⟨zero_le_one, fun h => absurd h (by norm_num)⟩
  have w895881 : (w756046 A B).factorization p ≤ 1 ∧ (1 ≤ (w756046 A B).factorization p →
      5 ≤ p ∧ 1 ≤ A.natAbs.factorization p ∧ 1 ≤ B.natAbs.factorization p ∧
        U.factorization p + V.factorization p + W.factorization p = 0) := by
    rw [w756046, w616476 fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1]
    split_ifs with h
    · obtain ⟨hmem, h5, w392499⟩ := Finset.mem_filter.mp h
      have hpg := Nat.dvd_of_mem_primeFactors hmem
      rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_mul, w940602] at w392499
      exact ⟨le_rfl, fun _ => ⟨h5, (hp.dvd_iff_one_le_factorization ha).mp
        (hpg.trans (Nat.gcd_dvd_left _ _)), (hp.dvd_iff_one_le_factorization hb).mp
        (hpg.trans (Nat.gcd_dvd_right _ _)), by omega⟩⟩
    · exact ⟨zero_le_one, fun h => absurd h (by norm_num)⟩
  have hfU : U.factorization p + g.factorization p =
      (if 2 = p then 2 else 0) + 3 * A.natAbs.factorization p := by
    rw [← w684703 Nat.prime_two 2 3 ha, ← hU,
      Nat.factorization_mul w416294 hg, Finsupp.add_apply]
  have w118556 : V.factorization p + g.factorization p =
      (if 3 = p then 3 else 0) + 2 * B.natAbs.factorization p := by
    rw [← w684703 Nat.prime_three 3 2 hb, ← hV,
      Nat.factorization_mul hV0 hg, Finsupp.add_apply]
  have w784762 : W.factorization p + g.factorization p = (w160820 A B).natAbs.factorization p := by
    rw [← hW, Nat.factorization_mul w547309 hg, Finsupp.add_apply]
  have hfg : g.factorization p = min ((2 ^ 2 * A.natAbs ^ 3).factorization p)
      ((3 ^ 3 * B.natAbs ^ 2).factorization p) := by
    rw [show g = Nat.gcd (2 ^ 2 * A.natAbs ^ 3) (3 ^ 3 * B.natAbs ^ 2) from rfl,
      Nat.factorization_gcd w427030 w347809, Finsupp.inf_apply]
  rw [w684703 Nat.prime_two 2 3 ha,
    w684703 Nat.prime_three 3 2 hb] at hfg
  have w532387 : ¬ (4 ≤ A.natAbs.factorization p ∧ 6 ≤ B.natAbs.factorization p) := by
    rintro ⟨h4, w911673⟩
    have w110434 := Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization ha).mpr h4)
    have w458281 := Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization hb).mpr w911673)
    push_cast at w110434 w458281
    exact w418967 p hp ⟨w110434, w458281⟩
  have hK2 : p = 2 → 12 ≤ w452801.factorization p := by
    rintro rfl
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hK).mp (dvd_mul_right _ _)
  have w053404 : p = 3 → 14 ≤ w452801.factorization p := by
    rintro rfl
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hK).mp (dvd_mul_left _ _)
  have w169734 : 5 ≤ p → 1 ≤ (w160820 A B).natAbs.factorization p →
      (if (p : ℤ) ∣ A then p ^ 2 else p) ∣ w825106 A B := fun h5 hδ =>
    Finset.dvd_prod_of_mem (fun q : ℕ => if (q : ℤ) ∣ A then q ^ 2 else q)
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, (hp.dvd_iff_one_le_factorization hd).mpr hδ, hd⟩, h5⟩)
  have hN1 : 5 ≤ p → 1 ≤ (w160820 A B).natAbs.factorization p →
      1 ≤ (w825106 A B).factorization p := fun h5 hδ => by
    have h := w169734 h5 hδ
    split_ifs at h
    · exact (hp.dvd_iff_one_le_factorization hN).mp ((dvd_pow_self p two_ne_zero).trans h)
    · exact (hp.dvd_iff_one_le_factorization hN).mp h
  have hN2 : 5 ≤ p → 1 ≤ (w160820 A B).natAbs.factorization p →
      1 ≤ A.natAbs.factorization p → 2 ≤ (w825106 A B).factorization p :=
    fun h5 hδ hα => by
      have h := w169734 h5 hδ
      rw [ite_eq_left ((w787450 hA).mpr hα)] at h
      exact (hp.pow_dvd_iff_le_factorization hN).mp h
  have hAB : 5 ≤ p → 1 ≤ (w160820 A B).natAbs.factorization p →
      1 ≤ A.natAbs.factorization p → 1 ≤ B.natAbs.factorization p := fun h5 hδ hα =>
    (w787450 hB).mp (w527666 hp h5 ((w787450 hD).mpr hδ) ((w787450 hA).mpr hα))
  have hBA : 5 ≤ p → 1 ≤ (w160820 A B).natAbs.factorization p →
      1 ≤ B.natAbs.factorization p → 1 ≤ A.natAbs.factorization p := fun h5 hδ hβ =>
    (w787450 hA).mp (w753583 hp h5 ((w787450 hD).mpr hδ) ((w787450 hB).mpr hβ))
  have w431311 : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  have hp2 := hp.two_le
  exact w721378 (by omega) w062432 w895881 hfU w118556 w784762 hfg w532387 hK2 w053404 hN1 hN2 hAB hBA

end w387988.w304991
