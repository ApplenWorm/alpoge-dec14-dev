import Mathlib
import P.M62824
import P.M80883
import P.M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.G

namespace w713855

open MvPolynomial

abbrev w210908 : Type := MvPolynomial (Fin 5) ℤ

theorem w258541 (f : w210908) : w733392.D ℤ f = pderiv 0 f - (2 * w733392.w192082 ℤ ^ 2 * (2 * w733392.w545725 ℤ - 1)) * pderiv 1 f +
    w733392.w192082 ℤ * ((w733392.w689860 ℤ ^ 2 - w733392.w987438 ℤ) * pderiv 2 f + (4 * (w733392.w689860 ℤ * w733392.w987438 ℤ - w733392.w891027 ℤ)) * pderiv 3 f +
      (6 * (w733392.w689860 ℤ * w733392.w891027 ℤ - w733392.w987438 ℤ ^ 2)) * pderiv 4 f) + w733392.w234395 ℤ * pderiv 2 f := by
  simp only [w733392.D, w733392.e, w733392.w511031, Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply,
    smul_eq_mul]

theorem w766880 {a b : w210908} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a + b).totalDegree ≤ n :=
  (totalDegree_add a b).trans (max_le ha hb)

theorem w177672 {a b : w210908} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a - b).totalDegree ≤ n :=
  (totalDegree_sub a b).trans (max_le ha hb)

theorem w672175 {a b : w210908} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem w220234 {a : w210908} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem w983741 (i : Fin 5) : (X i : w210908).totalDegree ≤ 1 := by
  rw [totalDegree_X]

theorem w008901 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : w210908).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem w204784 : (1 : w210908).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem w723490 (i : Fin 5) (f : w210908) : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine totalDegree_finsetSum_le fun m hm => ?_
  by_cases hmi : m i = 0
  · rw [hmi, Nat.cast_zero, mul_zero, monomial_zero, totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      omega
    have hsplit : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
    have hsum : (m.sum fun _ e => e) = ((m - Finsupp.single i 1).sum fun _ e => e) + 1 := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    have := le_totalDegree hm
    have hb : ((m - Finsupp.single i 1).sum fun _ => id) = ((m - Finsupp.single i 1).sum fun _ e => e) := rfl
    omega

theorem w000312 (f : w210908) : (w733392.D ℤ f).totalDegree ≤ f.totalDegree + 2 := by
  rcases Nat.eq_zero_or_pos f.totalDegree with h0 | hpos
  · rw [totalDegree_eq_zero_iff_eq_C.mp h0, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      totalDegree_zero]
    exact Nat.zero_le _
  · have hp : ∀ k : Fin 5, (pderiv k f).totalDegree ≤ f.totalDegree - 1 := fun k => w723490 k f
    have key : (w733392.D ℤ f).totalDegree ≤ 3 + (f.totalDegree - 1) := by
      rw [w258541]
      refine w766880 (w766880 (w177672 ?_ ?_) ?_) ?_
      · exact (hp 0).trans (by omega)
      · refine (w672175 (w672175 (w672175 (w008901 2) (w220234 2 (w983741 1)))
          (w177672 (w672175 (w008901 2) (w983741 0)) (w204784.trans (Nat.zero_le 1)))) (hp 1)).trans ?_
        omega
      · refine (w672175 (w983741 1) (w766880 (n := 2 + (f.totalDegree - 1)) (w766880 ?_ ?_) ?_)).trans
          (Nat.le_of_eq (by omega))
        · exact (w672175 (w177672 (w220234 2 (w983741 2)) ((w983741 3).trans (by omega))) (hp 2)).trans
            (by omega)
        · exact (w672175 (w672175 (w008901 4)
            (w177672 (w672175 (w983741 2) (w983741 3)) ((w983741 4).trans (by omega)))) (hp 3)).trans
            (by omega)
        · exact (w672175 (w672175 (w008901 6)
            (w177672 (w672175 (w983741 2) (w983741 4)) (w220234 2 (w983741 3)))) (hp 4)).trans (by omega)
      · exact (w672175 (w672175 (w672175 (w983741 1) (w983741 0)) (w177672 (w983741 0)
          (w204784.trans (Nat.zero_le 1)))) (hp 2)).trans (by omega)
    omega

theorem w112479 (i : Fin 5) : w061632 (X i : w210908) = 1 := by
  rw [X, w688363.w594352]
  rfl

theorem w814365 (f : w210908) : w061632 (-f) = w061632 f := by
  unfold w061632
  rw [support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_neg, Int.natAbs_neg]

theorem w867826 (f g : w210908) : w061632 (f - g) ≤ w061632 f + w061632 g := by
  rw [sub_eq_add_neg, ← w814365 g]
  exact w688363.w932969 _ _

theorem w782037 (n : ℕ) [n.AtLeastTwo] : w061632 (OfNat.ofNat n : w210908) = n := by
  rw [← map_ofNat C n, w688363.w249352]
  rfl

theorem w568726 {a b : w210908} {p q : ℕ} (ha : w061632 a ≤ p) (hb : w061632 b ≤ q) :
    w061632 (a * b) ≤ p * q :=
  (w688363.w311333 a b).trans (Nat.mul_le_mul ha hb)

theorem w939342 {a b : w210908} {p q : ℕ} (ha : w061632 a ≤ p) (hb : w061632 b ≤ q) :
    w061632 (a + b) ≤ p + q :=
  (w688363.w932969 a b).trans (Nat.add_le_add ha hb)

theorem w943477 {a b : w210908} {p q : ℕ} (ha : w061632 a ≤ p) (hb : w061632 b ≤ q) :
    w061632 (a - b) ≤ p + q :=
  (w867826 a b).trans (Nat.add_le_add ha hb)

theorem w889804 {a : w210908} {p : ℕ} (n : ℕ) (ha : w061632 a ≤ p) : w061632 (a ^ n) ≤ p ^ n :=
  (w688363.w711681 a n).trans (Nat.pow_le_pow_left ha n)

theorem w722519 (i : Fin 5) : w061632 (X i : w210908) ≤ 1 := (w112479 i).le

theorem w131354 (n : ℕ) [n.AtLeastTwo] : w061632 (OfNat.ofNat n : w210908) ≤ n := (w782037 n).le

theorem w607870 (f : w210908) : w061632 (w733392.D ℤ f) ≤ 31 * (f.totalDegree * w061632 f) := by
  have hp : ∀ k : Fin 5, w061632 (pderiv k f) ≤ f.totalDegree * w061632 f :=
    fun k => (w338205 (Fin 5) k f).1
  rw [w258541]
  have c1 : w061632 (2 * w733392.w192082 ℤ ^ 2 * (2 * w733392.w545725 ℤ - 1) : w210908) ≤ 2 * 1 ^ 2 * (2 * 1 + 1) :=
    w568726 (w568726 (w131354 2) (w889804 2 (w722519 1)))
      (w943477 (w568726 (w131354 2) (w722519 0)) w688363.w127187)
  have c2 : w061632 (w733392.w689860 ℤ ^ 2 - w733392.w987438 ℤ : w210908) ≤ 1 ^ 2 + 1 :=
    w943477 (w889804 2 (w722519 2)) (w722519 3)
  have w915672 : w061632 (4 * (w733392.w689860 ℤ * w733392.w987438 ℤ - w733392.w891027 ℤ) : w210908) ≤ 4 * (1 * 1 + 1) :=
    w568726 (w131354 4) (w943477 (w568726 (w722519 2) (w722519 3)) (w722519 4))
  have w905775 : w061632 (6 * (w733392.w689860 ℤ * w733392.w891027 ℤ - w733392.w987438 ℤ ^ 2) : w210908) ≤ 6 * (1 * 1 + 1 ^ 2) :=
    w568726 (w131354 6) (w943477 (w568726 (w722519 2) (w722519 4)) (w889804 2 (w722519 3)))
  have w383179 : w061632 (w733392.w234395 ℤ : w210908) ≤ 1 * 1 * (1 + 1) :=
    w568726 (w568726 (w722519 1) (w722519 0)) (w943477 (w722519 0) w688363.w127187)
  refine (w939342 (w939342 (w943477 (hp 0) (w568726 c1 (hp 1)))
    (w568726 (w722519 1) (w939342 (w939342 (w568726 c2 (hp 2)) (w568726 w915672 (hp 3)))
      (w568726 w905775 (hp 4))))) (w568726 w383179 (hp 2))).trans ?_
  apply Nat.le_of_eq
  ring

end w713855

open MvPolynomial w713855

theorem w578144 : w674066 := by
  intro j i
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · exact w983741 i
    · simp [w112479]
  | succ j ih =>
    obtain ⟨hd, hn⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨(w000312 _).trans (by omega), (w607870 _).trans ?_⟩
    have h1 : 31 * (1 + 2 * j) ≤ 100 * (j + 1 + 1) := by omega
    have h2 : (100 * (j + 1)) ^ j ≤ (100 * (j + 1 + 1)) ^ j := Nat.pow_le_pow_left (by omega) j
    calc 31 * (((⇑(w733392.D ℤ))^[j] (X i)).totalDegree * w061632 ((⇑(w733392.D ℤ))^[j] (X i)))
        ≤ 31 * ((1 + 2 * j) * (100 * (j + 1)) ^ j) :=
          Nat.mul_le_mul_left 31 (Nat.mul_le_mul hd hn)
      _ = (31 * (1 + 2 * j)) * (100 * (j + 1)) ^ j := by ring
      _ ≤ (100 * (j + 1 + 1)) * (100 * (j + 1 + 1)) ^ j := Nat.mul_le_mul h1 h2
      _ = (100 * (j + 1 + 1)) ^ (j + 1) := by ring

end w733392.G
