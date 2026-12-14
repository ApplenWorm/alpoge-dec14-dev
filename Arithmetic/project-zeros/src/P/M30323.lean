import Mathlib
import P.M33870
import P.M96595

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section


open Polynomial in
private lemma w717510 (N j : ℕ) (hN : 2 ≤ N) (hj : 5 ≤ j) : j * (N + 1) + 1 < N ^ j := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h4 : 2 ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
    have h5 : N ^ 5 = N ^ 4 * N := pow_succ N 4
    rw [h5]
    norm_num at h4
    nlinarith
  | succ i hi ih =>
    rw [pow_succ]
    have h1 : N ^ i * 2 ≤ N ^ i * N := Nat.mul_le_mul_left _ hN
    have h2 : N + 1 ≤ i * (N + 1) := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith

open Polynomial in
private lemma w974941 (N : ℝ) (n j : ℕ) (hN : 1 < N) (hj : j.Prime) (hjn : ¬ j ∣ n) :
    (N ^ j - 1) ^ n.totient ≤ eval N (cyclotomic (n * j) ℝ) * (N + 1) ^ n.totient := by
  have e := congrArg (eval N) (cyclotomic_expand_eq_cyclotomic_mul hj hjn ℝ)
  rw [expand_eval, eval_mul] at e
  have w347197 : 1 < N ^ j := one_lt_pow₀ hN hj.ne_zero
  have h1 := sub_one_pow_totient_le_cyclotomic_eval w347197 n
  have h2 := cyclotomic_eval_le_add_one_pow_totient hN n
  have h3 := cyclotomic_pos' (n * j) hN
  rw [e] at h1
  calc (N ^ j - 1) ^ n.totient ≤ eval N (cyclotomic (n * j) ℝ) * eval N (cyclotomic n ℝ) := h1
    _ ≤ eval N (cyclotomic (n * j) ℝ) * (N + 1) ^ n.totient :=
        mul_le_mul_of_nonneg_left h2 h3.le

open Polynomial in
private lemma w533357 (N k Q : ℕ) (hN : 0 < N) (hk : k ≠ 0) (hQ : Q.Prime) (w305288 : Q ∣ k)
    (hdvd : (Q : ℤ) ∣ eval (N : ℤ) (cyclotomic k ℤ)) :
    (∀ R : ℕ, R.Prime → R ∣ k → R ≤ Q) ∧ Q ∣ N ^ (k / Q) - 1 := by
  have := Fact.mk hQ
  obtain ⟨e, m, w544475, w815056⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk Q hQ.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at w815056
    exact hk w815056
  have : NeZero (m : ZMod Q) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have w432456 : (cyclotomic (Q ^ e * m) (ZMod Q)).IsRoot (N : ZMod Q) := by
    rw [← w815056, ← map_cyclotomic k (Int.castRingHom (ZMod Q)), IsRoot.def]
    have : (N : ZMod Q) = ((N : ℤ) : ZMod Q) := by push_cast; rfl
    rw [this, eval_intCast_map]
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hdvd
  have hprim : IsPrimitiveRoot (N : ZMod Q) m :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp w432456
  have w713276 : (N : ZMod Q) ≠ 0 := hprim.ne_zero hm0
  have w710219 : m ∣ Q - 1 := hprim.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one w713276
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at w815056
    exact w544475 (w815056 ▸ w305288)
  have w157548 : k / Q = Q ^ (e - 1) * m := by
    have : k = Q * (Q ^ (e - 1) * m) := by
      rw [w815056, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he)]
    rw [this, Nat.mul_div_cancel_left _ hQ.pos]
  refine ⟨fun R hR w937202 => ?_, ?_⟩
  · by_cases w582426 : R = Q
    · exact w582426.le
    · rw [w815056] at w937202
      rcases (Nat.Prime.dvd_mul hR).mp w937202 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hR hQ).mp (hR.dvd_of_dvd_pow h)) w582426
      · have h1 := Nat.le_of_dvd hm0.bot_lt h |>.trans
          (Nat.le_of_dvd (Nat.sub_pos_of_lt hQ.one_lt) w710219)
        omega
  · have w462571 : (N : ZMod Q) ^ (k / Q) = 1 := by
      rw [w157548, pow_mul', hprim.pow_eq_one, one_pow]
    have h1 : 1 ≤ N ^ (k / Q) := Nat.one_le_pow _ _ hN
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
    push_cast
    rw [w462571, sub_self]

open Polynomial in
private lemma w518463 (N k Q : ℕ) (hN : 2 ≤ N) (hQ : Q.Prime) (w363538 : Odd Q) (w305288 : Q ∣ k)
    (hk : k ≠ 0) (hsub : Q ∣ N ^ (k / Q) - 1) (w529036 : ℕ)
    (hΦ : (w529036 : ℤ) = eval (N : ℤ) (cyclotomic k ℤ)) : ¬ Q ^ 2 ∣ w529036 := by
  have := Fact.mk hQ
  set d := k / Q with hd
  have hdk : d * Q = k := Nat.div_mul_cancel w305288
  have w579870 : 0 < d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) w305288) hQ.pos
  have hmem : d ∈ k.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨Dvd.intro Q hdk, Nat.div_lt_self (Nat.pos_of_ne_zero hk) hQ.one_lt⟩
  have w724196 := eval_dvd (x := (N : ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at w724196
  set x := N ^ d with hx
  have hx1 : 1 < x := Nat.one_lt_pow w579870.ne' (by omega)
  have w083233 : (x - 1) * w529036 ∣ x ^ Q - 1 := by
    have hk' : (N : ℤ) ^ k = ((x : ℕ) : ℤ) ^ Q := by rw [hx, ← hdk]; push_cast; rw [pow_mul]
    have hxQ : 1 ≤ x ^ Q := Nat.one_le_pow _ _ (by omega)
    rw [← Int.natCast_dvd_natCast]
    rw [Nat.cast_mul, Nat.cast_sub hx1.le, Nat.cast_sub hxQ, hΦ]
    push_cast
    rw [hk'] at w724196
    have : ((N : ℤ) ^ d) = (x : ℤ) := by rw [hx]; push_cast; rfl
    rw [this] at w724196
    exact w724196
  have hnx : ¬ Q ∣ x := by
    intro h
    have := Nat.dvd_sub h hsub
    rw [show x - (x - 1) = 1 by omega] at this
    exact hQ.one_lt.ne' (Nat.dvd_one.mp this)
  have w977049 := padicValNat.pow_sub_pow (p := Q) (x := x) (y := 1) w363538 hx1 hsub hnx hQ.ne_zero
  rw [one_pow, padicValNat_self] at w977049
  intro hsq
  have w573381 := pow_padicValNat_dvd (p := Q) (n := x - 1)
  have h3 : Q ^ (padicValNat Q (x - 1) + 2) ∣ x ^ Q - 1 := by
    rw [pow_add]
    exact (mul_dvd_mul w573381 hsq).trans w083233
  have w713276 : x ^ Q - 1 ≠ 0 := by
    have : x ≤ x ^ Q := Nat.le_self_pow hQ.ne_zero x
    omega
  rw [padicValNat_dvd_iff_le w713276, w977049] at h3
  omega

theorem w977077 {N n j : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hj : j.Prime)
    (w452079 : 8 ≤ j) (hjn : n < j) :
    ∃ Q : ℕ, Q.Prime ∧ (Q : ℤ) ∣ (Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) ∧ ¬ Q ∣ n * j := by
  classical
  have hk : n * j ≠ 0 := Nat.mul_ne_zero hn.ne' hj.ne_zero
  have w971654 : ¬ j ∣ n := Nat.not_dvd_of_pos_of_lt hn hjn
  set Φ : ℤ := (Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) with w149044
  have w597031 : (Polynomial.cyclotomic (n * j) ℝ).eval (N : ℝ) = (Φ : ℝ) := by
    rw [← Polynomial.map_cyclotomic (n * j) (Int.castRingHom ℝ)]
    have : (N : ℝ) = ((N : ℤ) : ℝ) := by push_cast; rfl
    rw [this, Polynomial.eval_intCast_map]
    rfl
  have w751008 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have w800715 := w974941 (N : ℝ) n j w751008 hj w971654
  rw [w597031] at w800715
  have hb := w717510 N j hN (by omega)
  have w457901 : (j : ℝ) * ((N : ℝ) + 1) < (N : ℝ) ^ j - 1 := by
    have : ((j * (N + 1) + 1 : ℕ) : ℝ) < ((N ^ j : ℕ) : ℝ) := by exact_mod_cast hb
    push_cast at this
    linarith
  have ht : 0 < n.totient := Nat.totient_pos.mpr hn
  obtain ⟨s, hs⟩ : ∃ s, n.totient = s + 1 := ⟨n.totient - 1, by omega⟩
  have hc : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hca : (N : ℝ) + 1 ≤ (N : ℝ) ^ j - 1 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj.one_lt.le
    nlinarith
  have w036682 : (j : ℝ) * ((N : ℝ) + 1) ^ n.totient < ((N : ℝ) ^ j - 1) ^ n.totient := by
    rw [hs, pow_succ, pow_succ]
    have h1 : ((N : ℝ) + 1) ^ s ≤ ((N : ℝ) ^ j - 1) ^ s := pow_le_pow_left₀ hc.le hca s
    have h2 : (0 : ℝ) < ((N : ℝ) + 1) ^ s := pow_pos hc s
    calc (j : ℝ) * (((N : ℝ) + 1) ^ s * ((N : ℝ) + 1))
        = ((N : ℝ) + 1) ^ s * ((j : ℝ) * ((N : ℝ) + 1)) := by ring
      _ < ((N : ℝ) + 1) ^ s * ((N : ℝ) ^ j - 1) := mul_lt_mul_of_pos_left w457901 h2
      _ ≤ ((N : ℝ) ^ j - 1) ^ s * ((N : ℝ) ^ j - 1) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
  have w584331 : (j : ℝ) < Φ := by
    have h3 : (j : ℝ) * ((N : ℝ) + 1) ^ n.totient < (Φ : ℝ) * ((N : ℝ) + 1) ^ n.totient :=
      lt_of_lt_of_le w036682 w800715
    exact lt_of_mul_lt_mul_right h3 (pow_pos hc _).le
  have w420520 : (j : ℤ) < Φ := by exact_mod_cast w584331
  have w116358 : 0 ≤ Φ := by have : (0 : ℤ) ≤ j := Nat.cast_nonneg j; linarith
  set w529036 : ℕ := Φ.toNat with w707708
  have w893981 : (w529036 : ℤ) = Φ := Int.toNat_of_nonneg w116358
  have w149498 : j < w529036 := by have := w420520; rw [← w893981] at this; exact_mod_cast this
  by_contra hcon
  push Not at hcon
  have w264725 : ∀ Q : ℕ, Q.Prime → Q ∣ w529036 → Q = j := by
    intro Q hQ w308868
    have w951605 : (Q : ℤ) ∣ Φ := by rw [← w893981]; exact_mod_cast w308868
    have w305288 := hcon Q hQ w951605
    have hmax := (w533357 N (n * j) Q (by omega) hk hQ w305288 w951605).1 j hj (dvd_mul_left j n)
    rcases (Nat.Prime.dvd_mul hQ).mp w305288 with h | h
    · have := Nat.le_of_dvd hn h
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hQ hj).mp h
  have w066310 : w529036 ≠ 1 := by omega
  have w080892 : j ∣ w529036 := by
    have := w264725 _ (Nat.minFac_prime w066310) (Nat.minFac_dvd w529036)
    rw [← this]
    exact Nat.minFac_dvd w529036
  have w214041 : (j : ℤ) ∣ Φ := by rw [← w893981]; exact_mod_cast w080892
  have hsub := (w533357 N (n * j) j (by omega) hk hj (dvd_mul_left j n) w214041).2
  have hodd : Odd j := hj.odd_of_ne_two (by omega)
  have w654061 := w518463 N (n * j) j hN hj hodd (dvd_mul_left j n) hk hsub w529036 w893981
  have w462571 := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : w529036 ≠ 0)
    (fun {d} hd h => w264725 d hd h)
  set L := w529036.primeFactorsList.length
  by_cases hL : 2 ≤ L
  · exact w654061 (w462571 ▸ pow_dvd_pow j hL)
  · have : w529036 ≤ j ^ 1 := by
      rw [w462571]
      exact Nat.pow_le_pow_right hj.pos (by omega)
    rw [pow_one] at this
    omega

end

end w507089

end v648205
