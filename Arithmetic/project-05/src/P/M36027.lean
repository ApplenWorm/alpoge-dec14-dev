module
public import P.M73343
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace w439130.w409989

namespace w644638

open Polynomial

variable (p : ℕ) [Fact p.Prime]

noncomputable abbrev w207797 : (ZMod p)[X] := X ^ 2 - X - 1

abbrev w709737 : Type := AdjoinRoot (w207797 p)

lemma w494611 : (w207797 p).natDegree = 2 := by
  unfold w207797
  compute_degree!

lemma w319932 : (w207797 p).degree = 2 := by
  unfold w207797
  compute_degree!

lemma w177932 : (AdjoinRoot.root (w207797 p)) ^ 2 = AdjoinRoot.root (w207797 p) + 1 := by
  have h := AdjoinRoot.eval₂_root (w207797 p)
  simp only [w207797, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at h
  linear_combination h

lemma w335552 (n : ℕ) : (AdjoinRoot.root (w207797 p)) ^ (n + 1) =
    (Nat.fib (n + 1) : w709737 p) * AdjoinRoot.root (w207797 p) + Nat.fib n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two, Nat.cast_add]
    linear_combination (Nat.fib (n + 1) : w709737 p) * w177932 p

lemma w844736 (a b : ZMod p)
    (h : AdjoinRoot.of (w207797 p) a * AdjoinRoot.root (w207797 p) +
      AdjoinRoot.of (w207797 p) b = 0) : a = 0 ∧ b = 0 := by
  have w062960 : AdjoinRoot.mk (w207797 p) (C a * X + C b) = 0 := by
    simpa [AdjoinRoot.mk_X, AdjoinRoot.mk_C] using h
  rw [AdjoinRoot.mk_eq_zero] at w062960
  have hq : C a * X + C b = 0 := by
    refine eq_zero_of_dvd_of_degree_lt w062960 ?_
    rw [w319932]
    exact lt_of_le_of_lt degree_linear_le (by decide)
  have h0 := congrArg (coeff · 0) hq
  have h1 := congrArg (coeff · 1) hq
  simp at h0 h1
  exact ⟨h1, h0⟩

instance : Nontrivial (w709737 p) :=
  AdjoinRoot.nontrivial _ (by rw [w319932]; decide)

instance : CharP (w709737 p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (w709737 p)).injective p

lemma w741998 (hp2 : p ≠ 2) :
    2 * (AdjoinRoot.root (w207797 p)) ^ p =
      1 + 5 ^ (p / 2) * (2 * AdjoinRoot.root (w207797 p) - 1) := by
  have hp : p.Prime := Fact.out
  have hpk : p = 2 * (p / 2) + 1 := by
    have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega
  have hs : (2 * AdjoinRoot.root (w207797 p) - 1) ^ 2 = 5 := by
    linear_combination 4 * w177932 p
  have w217862 : (2 * AdjoinRoot.root (w207797 p) - 1) ^ p =
      5 ^ (p / 2) * (2 * AdjoinRoot.root (w207797 p) - 1) := by
    rw [(congrArg _ hpk : _ ^ p = _ ^ (2 * (p / 2) + 1)), pow_succ, pow_mul, hs]
  have h2 : (2 : w709737 p) ^ p = 2 := by
    have h := congrArg (AdjoinRoot.of (w207797 p)) (ZMod.pow_card (2 : ZMod p))
    rwa [map_pow, map_ofNat] at h
  have w613992 := add_pow_char (1 : w709737 p) (2 * AdjoinRoot.root (w207797 p) - 1) p
  rw [one_pow, w217862, show (1 : w709737 p) + (2 * AdjoinRoot.root (w207797 p) - 1) =
    2 * AdjoinRoot.root (w207797 p) by ring, mul_pow, h2] at w613992
  exact w613992

end w644638

open w644638 in
theorem w184598 : w644638 := by
  intro p hp hp2
  have := Fact.mk hp
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  have w136777 := w335552 p q
  rw [← hq] at w136777
  have w745081 := w844736 p (2 * Nat.fib p - 2 * 5 ^ (p / 2))
    (2 * Nat.fib q - 1 + 5 ^ (p / 2)) (by
      simp only [map_sub, map_mul, map_add, map_natCast, map_pow, map_ofNat, map_one]
      linear_combination w741998 p hp2 - 2 * w136777)
  have w376289 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  have hA : (Nat.fib p : ZMod p) = 5 ^ (p / 2) :=
    mul_left_cancel₀ w376289 (by linear_combination w745081.1)
  refine ⟨hA, ?_⟩
  have w423081 : Nat.fib (p + 1) = Nat.fib q + Nat.fib p := by
    rw [hq, Nat.fib_add_two]
  rw [w423081, Nat.cast_add]
  linear_combination 2 * hA + w745081.2

end w439130.w409989
