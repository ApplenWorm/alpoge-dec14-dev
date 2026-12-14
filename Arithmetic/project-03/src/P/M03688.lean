module
public import P.M36473
public import P.M84782

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

variable {x : F} (hx : w903725 k x)
include hx

private theorem w032047 {y : F} (hy : y ≠ 0) (hd : w093574 k x y = 1) (b : v921748 k F)
    (n : ℤ) : v711957 k x b (y ^ n) = if n = -1 then ((b.v121985 y : ℤ) : k) else 0 := by
  have w336925 : w903725 k y := (w646193 hx).2 (by rw [hd]; exact one_ne_zero)
  suffices key : ∀ N : ℕ, ∀ n : ℤ, (n + 1).natAbs = N →
      v711957 k x b (y ^ n) = if n = -1 then ((b.v121985 y : ℤ) : k) else 0 from key _ n rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n hN
  by_cases hn : n = -1
  · subst hn
    simp only [↓reduceIte]
    rw [zpow_neg_one, ← w428978 hx b hy, hd, one_div]
  simp only [hn, ↓reduceIte]
  by_cases hk : ((n + 1 : ℤ) : k) = 0
  · have w143865 : n + 1 ≠ 0 := fun h => hn (by omega)
    set p := ringChar k with w218842
    have hdvd : (p : ℤ) ∣ n + 1 := (CharP.intCast_eq_zero_iff k p _).1 hk
    have hp0 : p ≠ 0 := by
      rintro h0
      rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
      exact w143865 hdvd
    have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    have : Fact p.Prime := ⟨hp⟩
    have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
    obtain ⟨q, hq⟩ := hdvd
    have w190203 : q ≠ 0 := by rintro rfl; exact w143865 (by simpa using hq)
    have hsplit : y ^ n = (y ^ (q - 1)) ^ p * y ^ (p - 1) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ hy]
      congr 1
      push_cast [Nat.cast_sub hp.one_le]
      linear_combination hq
    have w118699 : w413698 p x (y ^ n) = w413698 p y (y ^ n) := by
      have := w132332 p hx w336925 (y ^ n)
      rwa [hd, mul_one, mul_one] at this
    have w846563 : w413698 p x (y ^ n) = y ^ (q - 1) := by
      rw [w118699, hsplit, w481417 p w336925, w505093 p w336925, mul_one]
    have hlt : (q - 1 + 1).natAbs < N := by
      rw [sub_add_cancel, ← hN, hq, Int.natAbs_mul, Int.natAbs_natCast]
      have : 0 < q.natAbs := Int.natAbs_pos.2 w190203
      nlinarith [hp.two_le]
    have w094685 : q - 1 ≠ -1 := fun h => w190203 (by omega)
    rw [← w782417 p hx b, w846563, ih _ hlt (q - 1) rfl]
    simp only [w094685, ↓reduceIte]
    exact zero_pow hp.ne_zero
  · have hD : w093574 k x (y ^ (n + 1)) = ((n + 1 : ℤ) : F) * y ^ n := by
      rw [Derivation.leibniz_zpow, hd, add_sub_cancel_right, smul_eq_mul, mul_one, zsmul_eq_mul]
    have w365541 : y ^ n = algebraMap k F ((n + 1 : ℤ) : k)⁻¹ * w093574 k x (y ^ (n + 1)) := by
      rw [hD, ← mul_assoc, ← map_intCast (algebraMap k F), ← map_mul, inv_mul_cancel₀ hk, map_one,
        one_mul]
    rw [w365541, w544606 hx, w196754 hx, mul_zero]

theorem w972126 (c : k) (n : ℕ) (b : v921748 k F) (hb : 0 < b.v121985 (x - algebraMap k F c)) :
    v711957 k x b (((x - algebraMap k F c) ^ n)⁻¹) =
      if n = 1 then ((b.v121985 (x - algebraMap k F c) : ℤ) : k) else 0 := by
  have hy : x - algebraMap k F c ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [v921748.v121985] at hb
  have hd : w093574 k x (x - algebraMap k F c) = 1 := by
    rw [map_sub, w853243 hx, Derivation.map_algebraMap, sub_zero]
  rw [← zpow_natCast, ← zpow_neg, w032047 hx hy hd]
  simp only [neg_inj, Nat.cast_eq_one]


theorem w041948 (n : ℤ) (b : v921748 k F) (hb : b.v121985 x < 0) :
    v711957 k x b (x ^ n) = if n = -1 then ((b.v121985 x : ℤ) : k) else 0 := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [v921748.v121985] at hb
  exact w032047 hx hx0 (w853243 hx) b n


end w655421
