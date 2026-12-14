module

public import P.M48366
public import P.M84415

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017} {sc : w816080} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}

theorem w294667 (J : w.w514595 sc q a) (J' : w.w514595 sc q b) {X : w131897 → ZMod q} (hX : w369767 X) :
    dist (J.Y X) (J'.Y X) ≤ √(w817216 sc.n a b) + 20 * √(sc.e * sc.T) := by
  have h1 := J.w099495 w hX
  have h2 := J'.w099495 w hX
  have h3 := J.w366186 w J' hX
  have hd := v758105 (J.Y X) (J'.Y X)
  have he : 0 ≤ sc.e * sc.T := by have := sc.w126749; have := sc.w487912; positivity
  unfold w817216
  set D := w081091 sc.n a a + w081091 sc.n b b - 2 * w081091 sc.n a b with hD
  have hsq : dist (J.Y X) (J'.Y X) ^ 2 ≤ D + 400 * (sc.e * sc.T) := by
    rw [hd, hD]
    have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
    nlinarith
  have hs1 := Real.sqrt_nonneg D
  have w344415 := Real.sqrt_nonneg (sc.e * sc.T)
  have w874173 := Real.sq_sqrt he
  have w348618 : D ≤ √D ^ 2 := by
    rcases le_or_gt 0 D with h0 | h0
    · rw [Real.sq_sqrt h0]
    · nlinarith [sq_nonneg (√D)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  nlinarith

theorem w685879 {Q : ℕ} [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : w841544 sc)
    (w173335 : w.w514595 sc Q a) (w961230 : w.w514595 sc Q b)
    (w473444 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • (a + b))) {w872185 : w551197 w sc q ((1 / 2 : ℝ≥0) • (a + b))} (w124710 : w464626 w872185)
    {ζ : w551197 w sc q a} {ζ' : w551197 w sc q b} (hζ : w464626 ζ)
    (hζ' : w464626 ζ') {X : w131897 → ZMod q} (hX : w369767 X) :
    dist (ζ.Y X) (ζ'.Y X) ≤ √(w817216 sc.n a b) + √(2 / sc.T + v670591 sc 2 ^ 2 / 50) := by
  have h1 := hζ.w803044 X hX
  have h2 := hζ'.w803044 X hX
  have h3 := w703840 hQ w869645 hT w173335 w961230 w473444 w124710 hζ hζ' hX
  have hd := v758105 (ζ.Y X) (ζ'.Y X)
  have hT : 0 < sc.T := by have := sc.w487912; linarith
  have hc : 0 ≤ v670591 sc 1 := by unfold v670591; positivity
  have he : 0 ≤ 2 / sc.T + v670591 sc 2 ^ 2 / 50 := by positivity
  unfold w817216
  set D := w081091 sc.n a a + w081091 sc.n b b - 2 * w081091 sc.n a b with hD
  set E := 2 / sc.T + v670591 sc 2 ^ 2 / 50 with hE
  have hsq : dist (ζ.Y X) (ζ'.Y X) ^ 2 ≤ D + E := by
    rw [hd, hD, hE]
    have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
    have : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    nlinarith
  have hs1 := Real.sqrt_nonneg D
  have w344415 := Real.sqrt_nonneg E
  have w874173 := Real.sq_sqrt he
  have w348618 : D ≤ √D ^ 2 := by
    rcases le_or_gt 0 D with h0 | h0
    · rw [Real.sq_sqrt h0]
    · nlinarith [sq_nonneg (√D)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  nlinarith

end w920300.w648824
