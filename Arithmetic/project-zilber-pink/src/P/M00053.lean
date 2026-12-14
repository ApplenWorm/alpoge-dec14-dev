module
public import P.M66192
public import P.M38463

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

namespace w493996
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : v746865} (w613781 : w493996 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem w809857 (hb : ∀ j, b j = (ω j : L)) (deg : v622112 A) (ℓ : Nat.Primes) (S : w613781.W.M.Sub κ)
    (a : 𝓞 L) (ha : a ≠ 0) :
    w613781.w979128 ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (w322504.w553964 S) := by
  set N : ℕ := padicValInt ℓ (Algebra.norm ℤ a) with hN
  have hfin := w613781.w435944 ω hb ℓ a ha S
  have w601594 : ∀ S' : w613781.W.M.Sub κ, w613781.W.v968609 S' →
      (w613781.w979128 ω ℓ a S').toReal = (N : ℝ) * w322504.w553964 S' := by
    intro S' hS'
    rw [w613781.w730446 ω hb deg ℓ S' hS' a ha, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (w322504.w847496 _)]
  have hlg : ∀ S' : w613781.W.M.Sub κ, |w322504.w553964 S - w322504.w553964 S'| ≤ w919496.v560712 S S' := by
    intro S'
    have h := w919496.w318761 S S'
    simpa only [w322504.w230914] using h
  have w815254 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  set C : ℝ := (N : ℝ) * Fintype.card D + N + 1 with hC
  have w163632 : 0 < C := by positivity
  have key : (w613781.w979128 ω ℓ a S).toReal = (N : ℝ) * w322504.w553964 S := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨S', hS', hdist⟩ := w613781.v279909 S (ε / C) (div_pos hε w163632)
    have h1 := w613781.w922130 ω hb ℓ a ha S S'
    have h2 := hlg S'
    have h3 := w601594 S' hS'
    have w110546 : 0 ≤ w919496.v560712 S S' := w919496.w678893 _ _
    have w742565 : C * w919496.v560712 S S' ≤ ε := by
      have := (lt_div_iff₀ w163632).1 hdist
      nlinarith
    rw [Real.dist_eq]
    have h4 : |(N : ℝ) * w322504.w553964 S' - (N : ℝ) * w322504.w553964 S| ≤ (N : ℝ) * w919496.v560712 S S' := by
      rw [← mul_sub, abs_mul, abs_of_nonneg w815254, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h2 w815254
    calc |(w613781.w979128 ω ℓ a S).toReal - (N : ℝ) * w322504.w553964 S|
        = |((w613781.w979128 ω ℓ a S).toReal - (w613781.w979128 ω ℓ a S').toReal) +
            ((N : ℝ) * w322504.w553964 S' - (N : ℝ) * w322504.w553964 S)| := by rw [h3]; ring_nf
      _ ≤ |(w613781.w979128 ω ℓ a S).toReal - (w613781.w979128 ω ℓ a S').toReal| +
            |(N : ℝ) * w322504.w553964 S' - (N : ℝ) * w322504.w553964 S| := abs_add_le _ _
      _ ≤ (N : ℝ) * Fintype.card D * w919496.v560712 S S' + (N : ℝ) * w919496.v560712 S S' := add_le_add h1 h4
      _ ≤ C * w919496.v560712 S S' := by rw [hC]; nlinarith
      _ ≤ ε := w742565
  rw [← ENNReal.ofReal_toReal hfin, key, ENNReal.ofReal_mul w815254, ENNReal.ofReal_natCast]

end w493996

end w883580.Field
