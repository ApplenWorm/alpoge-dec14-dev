module

public import P.M78138
public import P.M81966
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ZMod

private theorem w381935 {p : ℕ} [Fact p.Prime]
    {h : ZMod p} (hh : h ≠ 0) (k : ZMod p) : ‖w109723 p h k‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by
  have hp : p.Prime := Fact.out
  have hS : ∀ u : (ZMod p)ˣ,
      w109723 p u (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (h * k)) = w109723 p 1 (h * k) := by
    intro u
    have := w051101 p u 1 (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (h * k))
    rw [mul_one] at this
    rw [this, ← mul_assoc, Units.mul_inv, one_mul]
  have hhk : w109723 p h k = w109723 p 1 (h * k) := by
    simpa using w051101 p (Units.mk0 h hh) 1 k
  have w807791 : (Fintype.card (ZMod p)ˣ : ℝ) = (p : ℝ) - 1 := by
    rw [ZMod.card_units p, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have key : ((p : ℝ) - 1) * ‖w109723 p h k‖ ^ 4 ≤
      ∑ a : ZMod p, ∑ b : ZMod p, ‖w109723 p a b‖ ^ 4 := by
    calc ((p : ℝ) - 1) * ‖w109723 p h k‖ ^ 4
        = ∑ u : (ZMod p)ˣ,
            ‖w109723 p u (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (h * k))‖ ^ 4 := by
          simp only [hS, hhk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w807791]
      _ ≤ ∑ u : (ZMod p)ˣ, ∑ b : ZMod p, ‖w109723 p u b‖ ^ 4 :=
          Finset.sum_le_sum fun u _ =>
            Finset.single_le_sum (f := fun b => ‖w109723 p (u : ZMod p) b‖ ^ 4)
              (fun b _ => by positivity) (Finset.mem_univ _)
      _ = ∑ a ∈ Finset.univ.map ⟨((↑) : (ZMod p)ˣ → ZMod p), Units.val_injective⟩,
            ∑ b : ZMod p, ‖w109723 p a b‖ ^ 4 := by
          rw [Finset.sum_map]
          rfl
      _ ≤ ∑ a : ZMod p, ∑ b : ZMod p, ‖w109723 p a b‖ ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
            Finset.sum_nonneg fun b _ => by positivity
  rw [w268769] at key
  have w540136 := w518227 (ZMod p)
  rw [ZMod.card] at w540136
  have hq : ((w377148 (ZMod p)).card : ℝ) ≤ 3 * ((p : ℝ) - 1) ^ 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr w540136
    push_cast [Nat.cast_sub hp.one_lt.le] at this
    exact this
  have hp1 : (0 : ℝ) < p - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  have hX : ‖w109723 p h k‖ ^ 4 ≤ 3 * (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by
    refine le_of_mul_le_mul_left ?_ hp1
    calc ((p : ℝ) - 1) * ‖w109723 p h k‖ ^ 4
        ≤ (p : ℝ) ^ 2 * (w377148 (ZMod p)).card := key
      _ ≤ (p : ℝ) ^ 2 * (3 * ((p : ℝ) - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = ((p : ℝ) - 1) * (3 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by ring
  nlinarith [sq_nonneg (p : ℝ)]

theorem w467965 {p : ℕ} [Fact p.Prime] {h k : ZMod p}
    (hhk : h ≠ 0 ∨ k ≠ 0) : ‖w109723 p h k‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by
  rcases hhk with hh | hk
  · exact w381935 hh k
  · rw [w616003]
    exact w381935 hk h

theorem w483237 {p : ℕ} [Fact p.Prime] {h k : ZMod p} (hhk : h ≠ 0 ∨ k ≠ 0) :
    ‖w109723 p h k‖ ≤ 2 * (p : ℝ) ^ ((3 : ℝ) / 4) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have w313712 : (1 : ℝ) ≤ 2 * (p : ℝ) ^ ((3 : ℝ) / 4) := by
    have := Real.one_le_rpow hp1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    linarith
  rcases eq_or_ne h 0 with rfl | hh
  · rw [w608619 (hhk.resolve_left (not_not.mpr rfl))]
    simpa using w313712
  rcases eq_or_ne k 0 with rfl | hk
  · rw [w370622 hh]
    simpa using w313712
  have hpos : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hr : (2 * (p : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = 16 * (p : ℝ) ^ 3 := by
    have he : (3 : ℝ) / 4 * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hpos, he,
      Real.rpow_natCast]
    norm_num
  have h4 := w467965 (p := p) (Or.inl hh) (k := k)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
  rw [hr]
  nlinarith [pow_nonneg hpos 3]

end ZMod
