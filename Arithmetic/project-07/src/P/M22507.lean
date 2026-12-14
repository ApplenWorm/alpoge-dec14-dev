module
public import P.M50687
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

@[expose] public section

noncomputable section
namespace w439130.w979832.v174840

private theorem w559228 {d : WithBot ℕ∞} (h : d + 1 ≤ 2) : d ≤ 1 := by
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe n =>
    induction n using ENat.recTopCoe with
    | top => exact absurd h (by decide)
    | coe k =>
      have h' : (((k + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) := by simpa using h
      rw [WithBot.coe_le_coe, Nat.cast_le] at h'
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast (by omega : k ≤ 1))

theorem w639114 : w016492 := by
  intro m I H hI hdim hH
  have hle : I ≤ I ⊔ Ideal.span {H} := le_sup_left
  refine w559228 (le_trans ?_ hdim)
  refine ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
    (r := Ideal.Quotient.mk I H) ?_ ?_
  · refine mem_nonZeroDivisors_of_ne_zero ?_
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self H)

end w439130.w979832.v174840
