module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618
public import P.M72078

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w952985

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.Filter w920300.v193216

open Classical

theorem w002493 (g : w566519) (h η ε₁ : ℝ) (r κ : ℕ) (hr : 1 ≤ r) (hη : g.η = η) (hε : 0 < ε₁)
    (w316566 : ε₁ ≤ 1 / 10) (hβ : g.β * Real.exp ((⌈Real.log ε₁⁻¹ / η⌉₊ : ℝ) * η) = h) (k : Fin κ) (l : Fin (r + 1)) :
    (w684653 r η ⌊Real.log ε₁ / η⌋ l).w321324 h η =
      w715442 g ⌈Real.log ε₁⁻¹ / η⌉₊ ⌈Real.log ε₁⁻¹ / η⌉₊ ⌈Real.log 2 / η⌉₊ ((k, l) : w536022 κ r) := by
  have w458178 : 0 < η := hη ▸ g.w890138
  have w387727 : η ≤ 1 / 50 := hη ▸ g.w551512
  have hh : 0 < h := hβ ▸ mul_pos g.w751549 (Real.exp_pos _)
  have hpos : 0 ≤ Real.log ε₁⁻¹ / η :=
    div_nonneg (Real.log_nonneg ((one_le_inv₀ hε).mpr (by linarith))) w458178.le
  have hfl : ⌊Real.log ε₁ / η⌋ = -((⌈Real.log ε₁⁻¹ / η⌉₊ : ℕ) : ℤ) := by
    have w463900 : Real.log ε₁ / η = -(Real.log ε₁⁻¹ / η) := by rw [Real.log_inv]; ring
    rw [w463900, Int.floor_neg, Int.natCast_ceil_eq_ceil hpos]
  have hce : ⌈Real.log 2 / η⌉ = ((⌈Real.log 2 / η⌉₊ : ℕ) : ℤ) :=
    (Int.natCast_ceil_eq_ceil (div_nonneg (Real.log_nonneg (by norm_num)) w458178.le)).symm
  generalize w794563 : ⌈Real.log ε₁⁻¹ / η⌉₊ = kl at hβ hfl ⊢
  generalize w407437 : ⌈Real.log 2 / η⌉₊ = w202795 at hce ⊢
  have hβ' : g.β = h * Real.exp (-((kl : ℝ) * η)) := by
    rw [← hβ, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hnt : w715442 g kl kl w202795 ((k, l) : w536022 κ r) =
      w715442 (Base.w539914 h η hh w458178 w387727 kl w202795) kl kl w202795 ((k, l) : w536022 κ r) := by
    unfold w715442 w566519.w158275
    rw [hβ', hη]
    rfl
  rw [hnt, Base.w474271 hh w458178 w387727 kl w202795]
  congr 1
  funext j k'
  simp only [w684653, Base.w144721, hfl, hce, Nat.sub_sub]

end w920300.v599355.w952985
