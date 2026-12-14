module

public import P.M52630
import P.M11308

noncomputable section

namespace w439130.w611278

open Matrix Complex

private lemma w711030 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ)
    (p q : Fin g → ℤ) :
    w695093 τ M p q =
      w778996 τ (fun j => (M : ℤ) * q j) (fun j => (M : ℤ) * p j) := by
  funext j
  simp only [w695093, w778996, Pi.add_apply, Int.cast_mul, Int.cast_natCast]
  ring

private lemma w062403 {g M : ℕ} (hM : 0 < M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (u : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : w935068 g M) :
    w304546 M τ (u + w695093 τ M p q) c =
      exp (-(Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ
            τ *ᵥ fun j => (((M : ℤ) * q j : ℤ) : ℂ))) -
          2 * Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ u)) *
        w304546 M τ u c := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [w711030, w925158 g M τ u _ _ c hτ]
  congr 1
  set k : ℤ := ∑ j, ((c.1 j : ℕ) : ℤ) * p j - ∑ j, q j * ((c.2 j : ℕ) : ℤ) with hk
  have h₁ : ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ fun j => u j + ((c.2 j : ℕ) : ℂ) / M) =
      ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ u) + ∑ j, (q j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have h₂ : ((fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (p j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  conv_rhs => rw [← mul_one (exp _), ← exp_int_mul_two_pi_mul_I k]
  rw [← exp_add, h₁, h₂, hk]
  congr 1
  push_cast
  ring

end w439130.w611278

end

public section

namespace w439130.w611278

open Matrix Complex

theorem w197567 : w559888 := by
  intro g M τ σ ε hM hτ u p q
  refine ⟨exp (-(Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (((M : ℤ) * q j : ℤ) : ℂ))) -
      2 * Real.pi * I * ((fun j => (((M : ℤ) * q j : ℤ) : ℂ)) ⬝ᵥ u)), exp_ne_zero _, ?_⟩
  funext c
  simp only [w978366, Pi.smul_apply, smul_eq_mul]
  rw [w062403 hM hτ.1, mul_left_comm]

end w439130.w611278

end
