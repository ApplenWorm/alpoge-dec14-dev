module

public import P.M45441
public import P.M88990
public import P.M44989
public import P.M93616

@[expose] public section

noncomputable section
namespace w883580.v602443
open w357961 w357961.v746865

variable {A : v746865} (d : v622112 A)

theorem w829959 {C : ℝ} (hC : 96 ≤ C) : d.w292158 C := by
  intro y z δ R hδ hR w971534 w001209 hy hz
  have hw : ∀ ℓ : Nat.Primes, |Real.log ℓ| ≤ 1 * Real.log ℓ := fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  have hχ : ∀ S S' : A.M.Sub Unit, A.v968609 S → A.v968609 S' →
      d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ S S' - 4 ≤
        d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
    intro S S' hS hS'
    have := d.v281426 hS hS'
    simpa using this
  have hm := d.w602736 hδ hR w971534 w001209 hy hz (fun S => d.deg S) (w440243 d) (w133768 d)
    (fun ℓ => Real.log ℓ) 1 hw 4 (by norm_num) hχ
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ C * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right hC hl
  unfold v622112.w354763 v622112.D
  nlinarith

end w883580.v602443
