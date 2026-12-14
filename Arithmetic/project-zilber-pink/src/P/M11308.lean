module
public import P.M60445

noncomputable section

namespace w439130.w611278

open Matrix Complex

private def w745677 {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : w935068 g N) (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / N
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
    2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N))

private lemma w630433 {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : w935068 g N) :
    w304546 N τ z c = ∑' n, w745677 N τ z c n :=
  rfl

private lemma w121944 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (x y : Fin g → ℂ) : x ⬝ᵥ τ *ᵥ y = y ⬝ᵥ τ *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma w051941 {g N : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) (c : w935068 g N)
    (n : Fin g → ℤ) :
    w745677 N τ (z + w778996 τ p q) c n =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        w745677 N τ z c (n + p) := by
  set w919333 : Fin g → ℂ := fun j => (p j : ℂ)
  set w443216 : Fin g → ℂ := fun j => (q j : ℂ)
  set w912468 : Fin g → ℂ := fun j => (n j : ℂ)
  set α : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / N
  set w : Fin g → ℂ := fun j => z j + ((c.2 j : ℕ) : ℂ) / N
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = w912468 + α := rfl
  have w573381 : (fun j => ((n + p) j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = w912468 + α + w919333 := by
    funext j
    simp only [Pi.add_apply, Int.cast_add, w912468, α, w919333]
    ring
  have hz : (fun j => (z + w778996 τ p q) j + ((c.2 j : ℕ) : ℂ) / N) =
      w + τ *ᵥ w919333 + w443216 := by
    funext j
    simp only [w778996, Pi.add_apply, w, w919333, w443216]
    ring
  have hk : (((n ⬝ᵥ q : ℤ)) : ℂ) = w912468 ⬝ᵥ w443216 := by
    simp [dotProduct, w912468, w443216]
  simp only [w745677]
  rw [hu, w573381, hz, show (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) = w from rfl]
  conv_rhs => rw [← mul_one (exp _ * exp _), ← exp_int_mul_two_pi_mul_I (n ⬝ᵥ q)]
  rw [← exp_add, ← exp_add, hk]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [w121944 hτ w919333 w912468, w121944 hτ w919333 α]
  ring

end w439130.w611278

public section

namespace w439130.w611278

open Matrix Complex

theorem w925158 : w940065 := by
  intro g N τ z p q c hτ
  simp only [w630433, w051941 hτ]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight p).tsum_eq (w745677 N τ z c)

end w439130.w611278

end
