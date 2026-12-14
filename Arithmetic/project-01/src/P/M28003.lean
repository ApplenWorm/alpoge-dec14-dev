import P.M92619
import P.M71083

namespace w595962

open w242173.K w242173.K.w561525 Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}

namespace v377743

theorem mono {R' : Subring ℂ} (b : v377743 r W κ R) (le : R ≤ R') : v377743 r W κ R' :=
  ⟨le b.1, fun t => le (b.2.1 t), fun a => have ⟨h₀, h₁, j, h₂, h₃⟩ := b.2.2 a
    ⟨h₀, fun i => le (h₁ i), j, h₂, le h₃⟩⟩

theorem w110785 (b : v377743 r W κ R) (hx : IsRat x) (hz : IsRat z) (t : ℤ) : ex (t * sym x z) ∈ R := by
  obtain ⟨q, e⟩ := w513710 hx hz
  simpa [e] using b.2.1 (t * q)

theorem w070338 (b : v377743 r W κ R) (hx : IsRat x) : κ * w385834 W x ∈ R := by
  obtain ⟨a, rfl⟩ := w840024 hx
  obtain ⟨-, -, c, -⟩ := b.2.2 a
  simpa using (b.2.2 (a - w123946.w837989 c)).2.1 c

theorem v066753 (b : v377743 r W κ R) (hx : IsRat x) : ∃ l, ∃ u ∈ R, u * (κ * w385834 W (x + v422919 r l)) = 1 := by
  obtain ⟨a, rfl⟩ := w840024 hx
  obtain ⟨-, -, c, h₀, h₁⟩ := b.2.2 a
  refine ⟨up c, _, h₁, ?_⟩
  rw [v422919, ← w971033, ← w485553, ← w519803]
  exact div_mul_cancel₀ _ h₀

theorem w873625 (b : v377743 r W κ R) (k₀ : k ≠ 0) (hx : IsRat x) (l) :
    w512159 W κ k x l ∈ R := by
  have u : IsRat (v422919 k l) := w899225 (w103710 l) k₀
  rw [w512159, v159054, mul_left_comm]
  exact R.mul_mem (by simpa using b.w110785 u hx 1) (b.w070338 (w080968 hx u))

theorem v916542 (b : v377743 r W κ R) (hW : w421579 W) (k₀ : k ≠ 0) (l) : ∃ u ∈ R, ∃ c : w529675 (Fin h) k,
    ∀ z, w512159 W κ k z l = u * w512159 W κ k z (up c) := by
  have := NeZero.mk k₀
  obtain ⟨c, hc⟩ := v040221 (m := k) l
  obtain ⟨m, hm⟩ := hc 0
  rw [show up (0 : w529675 (Fin h) k) = 0 by ext <;> simp [up], zero_add, zero_add] at hm
  have e₁ : v422919 k l = v749107 c + w502884 m := by
    rw [v422919, hm, w240570, w586524, smul_add, w971033, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 k₀)]
  have e₂ := w883849 1 (v749107 c) (w502884 m) (w385834 W)
  rw [hW.w518426, w006831, ← w158689, ← inv_smul_eq_iff₀ (w714227 _)] at e₂
  refine ⟨_, R.mul_mem (b.w110785 (w103710 m) (w221882 c) (-1)) (b.2.1 (m.1 ⬝ᵥ m.2 : ℤ)), c, fun z => ?_⟩
  rw [w512159, w512159, e₁, ← e₂, v422919, ← w971033]
  simp only [Pi.smul_apply, smul_eq_mul, ex, ← Complex.exp_neg]
  push_cast
  ring_nf

end v377743

end w595962
