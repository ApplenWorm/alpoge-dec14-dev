import P.M15930
import P.M86607
import P.M25899
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix Polynomial w581521.L
section
variable {n : ℕ} {Lt : w148367 n} {F : Type} [Field F] [CharZero F] {h : w295602 n F}
theorem w758338 (n : ℕ) : w399838.Y.w213904 (w399838.Y.w943200 n) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) => ∀ w : Fin n → ℤ, ∃ w' : Fin n → ℤ, (∀ a, |w' a| ≤ c) ∧ ∀ a b d, w a + w b = w d ↔ w' a + w' b = w' d :=
  ⟨8 ^ 4 ^ n, w399838.w607228.w427780 n⟩
theorem w522962 (n : ℕ) : w399838.Y.w213904 (w399838.Y.w943200 n) (w399838.Y.v836415 2) w399838.Y.w943200 fun (c : ℕ) => ∀ (Lt : w148367 n) (F : Type) [Field F] [CharZero F] h, (w825663 Lt ℚ).det ≠ 0 → w471043 Lt h → ∃ h', w471043 Lt h' ∧
    (∀ (i : ℤ) x, x ≠ 0 → ad Lt F h' *ᵥ x = (i : F) • x → |i| ≤ c) ∧ ∀ x, ad Lt F h *ᵥ x = 0 ↔ ad Lt F h' *ᵥ x = 0 := by
  obtain ⟨c, hc⟩ := w758338 n
  refine ⟨c, fun Lt F _ _ h u z => ?_⟩
  obtain ⟨P, w, w648140, e⟩ := z.v469795
  obtain ⟨w', b, k⟩ := hc w
  obtain ⟨δ, e1⟩ : ∃ δ, δ * P = P * diagonal fun a => (w' a : F) := ⟨_ * P⁻¹, by rw [Matrix.mul_assoc, (w393052 w648140).2, Matrix.mul_one]⟩
  have e2 : ∀ a, δ *ᵥ P.col a = (w' a : F) • P.col a := fun a => funext fun i =>
    (congrFun (congrFun e1 i) a).trans (by rw [mul_diagonal, mul_comm]; rfl)
  have w694113 : ∀ a, ad Lt F (δ *ᵥ P.col a) = δ * ad Lt F (P.col a) - ad Lt F (P.col a) * δ := fun a => w891651 w648140 fun a' => by
    have := (w104985 w648140 e1 (w' a + w' a') _).2 fun d m => ((k a a' d).1 ((w104985 w648140 (w695267 e) (w a + w a')
      (ad Lt F (P.col a) *ᵥ P.col a')).1 (by
        rw [L.v511422, e, e, w758509, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]) d m).symm).symm
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, e2, e2, w758509, smul_mulVec, mulVec_smul, Int.cast_add, add_smul,
      add_sub_cancel_right]
  obtain ⟨h', rfl⟩ := w476069.w473444.v668078 (L := Lt) (w967421 u) (δ := δ) fun x => by
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 w648140 x
    rw [show P *ᵥ x = ∑ a, x a • P.col a from funext fun i => by simp [mulVec, dotProduct, mul_comm]]
    simp only [mulVec_sum, mulVec_smul, w963047, w758509, w694113, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      Finset.sum_sub_distrib]
  refine ⟨h', ⟨Finset.univ.image w', w891651 w648140 fun a => ?_⟩, fun i x x0 a => ?_, fun x => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_image_of_mem w' (Finset.mem_univ a)), map_mul, ← mulVec_mulVec, w245252, e2, sub_self,
      mulVec_zero, zero_mulVec]
  · obtain ⟨d, m⟩ := Function.ne_iff.1 (show P⁻¹ *ᵥ x ≠ 0 from fun f => x0 (by
      rw [← one_mulVec x, ← (w393052 w648140).1, ← mulVec_mulVec, f, mulVec_zero]))
    exact (w104985 w648140 e1 i x).1 a d m ▸ b d
  · have t1 := w104985 w648140 (w695267 e) 0 x
    have t2 := w104985 w648140 e1 0 x
    rw [Int.cast_zero, zero_smul] at t1 t2
    rw [t1, t2]
    exact forall₂_congr fun a _ => by have := k a a a; omega
end
section
variable {n l : ℕ} [hl : Fact l.Prime] {Lt : w148367 n} {h : w295602 n ℚ_[l]}
variable {e : Fin n → ℤ} {v : w295602 n ℚ_[l]} {κ κ' : w427199 n ℚ_[l]}
end
end w581521.w380013
