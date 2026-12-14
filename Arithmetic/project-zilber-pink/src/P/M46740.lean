import P.M80413
import P.M32929

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w926680.w682902
open Matrix w581521.L
variable {D : w063846}

def wt (a : Fin 5) : ℤ := a.val - 2
theorem w866110 {n : ℕ} {R : Type} [Field R] [CharZero R] {π : Fin 5 → w427199 n R} (s : ∑ a, π a = 1) {A X : w427199 n R}
    (h : ∀ a, A * π a = wt a • π a ∧ π a * A = wt a • π a) (c : X * A = A * X) (a : Fin 5) : π a * X = X * π a := by
  have z : ∀ b a, b ≠ a → π b * X * π a = 0 := fun b a n => by
    have e : wt b • (π b * X * π a) = wt a • (π b * X * π a) := by
      rw [← smul_mul_assoc, ← smul_mul_assoc, ← (h b).2, ← mul_smul_comm, ← (h a).1, mul_assoc _ A, ← c, ← mul_assoc, ← mul_assoc]
    rw [← sub_eq_zero, ← sub_smul, ← Int.cast_smul_eq_zsmul R] at e
    exact (smul_eq_zero.1 e).resolve_left (Int.cast_ne_zero.2 fun k => n (Fin.ext (by unfold wt at k; omega)))
  have e1 : π a * X = π a * X * π a := by
    rw [← Finset.sum_eq_single a (fun b _ n => z a b n.symm) (fun h => absurd (Finset.mem_univ _) h), ← Finset.mul_sum, s, mul_one]
  have e2 : X * π a = π a * X * π a := by
    rw [← Finset.sum_eq_single a (fun b _ n => z b a n) (fun h => absurd (Finset.mem_univ _) h), ← Finset.sum_mul, ← Finset.sum_mul, s,
      one_mul]
  exact e1.trans e2.symm
theorem w466165 {c : D.w498032} (g : H.v897839 c) : ∃ (π : Fin 5 → w427199 D.n ℚ) (h : w295602 D.n ℚ), (∀ j, π 4 *ᵥ w684624 (c.N j) = w684624 (c.N j)) ∧
    ∑ a, π a = 1 ∧ (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∀ a, ad D.L ℚ h * π a = wt a • π a ∧ π a * ad D.L ℚ h = wt a • π a := by
  obtain ⟨π, p1, p2, w042049, w182631⟩ := g
  have k : ∀ (s : Fin 5 → ℚ) b, (∑ a, s a • π a) * π b = s b • π b ∧ π b * ∑ a, s a • π a = s b • π b := fun s b => by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, w042049, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, and_self]
  have hα := (w182631 2 two_pos).2.2.1
  have w456038 := k fun a => (2 : ℚ) ^ (2 - (a.val : ℤ))
  have w475049 := k fun a => (wt a : ℚ)
  generalize (∑ a : Fin 5, (2 : ℚ) ^ (2 - (a.val : ℤ)) • π a) = α at hα w456038
  generalize (∑ a : Fin 5, (wt a : ℚ) • π a) = δ at w475049
  have ex : ∀ A B : w427199 D.n ℚ, (∀ c b, π c * (A * π b) = π c * (B * π b)) → A = B := fun A B e => by
    have : ∀ A : w427199 D.n ℚ, A = ∑ c, ∑ b, π c * (A * π b) := fun A => by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, p2, mul_one, one_mul]
    exact (this A).trans ((Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => e c b).trans (this B).symm)
  have d : ∀ a x, ad D.L ℚ (δ *ᵥ π a *ᵥ x) = δ * ad D.L ℚ (π a *ᵥ x) - ad D.L ℚ (π a *ᵥ x) * δ := fun a x => ex _ _ fun c b => by
    have e := congrArg (fun M => π c * (M * π b)) (hα (π a *ᵥ x))
    beta_reduce at e
    rw [mulVec_mulVec, (w456038 a).1, smul_mulVec, w758509, mul_assoc, mul_assoc, (w456038 b).1, ← mul_assoc (π c) α, (w456038 c).2] at e
    rw [mulVec_mulVec, (w475049 a).1, smul_mulVec, w758509, sub_mul, mul_sub, mul_assoc, mul_assoc, (w475049 b).1, ← mul_assoc (π c) δ, (w475049 c).2]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← sub_smul] at e ⊢
    generalize π c * (ad D.L ℚ (π a *ᵥ x) * π b) = T at e ⊢
    rcases eq_or_ne T 0 with rfl | n
    · rw [smul_zero, smul_zero]
    have e2 := smul_left_injective ℚ n e
    rw [← zpow_add₀ two_ne_zero] at e2
    have w694113 := zpow_right_injective₀ two_pos (by norm_num) e2
    rw [← Int.cast_sub, show wt a = wt c - wt b by unfold wt; omega]
  obtain ⟨h, rfl⟩ := w492796 (L := D.L) D.mem (δ := δ) fun x => by
    have e : x = ∑ a, π a *ᵥ x := by rw [← sum_mulVec, p2, one_mulVec]
    rw [e, mulVec_sum, w963047, w963047, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => d a x
  exact ⟨π, h, p1, p2, w042049, fun a => by simpa only [Int.cast_smul_eq_zsmul] using w475049 a⟩

end w581521.w926680.w682902
