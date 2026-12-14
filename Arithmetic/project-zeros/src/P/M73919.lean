module
public import P.M68732

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w109470

open w883580 w357961 w357961.w080701 w903466

theorem w339015 {a T : ℝ} (n : ℕ) (hn : n ≠ 0) (ha : 0 ≤ a) (h : a ^ n ≤ T) : a ≤ T ^ ((n : ℝ)⁻¹) :=
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)

theorem w919878 {w : w883580.w178017} {Γ Δ Δ' : Type} (X : w131897 → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    w851296 w.A.tow058570 (fun o => f (X o)) = w851296 w.A.tow058570 (fun o => f' (X o)) := by
  unfold w851296
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem w732377 {lo : ℝ} {Q : ℕ} (hQ : 0 < (Q : ℝ)) (h : lo ≤ Real.log Q) : Real.exp lo ≤ Q := by
  rw [← Real.exp_log hQ]
  exact Real.exp_le_exp.2 h

end w920300.Base.w109470
