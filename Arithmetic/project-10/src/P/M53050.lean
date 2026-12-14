module
public import P.M15497

@[expose] public section

namespace w387988

def w405488 : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ),
    1 ≤ M ∧ (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = ((W.LFunction n : ℤ) : ℂ)) ∧
      (w = 1 ∨ w = -1) ∧ ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
        f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ

def w326980 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ),
    1 ≤ M ∧ M ∣ 1728 * ∏ p ∈ W.Δ.natAbs.primeFactors, (if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) ∧
      (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = (((W.baseChange ℚ).LFunction n : ℤ) : ℂ)) ∧
      (w = 1 ∨ w = -1) ∧ ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
        f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ

theorem w370165 (h : w405488) : w656397 := by
  intro W hW
  obtain ⟨M, f, w, hM, hq, hw, hf⟩ := h W hW
  refine ⟨M, f, hM, hq, ?_⟩
  rcases hw with rfl | rfl
  · exact ⟨1, by simpa using hf⟩
  · exact ⟨-1, by simpa using hf⟩

def w634774 : Prop :=
  w778656 → w224247 → w665571 → w516861 → w247297 →
    w217310 → w916614 → w326980 → w573841 ∧ w860395

end w387988
