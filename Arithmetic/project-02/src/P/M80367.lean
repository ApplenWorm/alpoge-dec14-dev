module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

variable {k : Type} [Field k] {r m : ℕ}

theorem w923624 (c : Fin (m + 1)) (w : Fin (r + 1) → Fin (m + 1)) (p : MvPolynomial (Fin (r + 1)) k) :
    ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ∃ H : MvPolynomial (Fin (m + 1)) k, H.IsHomogeneous D ∧
      ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (m + 1) → L), x c ≠ 0 →
        aeval x H = x c ^ D * aeval (fun l => x (w l) / x c) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun D _ => ⟨C a * X c ^ D, ?_, fun L _ _ x _ => ?_⟩⟩
    · simpa using (isHomogeneous_C (Fin (m + 1)) a).mul (isHomogeneous_X_pow c D)
    · simp only [map_mul, map_pow, aeval_C, aeval_X]
      ring
  | add p q hp hq =>
    obtain ⟨D₁, h₁⟩ := hp
    obtain ⟨D₂, h₂⟩ := hq
    refine ⟨max D₁ D₂, fun D hD => ?_⟩
    obtain ⟨H₁, hh₁, hH₁⟩ := h₁ D (le_of_max_le_left hD)
    obtain ⟨H₂, hh₂, hH₂⟩ := h₂ D (le_of_max_le_right hD)
    refine ⟨H₁ + H₂, hh₁.add hh₂, fun L _ _ x hx => ?_⟩
    rw [map_add, map_add, hH₁ L x hx, hH₂ L x hx, mul_add]
  | mul_X p v hp =>
    obtain ⟨D₁, h₁⟩ := hp
    refine ⟨D₁ + 1, fun D hD => ?_⟩
    obtain ⟨H₁, hh₁, hH₁⟩ := h₁ (D - 1) (by omega)
    refine ⟨H₁ * X (w v), ?_, fun L _ _ x hx => ?_⟩
    · have h := hh₁.mul (isHomogeneous_X k (w v))
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ D)] at h
    · rw [map_mul, map_mul, hH₁ L x hx, aeval_X, aeval_X]
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      field_simp
      ring

end w387988.w430892
