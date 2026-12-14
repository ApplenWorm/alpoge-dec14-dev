module
public import P.M89142

@[expose] public section

noncomputable section
namespace w387988.w430892.w816072
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ}

theorem w208621 (b b' : Fin (r + 1)) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ∃ H : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k,
      ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L), x b ≠ 0 → y b' ≠ 0 →
        aeval (Sum.elim x y) H =
          (x b * y b') ^ D * aeval (Sum.elim ((x b)⁻¹ • x) ((y b')⁻¹ • y)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun D _ => ⟨C a * (X (Sum.inl b) * X (Sum.inr b')) ^ D, fun L _ _ x y _ _ => ?_⟩⟩
    simp only [map_mul, map_pow, aeval_C, aeval_X, Sum.elim_inl, Sum.elim_inr]
    ring
  | add p q hp hq =>
    obtain ⟨D₁, h₁⟩ := hp
    obtain ⟨D₂, h₂⟩ := hq
    refine ⟨max D₁ D₂, fun D hD => ?_⟩
    obtain ⟨H₁, hH₁⟩ := h₁ D (le_of_max_le_left hD)
    obtain ⟨H₂, hH₂⟩ := h₂ D (le_of_max_le_right hD)
    refine ⟨H₁ + H₂, fun L _ _ x y hx hy => ?_⟩
    rw [map_add, map_add, hH₁ L x y hx hy, hH₂ L x y hx hy, mul_add]
  | mul_X p v hp =>
    obtain ⟨D₀, h⟩ := hp
    refine ⟨D₀ + 1, fun D hD => ?_⟩
    obtain ⟨H, hH⟩ := h (D - 1) (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hH
    cases v with
    | inl i =>
      refine ⟨H * X (Sum.inl i) * X (Sum.inr b'), fun L _ _ x y hx hy => ?_⟩
      simp only [map_mul, hH L x y hx hy, aeval_X, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    | inr i =>
      refine ⟨H * X (Sum.inr i) * X (Sum.inl b), fun L _ _ x y hx hy => ?_⟩
      simp only [map_mul, hH L x y hx hy, aeval_X, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring

end w387988.w430892.w816072
