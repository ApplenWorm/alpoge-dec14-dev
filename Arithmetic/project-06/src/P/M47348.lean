module

public import P.M52557
public import P.M90692
public import P.M66847
public import P.M92674

@[expose] public section

namespace w461327.E
open w387988 hiding w708722 w778826 w205162 w603106 w687274 w693188 w070543 w177813 w025190
  w520912 w189312 w274780 w378477 w806003 w793129 w335448 w121813 w699184

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : v167553 p → w892617 p → ℍ → ℂ} {ψ : v167553 p}

theorem v167553.w231743.v276258 (hψ : ψ.w231743 t) (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p) * ψ).w231743 t := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  exact hψ.left (h ▸ one_ne_zero)

private lemma w778826.w107295 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t)
    (g : SL(2, ℤ)) : w520912 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ = w520912 c ψ m₀ := by
  unfold w520912
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using h

private lemma w699556 (c : w708722 p) (ψ : v167553 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    w177813 c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-w070543 0 c ψ m₀) * w025190 c ψ m₀ τ₁ τ₂ *
      Complex.exp (-w693188 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (w693188 0 c ψ τ₁)
  rw [w177813, w025190, Complex.exp_add, Complex.exp_neg]
  field_simp

theorem w778826.w981659 (H : w778826 t N₀ m₀ c F) (hψ : ψ.w231743 t) (τ₁ τ₂ : ℍ) :
    w189312 c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ w274780 c ψ m₀ N₀ *
      (w025190 c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (12 * w220534 0 c ψ none) * w200429 1 c ψ N₀ τ₂) *
        ((p : ℂ) ^ (12 * ext 0 ψ N₀ none) * w659994 (ext 0 ψ N₀) τ₁) / (w949631 τ₁ - w949631 τ₂) ^ w520912 c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ c ψ 0 0) := by
  have hU := H.w281331 hψ τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hE := zpow_ne_zero (c ψ 0 0) (div_ne_zero (ModularForm.discriminant_ne_zero τ₁) (pow_ne_zero p hT))
  have he := Complex.exp_ne_zero (w693188 0 c ψ τ₁)
  have w777271 : Complex.exp (24 * w693188 0 c ψ τ₁) = Complex.exp (w693188 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hA : qParam p τ₁ ^ w070543 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [w189312, w699556, w274780, zpow_sub₀ hT, mul_comm (24 : ℤ), _root_.zpow_mul, zpow_ofNat,
    _root_.zpow_neg, Complex.exp_neg, w200429, w364173, ← (div_eq_iff hE).2 hU, w777271]
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ c ψ 0 0 = E at hE ⊢
  generalize (w949631 τ₁ - w949631 τ₂) ^ w520912 c ψ m₀ = J
  generalize qParam p τ₁ ^ w070543 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  field_simp

theorem w778826.w630554 (H : w778826 t N₀ m₀ c F) (_ht : t ≠ 0)
    (hψ : ψ.w231743 t) (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      w189312 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) =
        qParam p τ₁ ^ (w274780 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          w274780 c ψ m₀ N₀) * w189312 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.w221797 hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).w231743 t := hψ.v276258 g
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have h0 : c (g.1.map ((↑) : ℤ → ZMod p) * ψ) 0 0 = c ψ 0 0 := by
    simpa using (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 0 0
  rw [H.w981659 hψ', H.w981659 hψ, h0, hY τ₁ hτ₁,
    H.w701426 hψ g τ₂, w068013 (g := g.1.map ((↑) : ℤ → ZMod p)) (by simp [w461327.H.w019863]), w340991, H.w107295 hψ g, ← mul_assoc (qParam p τ₁ ^ (_ : ℤ)),
    ← zpow_add₀ hT, sub_add_cancel]

end w461327.E
