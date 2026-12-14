module
public import P.M40869
public import P.M01697
public import P.M66847
public import P.M92674

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : w892617 p → w892617 p → ℍ → ℂ} {ψ : w892617 p}

private lemma w052373 (g : SL(2, ℤ)) (ψ : w892617 p) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = ψ.det := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  rw [Matrix.det_mul, h, one_mul]

private lemma w778826.w107295 (H : w778826 t N₀ m₀ c F) (hψ : ψ.det = t)
    (g : SL(2, ℤ)) : w520912 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ = w520912 c ψ m₀ := by
  unfold w520912
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using h

private lemma w699556 (c : w708722 p) (ψ : w892617 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    w177813 c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-w070543 0 c ψ m₀) * w025190 c ψ m₀ τ₁ τ₂ *
      Complex.exp (-w693188 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (w693188 0 c ψ τ₁)
  rw [w177813, w025190, Complex.exp_add, Complex.exp_neg]
  field_simp

private lemma w778826.w981659 (H : w778826 t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) :
    w189312 c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ w274780 c ψ m₀ N₀ *
      (w025190 c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * w510283 1 ψ τ₂ /
        ModularForm.discriminant τ₂) ^ N₀ / (ModularForm.discriminant τ₁ ^ 2) ^ N₀ /
        (w949631 τ₁ - w949631 τ₂) ^ w520912 c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀)) := by
  have hU := H.w281331 ht hψ 0 τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hΔ₁ := ModularForm.discriminant_ne_zero τ₁
  have w214667 := ModularForm.discriminant_ne_zero τ₂
  have hE : (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 :=
    zpow_ne_zero _ (div_ne_zero hΔ₁ (pow_ne_zero _ hT))
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) = E at hU hE ⊢
  have he := Complex.exp_ne_zero (w693188 0 c ψ τ₁)
  have hP : (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) =
      ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0)) ^ N₀ := by
    split_ifs <;> simp [pow_mul]
  have w777271 : Complex.exp (24 * w693188 0 c ψ τ₁) = Complex.exp (w693188 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hM : qParam p τ₁ ^ w274780 c ψ m₀ N₀ =
      qParam p τ₁ ^ (N₀ * (w277434 ψ + p)) / (qParam p τ₁ ^ w070543 0 c ψ m₀) ^ 24 := by
    have hn : (N₀ : ℤ) * ((w277434 ψ : ℤ) + p) = ((N₀ * (w277434 ψ + p) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [w274780, zpow_sub₀ hT, hn, zpow_natCast,
      show (24 : ℤ) * w070543 0 c ψ m₀ = w070543 0 c ψ m₀ * ((24 : ℕ) : ℤ) by
        push_cast
        ring,
      _root_.zpow_mul, zpow_natCast]
  have hn : qParam p τ₁ ^ (N₀ * (w277434 ψ + p)) =
      (w510283 0 ψ τ₁ * ModularForm.discriminant τ₁) ^ N₀ * E /
        Complex.exp (w693188 0 c ψ τ₁) ^ 24 := by
    rw [← hU, w777271]
    field_simp
  have hA : qParam p τ₁ ^ w070543 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [w189312, w699556, hP, hM, hn, _root_.zpow_neg, Complex.exp_neg]
  generalize (w949631 τ₁ - w949631 τ₂) ^ w520912 c ψ m₀ = J
  generalize qParam p τ₁ ^ w070543 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  have key : ModularForm.discriminant τ₁ ^ (N₀ * 2) * (ModularForm.discriminant τ₁)⁻¹ ^ N₀ =
      ModularForm.discriminant τ₁ ^ N₀ := by
    rw [pow_mul', ← mul_pow, sq, mul_assoc, mul_inv_cancel₀ hΔ₁, mul_one]
  field_simp
  linear_combination ((p : ℂ) ^ ((if ψ 1 0 = 0 then 12 else 0) * N₀) * w025190 c ψ m₀ τ₁ τ₂ ^ 24 *
    w510283 0 ψ τ₁ ^ N₀ * w510283 1 ψ τ₂ ^ N₀ * (ModularForm.discriminant τ₂)⁻¹ ^ N₀ * K) * key

theorem w778826.w630554 (H : w778826 t N₀ m₀ c F) (ht : t ≠ 0)
    (hψ : ψ.det = t) (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      w189312 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) =
        qParam p τ₁ ^ (w274780 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          w274780 c ψ m₀ N₀) * w189312 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.w221797 hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := (w052373 g ψ).trans hψ
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have h0 : c (g.1.map ((↑) : ℤ → ZMod p) * ψ) 0 0 = c ψ 0 0 := by
    simpa using (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 0 0
  rw [H.w981659 ht hψ', H.w981659 ht hψ, h0, hY τ₁ hτ₁,
    w341932 (hψ ▸ ht) g τ₂, w340991, H.w107295 hψ g, ← mul_assoc,
    ← zpow_add₀ hT, sub_add_cancel]

end w387988
