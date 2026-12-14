module
public import P.M35896

@[expose] public section

noncomputable section
namespace w439130.w979832.w483981

open Classical in
private theorem w972112 {β : Type*} (T : Finset β) (P : β → β → Prop) (u : β → ℝ)
    (hu : ∀ x, 0 ≤ u x) (K : ℝ) (h : ∀ x ∈ T, ((T.filter (P x)).card : ℝ) ≤ K) :
    ∑ x ∈ T, ∑ y ∈ T, (if P x y then u x else 0) ≤ K * ∑ x ∈ T, u x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h x hx) (hu x)

private theorem w268973 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) :
    ∑ x ∈ w141157 d n ×ˢ w141157 d n, ‖a x.1‖ ^ 2 * ‖a x.2‖ ^ 2 = w271733 d n a ^ 2 := by
  rw [Finset.sum_product, w271733, sq (∑ x ∈ w141157 d n, ‖a x‖ ^ 2), Finset.sum_mul_sum]

open Classical in
private theorem w718881 (d n : ℕ) (Q : (Fin d → ℤ) × (Fin d → ℤ) → Prop) :
    {w398963 : (Fin d → ℤ) × (Fin d → ℤ) | w398963.1 ∈ w141157 d n ∧ w398963.2 ∈ w141157 d n ∧ Q w398963}.ncard =
      ((w141157 d n ×ˢ w141157 d n).filter Q).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w398963
  simp [Finset.mem_product, and_assoc]

open Classical in
private theorem w763923 (d n : ℕ)
    (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (a : (Fin d → ℤ) → ℂ) :
    w876987 d n R a = ∑ x ∈ w141157 d n ×ˢ w141157 d n, ∑ y ∈ w141157 d n ×ˢ w141157 d n,
      (if R x.1 x.2 y.1 y.2 then ‖a x.1‖ * ‖a x.2‖ * ‖a y.1‖ * ‖a y.2‖ else 0) := by
  simp only [w876987, Finset.sum_product]

theorem w847524 : v516805 := by
  classical
  intro d n R K a h₁ h₂
  set T := w141157 d n ×ˢ w141157 d n
  set u : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun x => ‖a x.1‖ ^ 2 * ‖a x.2‖ ^ 2
  have hu : ∀ x, 0 ≤ u x := fun x => by positivity
  have hsum : ∑ x ∈ T, u x = w271733 d n a ^ 2 := w268973 d n a
  have w623877 : ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u x else 0) ≤ K * w271733 d n a ^ 2 := by
    rw [← hsum]
    refine w972112 T (fun x y => R x.1 x.2 y.1 y.2) u hu K fun x hx => ?_
    rw [Finset.mem_product] at hx
    have hx' := h₁ x.1 hx.1 x.2 hx.2
    simpa only [w718881] using hx'
  have w522194 : ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u y else 0) ≤ K * w271733 d n a ^ 2 := by
    rw [Finset.sum_comm, ← hsum]
    refine w972112 T (fun y x => R x.1 x.2 y.1 y.2) u hu K fun y hy => ?_
    rw [Finset.mem_product] at hy
    have hy' := h₂ y.1 hy.1 y.2 hy.2
    simpa only [w718881] using hy'
  rw [w763923]
  calc ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then ‖a x.1‖ * ‖a x.2‖ * ‖a y.1‖ * ‖a y.2‖ else 0)
      ≤ ∑ x ∈ T, ∑ y ∈ T, (2⁻¹ * (if R x.1 x.2 y.1 y.2 then u x else 0) +
          2⁻¹ * (if R x.1 x.2 y.1 y.2 then u y else 0)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · nlinarith [two_mul_le_add_sq (‖a x.1‖ * ‖a x.2‖) (‖a y.1‖ * ‖a y.2‖)]
        · simp
    _ = 2⁻¹ * (∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u x else 0)) +
          2⁻¹ * (∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u y else 0)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2⁻¹ * (K * w271733 d n a ^ 2) + 2⁻¹ * (K * w271733 d n a ^ 2) := by gcongr
    _ = K * w271733 d n a ^ 2 := by ring

end w439130.w979832.w483981
