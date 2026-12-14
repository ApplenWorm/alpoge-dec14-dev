import P.M83515

noncomputable section
namespace w439130.w078010
open NumberField Module
open w351061 (ht)

namespace w361406

variable {F : Type} [Field F] [NumberField F]

theorem w706914 (S : Finset (FinitePlace F)) {y : F} (hy : y ≠ 0) :
    ∑ w ∈ S, |Real.log (w y)| ≤ 2 * Height.logHeight₁ y := by
  have key : ∀ z : F, z ≠ 0 → ∑ w ∈ S, Real.posLog (w z) ≤ Height.logHeight₁ z := by
    intro z hz
    classical
    have hfin : (Function.support fun w : FinitePlace F => Real.posLog (w z)).Finite := by
      refine (FinitePlace.hasFiniteMulSupport hz).subset ?_
      intro w hw
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      intro h1
      exact hw (by rw [h1]; simp)
    have h1 : ∑ w ∈ S, Real.posLog (w z) ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w z) := by
      rw [finsum_eq_sum_of_support_subset _ (s := S ∪ hfin.toFinset) (by
        intro w hw; simpa using Or.inr hw)]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Real.posLog_nonneg)
    have h2 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v z) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    rw [NumberField.logHeight₁_eq]
    linarith
  have e : ∑ w ∈ S, |Real.log (w y)| =
      ∑ w ∈ S, Real.posLog (w y) + ∑ w ∈ S, Real.posLog (w y⁻¹) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.abs_log_eq_posLog_add_posLog_inv, map_inv₀]
  rw [e, two_mul]
  have := key y hy
  have := key y⁻¹ (inv_ne_zero hy)
  rw [Height.logHeight₁_inv] at this
  linarith

theorem w105308 (w : FinitePlace F) {y u : F} (hy : y ≠ 0) (hu : u ≠ 0) {e : ℤ}
    (he : e ≠ 0) (h₁ : w (y * u ^ (-e)) ≤ 1) (h₂ : w (u ^ e / y) ≤ 1) :
    -Real.log (w u) ≤ |Real.log (w y)| := by
  have hy' : 0 < w y := w.pos_iff.mpr hy
  have hu' : 0 < w u := w.pos_iff.mpr hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have l₁ := Real.log_le_log (by positivity) h₁
  have l₂ := Real.log_le_log (by positivity) h₂
  rw [Real.log_one, Real.log_mul hy'.ne' (zpow_pos hu' _).ne', Real.log_zpow] at l₁
  rw [Real.log_one, Real.log_div (zpow_pos hu' _).ne' hy'.ne', Real.log_zpow] at l₂
  have w463900 : Real.log (w y) = e * Real.log (w u) := by push_cast at l₁; linarith
  have hE : (1 : ℝ) ≤ |(e : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs he
  rw [w463900, abs_mul]
  calc -Real.log (w u) ≤ |Real.log (w u)| := neg_le_abs _
    _ = 1 * |Real.log (w u)| := (one_mul _).symm
    _ ≤ |(e : ℝ)| * |Real.log (w u)| := mul_le_mul_of_nonneg_right hE (abs_nonneg _)

end w361406

open w361406 in
theorem w606321 : w361406 := by
  intro F ι _ _ _ _ K D W x J u w568087 κ₁ S hx hK
  obtain ⟨hu, -, h1, -⟩ := hK
  have hloc : ∀ w ∈ S.filter (fun w => (κ₁ w).kind = 1),
      -Real.log (w (u false)) ≤ ∑ l, |Real.log (w (x l))| := by
    intro w hw
    have hk := (Finset.mem_filter.mp hw).2
    obtain ⟨⟨-, -, w068746⟩, -, -, -, hb, -⟩ := h1 w
    obtain ⟨b₁, b₂⟩ := hb (κ₁ w).i₀
    calc -Real.log (w (u false)) ≤ |Real.log (w (x (κ₁ w).i₀))| :=
          w105308 w (hx _) (hu false).1 (w068746 hk) b₁ (by simpa [hk] using b₂)
      _ ≤ ∑ l, |Real.log (w (x l))| :=
          Finset.single_le_sum (f := fun l => |Real.log (w (x l))|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  calc -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false)))
      = ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (u false)) := by
        rw [Finset.sum_neg_distrib]
    _ ≤ ∑ w ∈ S with (κ₁ w).kind = 1, ∑ l, |Real.log (w (x l))| := Finset.sum_le_sum hloc
    _ ≤ ∑ w ∈ S, ∑ l, |Real.log (w (x l))| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = ∑ l, ∑ w ∈ S, |Real.log (w (x l))| := Finset.sum_comm
    _ ≤ ∑ l, 2 * Height.logHeight₁ (x l) :=
        Finset.sum_le_sum fun l _ => w706914 S (hx l)
    _ = 2 * finrank ℚ F * ∑ l, ht (x l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [w351061.ht]
        field_simp

end w439130.w078010
