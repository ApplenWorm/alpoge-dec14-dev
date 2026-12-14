import P.M40020

noncomputable section

open Set Topology

namespace w439130.w705092.Order
open w772194 (v506607 w142498)

variable {E : Type}

private def w697397 (Δ : MvPolynomial (Fin 1) ℂ) (F : Finset ℂ) : MvPolynomial (Fin 1) ℂ :=
  Δ * ∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b)

private def w430940 (C : w166840 E 1) (F : Finset ℂ) : w166840 E 1 :=
  ⟨{x ∈ C.Ω | C.p x 0 ∉ (F : Set ℂ)}, C.p, w697397 C.Δ F⟩

private theorem w301563 (Δ : MvPolynomial (Fin 1) ℂ) (F : Finset ℂ) (s : v506607 1) :
    MvPolynomial.eval s (w697397 Δ F) = MvPolynomial.eval s Δ * ∏ b ∈ F, (s 0 - b) := by
  simp [w697397, map_prod]

private theorem w599394 {Δ : MvPolynomial (Fin 1) ℂ} {F : Finset ℂ} {s : v506607 1} :
    MvPolynomial.eval s (w697397 Δ F) ≠ 0 ↔ MvPolynomial.eval s Δ ≠ 0 ∧ s 0 ∉ (F : Set ℂ) := by
  rw [w301563, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp [sub_eq_zero]

private theorem w612376 (b : ℂ) :
    (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => b + 1) h
  simp at this

private theorem w888481 (b : ℂ) :
    1 ≤ (MvPolynomial.X 0 - MvPolynomial.C b : MvPolynomial (Fin 1) ℂ).totalDegree := by
  by_contra h
  have h0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp (not_le.mp h))
  have h1 := congrArg (MvPolynomial.eval fun _ => b) h0
  have h2 := congrArg (MvPolynomial.eval fun _ => b + 1) h0
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self] at h1 h2
  rw [← h1] at h2
  simp at h2

private theorem w746011 (F : Finset ℂ) :
    F.card ≤ (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ).totalDegree ∧
      (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ) ≠ 0 := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert b F hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb,
      MvPolynomial.totalDegree_mul_of_isDomain (w612376 b) ih.2]
    exact ⟨by have := w888481 b; omega, mul_ne_zero (w612376 b) ih.2⟩

private def w960769 (C : w166840 E 1) (F : Finset ℂ) [TopologicalSpace E] :
    (w430940 C F).Ω ≃ₜ (C.Ω.domRestrict C.p ⁻¹' {ξ : v506607 1 | ξ 0 ∉ (F : Set ℂ)}) where
  toFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  invFun y := ⟨y.1.1, y.1.2, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem w619052 (C : w166840 E 1) (F : Finset ℂ) {s : v506607 1} (hs : s 0 ∉ (F : Set ℂ)) :
    (w430940 C F).v288850 s = C.v288850 s := by
  ext x
  simp only [w166840.v288850, w430940, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, -⟩, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨hx, hs⟩, rfl⟩

private theorem w233586 (C : w166840 E 1) (F : Finset ℂ) (φ : E → ℝ) (δ : ℝ) :
    (w430940 C F).w580764 φ δ ↔ C.w580764 φ δ := by
  constructor
  · rintro ⟨a, c, h⟩
    let v : v506607 1 → ℝ := fun s => |∑ᶠ x ∈ C.v288850 s, φ x -
      (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + w142498 s)|
    have w573381 : 0 ≤ ∑ b ∈ F, v fun _ => b := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨a, |c| + ∑ b ∈ F, v fun _ => b, fun s hs hsa => ?_⟩
    by_cases hsF : s 0 ∈ (F : Set ℂ)
    · have hs' : s = fun _ => s 0 := funext fun i => by rw [Subsingleton.elim i 0]
      have : v s ≤ ∑ b ∈ F, v fun _ => b := by
        rw [hs']
        exact Finset.single_le_sum (f := fun b => v fun _ => b) (fun _ _ => abs_nonneg _) hsF
      have hc := abs_nonneg c
      exact (le_add_of_nonneg_left hc).trans' this
    · have := h s (w599394.mpr ⟨hs, hsF⟩) hsa
      rw [w619052 C F hsF] at this
      linarith [le_abs_self c]
  · rintro ⟨a, c, h⟩
    refine ⟨a, c, fun s hs hsa => ?_⟩
    obtain ⟨hs1, w344415⟩ := w599394.mp hs
    rw [w619052 C F w344415]
    exact h s hs1 hsa

variable [TopologicalSpace E]

private theorem w613489 {C : w166840 E 1} (hC : C.w169128) (F : Finset ℂ) :
    (w430940 C F).w169128 := by
  obtain ⟨hΔ, w000881, hcov, hfin⟩ := hC
  refine ⟨mul_ne_zero hΔ (w746011 F).2, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hxF⟩
    exact w599394.mpr ⟨w000881 x hx, hxF⟩
  · intro ξ hξ
    obtain ⟨h1, h2⟩ := w599394.mp hξ
    have hW : IsOpen {ξ : v506607 1 | ξ 0 ∉ (F : Set ℂ)} :=
      (F.finite_toSet.isClosed.preimage (continuous_apply (0 : Fin 1) :
        Continuous fun ξ : v506607 1 => ξ 0)).isOpen_compl
    exact ((((hcov ξ h1).restrictPreimage _ h2).subtypeVal_comp _ hW).comp_homeomorph
      (w960769 C F)).to_isEvenlyCovered_preimage
  · intro ξ
    exact (hfin ξ).subset fun x hx => ⟨hx.1.1, hx.2⟩

private theorem w863536 (t b : ℂ) : ‖t - b‖ ≤ (1 + ‖b‖) * (1 + ‖t‖ ^ 2) := by
  have h1 := norm_sub_le t b
  have h2 : ‖t‖ ≤ 1 + ‖t‖ ^ 2 := by nlinarith [sq_nonneg (‖t‖ - 1), norm_nonneg t]
  nlinarith [norm_nonneg b, norm_nonneg t, sq_nonneg ‖t‖]

private theorem w489326 {C : w166840 E 1} (hΔ : C.Δ ≠ 0) (F : Finset ℂ) {f : E → ℂ}
    (hf : C.w418478 f) : (w430940 C F).w418478 f := by
  obtain ⟨w499379, a, K, hK⟩ := hf
  refine ⟨fun O σ hσ => w499379 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨(hσ.2.2 ξ hξ).1.1, (hσ.2.2 ξ hξ).2⟩⟩, a,
    K * (∏ b ∈ F, (1 + ‖b‖)) ^ a, fun x hx => ?_⟩
  have hN : w142498 (C.p x) = ‖C.p x 0‖ ^ 2 := by simp [w142498]
  have hP : 0 ≤ ∏ b ∈ F, (1 + ‖b‖) := Finset.prod_nonneg fun b _ => by positivity
  have w728137 : ∏ b ∈ F, ‖C.p x 0 - b‖ ≤ (∏ b ∈ F, (1 + ‖b‖)) * (1 + w142498 (C.p x)) ^ F.card := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) fun b _ => hN ▸ w863536 _ _
  have w795580 : a * (C.Δ.totalDegree + 1) + a * F.card ≤ a * ((w430940 C F).Δ.totalDegree + 1) := by
    have : (w430940 C F).Δ.totalDegree = C.Δ.totalDegree +
        (∏ b ∈ F, (MvPolynomial.X 0 - MvPolynomial.C b) : MvPolynomial (Fin 1) ℂ).totalDegree :=
      MvPolynomial.totalDegree_mul_of_isDomain hΔ (w746011 F).2
    rw [← mul_add, this]
    exact Nat.mul_le_mul_left a (by have := (w746011 F).1; omega)
  have h1 := hK x hx.1
  have hpos : 0 < 1 + w142498 (C.p x) := by rw [hN]; positivity
  have hK0 : 0 ≤ K := by
    have := (mul_nonneg (pow_nonneg (norm_nonneg _) a) (norm_nonneg (f x))).trans h1
    exact nonneg_of_mul_nonneg_left this (pow_pos hpos _)
  calc ‖MvPolynomial.eval ((w430940 C F).p x) (w430940 C F).Δ‖ ^ a * ‖f x‖
      = (‖MvPolynomial.eval (C.p x) C.Δ‖ ^ a * ‖f x‖) * (∏ b ∈ F, ‖C.p x 0 - b‖) ^ a := by
        change ‖MvPolynomial.eval (C.p x) (w697397 C.Δ F)‖ ^ a * ‖f x‖ = _
        rw [w301563, norm_mul, norm_prod, mul_pow]
        ring
    _ ≤ (K * (1 + w142498 (C.p x)) ^ (a * (C.Δ.totalDegree + 1))) *
          ((∏ b ∈ F, (1 + ‖b‖)) * (1 + w142498 (C.p x)) ^ F.card) ^ a :=
        mul_le_mul h1 (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _) w728137 a)
          (pow_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) a) (mul_nonneg hK0 (pow_nonneg hpos.le _))
    _ = K * (∏ b ∈ F, (1 + ‖b‖)) ^ a * (1 + w142498 (C.p x)) ^ (a * (C.Δ.totalDegree + 1) + a * F.card) := by
        rw [mul_pow, ← pow_mul, pow_add]
        ring
    _ ≤ K * (∏ b ∈ F, (1 + ‖b‖)) ^ a * (1 + w142498 (C.p x)) ^ (a * ((w430940 C F).Δ.totalDegree + 1)) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
          (le_add_of_nonneg_right (by rw [hN]; positivity)) w795580) (mul_nonneg hK0 (pow_nonneg hP a))

private theorem w675337 {C : w166840 E 1} (hΔ : C.Δ ≠ 0) (F : Finset ℂ) {φ : E → ℝ}
    (hφ : C.w021741 φ) : (w430940 C F).w021741 φ :=
  Submodule.span_mono (fun _ hB => by
    obtain ⟨r, W, hW, hpos⟩ := hB
    exact ⟨r, W, fun i => w489326 hΔ F (hW i), fun x hx => hpos x hx.1⟩) hφ

theorem w384804 : w833459 := by
  intro _ X _ C B hC hB
  obtain ⟨F, rfl⟩ := hB.exists_finset_coe
  exact ⟨w697397 C.Δ F, w613489 hC F, fun f hf => w489326 hC.1 F hf,
    fun φ hφ => ⟨w675337 hC.1 F hφ, congrArg sSup (Set.ext fun δ => w233586 C F φ δ)⟩⟩

end w439130.w705092.Order
