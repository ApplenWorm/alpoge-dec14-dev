import Mathlib
import P.M33870
import P.M00242
import P.M65216
import P.M09678
import P.M32110
import P.M53670
import P.M35719
import P.M81140
import P.M67648

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma w486349 {E : Type*} [Norm E] (f : E → ℂ) (C c C' c' : ℝ) (hC : C ≤ C')
    (hc : c' ≤ c) (h0 : ∀ z, ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    ∀ z, ‖f z‖ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := by
  intro z
  have w819175 : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (h0 z))
  calc ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2) := h0 z
    _ ≤ C * Real.exp (-c' * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
          nlinarith [mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ‖z‖)])) w819175
    _ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

private lemma w153277 {ι : Type*} (f u : ι → ℂ) (B : ℝ) (hf : Summable f)
    (hu : ∀ i, ‖u i‖ ≤ B) : Summable fun i ↦ f i * u i := by
  refine Summable.of_norm_bounded ((summable_norm_iff.2 hf).mul_right B) (fun i ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)

open scoped Classical in
private lemma w785207 (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (n : ℕ) (hn : n ≠ 0) (hnorm : FractionalIdeal.absNorm M = (n : ℚ) * FractionalIdeal.absNorm Λ)
    (X F : ℂ) :
    ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * X * F) =
      X / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * F * (n : ℂ)⁻¹ := by
  have w595136 : ((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast (mt FractionalIdeal.absNorm_eq_zero_iff.1 hΛ)
  have hc0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have w579870 : ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (abs_pos.2 ?_))
    exact_mod_cast discr_ne_zero K
  have w739633 : (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.2 (pow_ne_zero _ (by norm_num))
  have hcov := mixedEmbedding.covolume_idealLattice (K := K) (Units.mk0 M hM)
  rw [Units.val_mk0, hnorm] at hcov
  rw [hcov]
  push_cast at w739633 ⊢
  field_simp

theorem w817664 (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (w155203 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) :
    v384309 (Λ : Set K) w A y =
      (-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        v384309 (v394382 (M : Set K))
          (w195822 (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ (y v)⁻¹) := by
  classical
  have w703883 : ∀ (S : Set K) (u : K → ℂ) (y' : InfinitePlace K → ℝ),
      v384309 S u A y' = ∑' a : S, u a * v821188.w290733 K A y' (mixedEmbedding K a) := by
    intro S u y'
    unfold v384309
    refine tsum_congr fun a ↦ ?_
    rw [v821188.w736189, mul_assoc]
  rw [w703883, w703883]
  set w960610 : AddSubgroup K := (Λ : Submodule (𝓞 K) K).toAddSubgroup with w927028
  set w347849 : AddSubgroup K := (M : Submodule (𝓞 K) K).toAddSubgroup with w209814
  obtain ⟨hfin, hnorm⟩ := v821188.w508260 Λ M hΛ hM w155203
  set F : ℝ := (∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ with w517647
  set κ : ℂ := (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card * (F : ℂ) with hκ
  set g := v821188.w290733 K A y with hg
  set g' := v821188.w290733 K A (fun v ↦ (y v)⁻¹) with hg'
  have hy' : ∀ v, 0 < (y v)⁻¹ := fun v ↦ inv_pos.2 (hy v)
  have hF : ∀ b, v821188.w099316 K g b = κ * g' b := fun b ↦ v821188.w992854 A y hy b
  obtain ⟨C1, c1, hc1, h1⟩ := v821188.w521926 A y hy
  obtain ⟨w171972, c2, w009678, h2⟩ := v821188.w521926 A (fun v ↦ (y v)⁻¹) hy'
  have h2' : ∀ z, ‖v821188.w099316 K g z‖ ≤ (‖κ‖ * w171972) * Real.exp (-c2 * ‖z‖ ^ 2) := by
    intro z
    rw [hF, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 z) (norm_nonneg _)
  have hc : 0 < min c1 c2 := lt_min hc1 w009678
  have hgd := w486349 g C1 c1 (max C1 (‖κ‖ * w171972)) (min c1 c2) (le_max_left _ _)
    (min_le_left _ _) h1
  have w121581 := w486349 (v821188.w099316 K g) (‖κ‖ * w171972) c2 (max C1 (‖κ‖ * w171972)) (min c1 c2)
    (le_max_right _ _) (min_le_right _ _) h2'
  have P := fun (N : FractionalIdeal (𝓞 K)⁰ K) (hN : N ≠ 0) (r : K) ↦
    v821188.w375349 N hN g (v821188.w589265 A y) _ _ hc hgd w121581 r
  let w768235 : w960610 ≃ (Λ : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  let w717726 : w347849 ≃ (M : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  have w279360 : Summable fun m : (Λ : Set K) ↦ g (mixedEmbedding K m) * w m :=
    w153277 _ _ B (by simpa using (P Λ hΛ 0).1) (fun i ↦ hw _)
  have hs : Summable fun a : w960610 ↦ w a * g (mixedEmbedding K a) := by
    have := (w768235.summable_iff).2 w279360
    refine this.congr fun a ↦ ?_
    simp only [Function.comp_apply]
    rw [mul_comm]
    rfl
  have hL : ∑' a : (Λ : Set K), w a * g (mixedEmbedding K a) =
      ∑' a : w960610, w a * g (mixedEmbedding K a) :=
    (w768235.tsum_eq (fun a : (Λ : Set K) ↦ w a * g (mixedEmbedding K a))).symm
  have w658482 : w347849 ≤ w960610 := fun x hx ↦ w155203 hx
  have hC := v821188.w301490 w960610 w347849 w658482 hfin (fun a ↦ w a * g (mixedEmbedding K a)) hs
  rw [hL, hC]
  set w511153 : ℂ := ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)
    with w955805
  have hinner : ∀ r : w960610 ⧸ w347849.addSubgroupOf w960610,
      ∑' m : w347849, w (((Quotient.out r : w960610) : K) + m) *
          g (mixedEmbedding K (((Quotient.out r : w960610) : K) + m)) =
        ∑' b : v394382 (M : Set K), w ((Quotient.out r : w960610) : K) * w511153⁻¹ *
          (v821188.w099316 K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : w960610) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r
    have hr : ((Quotient.out r : w960610) : K) ∈ Λ := (Quotient.out r).2
    calc _ = ∑' m : w347849, w ((Quotient.out r : w960610) : K) *
            g (mixedEmbedding K (((Quotient.out r : w960610) : K) + m)) :=
          tsum_congr fun m ↦ by rw [hper _ hr _ m.2]
      _ = w ((Quotient.out r : w960610) : K) *
            ∑' m : (M : Set K), g (mixedEmbedding K (((Quotient.out r : w960610) : K) + m)) := by
          rw [tsum_mul_left]
          congr 1
      _ = _ := by
          rw [(P M hM _).2.2, ← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun b ↦ by ring
  refine (finsum_congr hinner).trans ?_
  let _ : Fintype (w960610 ⧸ w347849.addSubgroupOf w960610) := Fintype.ofFinite _
  have w718680 : ∀ r ∈ (Finset.univ : Finset (w960610 ⧸ w347849.addSubgroupOf w960610)),
      Summable fun b : v394382 (M : Set K) ↦ w ((Quotient.out r : w960610) : K) * w511153⁻¹ *
          (v821188.w099316 K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : w960610) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r _
    refine (w153277 (fun b : v394382 (M : Set K) ↦ v821188.w099316 K g (mixedEmbedding K b))
      (fun b : v394382 (M : Set K) ↦ exp (((2 * Real.pi *
        ((Algebra.trace ℚ K (((Quotient.out r : w960610) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) 1
      (P M hM 0).2.1 (fun b ↦ (Complex.norm_exp_ofReal_mul_I _).le)).mul_left _
  rw [finsum_eq_sum_of_fintype, ← Summable.tsum_finsetSum w718680]
  have key : w511153⁻¹ * κ = (-I) ^ A.card /
      (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * (F : ℂ) *
      ((Nat.card (w960610 ⧸ w347849.addSubgroupOf w960610) : ℕ) : ℂ)⁻¹ := by
    rw [w955805, hκ]
    exact w785207 Λ M hΛ hM _ Nat.card_pos.ne' hnorm _ _
  have hE : ∀ t : ℚ, exp (2 * Real.pi * I * (t : ℂ)) = exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I) := by
    intro t
    congr 1
    push_cast
    ring
  rw [← tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  unfold w195822
  rw [finsum_eq_sum_of_fintype]
  simp only [hF, hE, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  linear_combination (w ((Quotient.out r : w960610) : K) * g' (mixedEmbedding K b) *
    exp (((2 * Real.pi * ((Algebra.trace ℚ K (((Quotient.out r : w960610) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) *
      I)) * key

end w838313

end v648205
