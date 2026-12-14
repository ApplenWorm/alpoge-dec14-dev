module
public import P.M21756
public import P.M68474
public import P.M75388
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

private theorem w980331 {m : w574215 g → ℤ} (hm : w249429 m) (p : w574215 g) :
    |m p| ≤ w474517 m := by
  have hdiag : ∀ j, 0 ≤ m (w897838 j) := fun j => by
    have h := hm (w897838 j)
    change 2 * |m (w897838 j)| ≤ m (w897838 j) + m (w897838 j) at h
    linarith [abs_nonneg (m (w897838 j)), le_abs_self (m (w897838 j))]
  have hle : ∀ j, m (w897838 j) ≤ w474517 m := fun j =>
    Finset.single_le_sum (f := fun k => m (w897838 k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem w761399 (D B : ℕ) :
    {q : {q : ℕ × (w574215 g → ℤ) | w249429 q.2} |
      q.1.1 ≤ D ∧ w474517 q.1.2 ≤ B}.Finite := by
  have hfin : (Set.Iic D ×ˢ Set.pi Set.univ fun _ : w574215 g => Set.Icc (-(B : ℤ)) B).Finite :=
    (Set.finite_Iic D).prod (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨⟨d, m⟩, hm⟩ ⟨hd, hB⟩
  exact ⟨hd, fun p _ => abs_le.mp ((w980331 hm p).trans hB)⟩

private theorem w354371 (m m' : w574215 g → ℤ) :
    w474517 (m + m') = w474517 m + w474517 m' := by
  simp [w474517, Finset.sum_add_distrib]

private theorem w744768 (M d d' : ℕ) (m m' : w574215 g → ℤ) (x : w594081 g → ℂ) :
    w410844 M (d + d') (m + m') x = w410844 M d m x * w410844 M d' m' x := by
  simp only [w410844, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem w387878 {M : ℕ} (hM : 0 < M) {F G : w034115 g} (hF : w395818 ⊤ M F)
    (hG : w395818 ⊤ M G) {B : ℤ} (h : ∀ d m, w474517 m < B → w852991 M d m F = 0) :
    ∀ d m, w474517 m < B → w852991 M d m (F * G) = 0 := by
  intro d₀ m₀ hm₀
  obtain ⟨J, w903079, w359042, w309507, -, w430291, w678751, w391614⟩ := hG
  let S : Set (ℕ × (w574215 g → ℤ)) := {q | w249429 q.2}
  have hfin : ∀ D B : ℕ, {i : S × J | i.1.1.1 + w903079 i.2 ≤ D ∧ w474517 (i.1.1.2 + w359042 i.2) ≤ B}.Finite := by
    intro D B
    refine ((w761399 D B).prod (w678751 D B)).subset ?_
    rintro ⟨q, j⟩ ⟨hd, hB⟩
    have h1 := w177965 q.2
    have h2 := w177965 (w430291 j)
    rw [w354371] at hB
    exact ⟨⟨by omega, by linarith⟩, by omega, by linarith⟩
  have hsum : ∀ x : w144373 g,
      HasSum (fun i : S × J => w852991 M i.1.1.1 i.1.1.2 F * w309507 i.2 *
        w410844 M (i.1.1.1 + w903079 i.2) (i.1.1.2 + w359042 i.2) x.1) ((F * G).1 x) ∧
      Summable fun i : S × J => ‖w852991 M i.1.1.1 i.1.1.2 F * w309507 i.2 *
        w410844 M (i.1.1.1 + w903079 i.2) (i.1.1.2 + w359042 i.2) x.1‖ := by
    intro x
    obtain ⟨w644548, hFn⟩ := hF.w495841 hM x
    obtain ⟨w860779, w875819⟩ := w391614 x
    have hsupp : Function.support
        (fun q : ℕ × (w574215 g → ℤ) => w852991 M q.1 q.2 F * w410844 M q.1 q.2 x.1) ⊆ S := by
      intro q hq
      by_contra w569101
      refine hq ?_
      change w852991 M q.1 q.2 F * w410844 M q.1 q.2 x.1 = 0
      rw [hF.w601093 hM q.1 w569101, zero_mul]
    let w461042 : S → ℂ := fun q => w852991 M q.1.1 q.1.2 F * w410844 M q.1.1 q.1.2 x.1
    let w139606 : J → ℂ := fun j => w309507 j * w410844 M (w903079 j) (w359042 j) x.1
    have w958934 : HasSum w461042 (F.1 x) := (hasSum_subtype_iff_of_support_subset hsupp).mpr w644548
    have w621323 : Summable fun q => ‖w461042 q‖ := hFn.subtype S
    have w220495 : ∀ i : S × J, w852991 M i.1.1.1 i.1.1.2 F * w309507 i.2 *
        w410844 M (i.1.1.1 + w903079 i.2) (i.1.1.2 + w359042 i.2) x.1 =
        w852991 M i.1.1.1 i.1.1.2 F * w410844 M i.1.1.1 i.1.1.2 x.1 *
          (w309507 i.2 * w410844 M (w903079 i.2) (w359042 i.2) x.1) := by
      intro i
      rw [w744768]
      ring
    have hmul : HasSum (fun i : S × J => w852991 M i.1.1.1 i.1.1.2 F * w410844 M i.1.1.1 i.1.1.2 x.1 *
        (w309507 i.2 * w410844 M (w903079 i.2) (w359042 i.2) x.1)) (F.1 x * G.1 x) :=
      HasSum.mul (f := w461042) (g := w139606) w958934 w860779 (summable_mul_of_summable_norm (f := w461042) (g := w139606) w621323 w875819)
    have hnorm : Summable fun i : S × J => ‖w852991 M i.1.1.1 i.1.1.2 F * w410844 M i.1.1.1 i.1.1.2 x.1 *
        (w309507 i.2 * w410844 M (w903079 i.2) (w359042 i.2) x.1)‖ := Summable.mul_norm (f := w461042) (g := w139606) w621323 w875819
    have w573381 : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [w220495, w573381]
    exact ⟨hmul, hnorm⟩
  rw [w445112 (I := S × J) hM (fun i => (i.1.2 : w249429 i.1.1.2).add (w430291 i.2))
    hfin hsum d₀ m₀]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  split_ifs with hi
  · obtain ⟨-, hm⟩ := hi
    have h2 := w177965 (w430291 i.2)
    have w592256 := w354371 i.1.1.2 (w359042 i.2)
    rw [hm] at w592256
    rw [h _ _ (by linarith), zero_mul]
  · rfl

theorem w199160 {M : ℕ} (hM : 0 < M) {F : w034115 g} {d : ℕ}
    (hF : w395818 ⊤ M F) (hd : w912376 d F) {d' : ℕ} (h : d' ≠ d) (m : w574215 g → ℤ) :
    w852991 M d' m F = 0 := by
  obtain ⟨f, hf⟩ := hd
  set c : ℂ := ((d : ℂ) - d') * I with w215133
  have w167635 : ∀ v : ℝ × (w574215 g → ℝ), w321496 M d' m F v =
      exp (c * v.1) * (f (w144437 (w544374 ((0 : ℝ), v.2))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (v.2 p + w733444 g p * I) / (M : ℂ) ^ 2))) := by
    intro v
    have hx := hf ⟨_, w518813 v⟩
    have w855606 : w999892.v973109 F (w544374 v) = F.1 ⟨w544374 v, w518813 v⟩ :=
      w999892.w748008 F ⟨_, w518813 v⟩
    have w354342 : exp (c * v.1) = exp (v.1 * I) ^ d * exp (-(d' * v.1 * I)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, w215133]
      congr 1
      ring
    rw [w321496, w855606, hx, w354342]
    have hb : w144437 (w544374 v) = w144437 (w544374 ((0 : ℝ), v.2)) := rfl
    change exp (v.1 * I) ^ d * f (w144437 (w544374 v)) * _ * _ = _
    rw [hb]
    ring
  have hθ : ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), exp (c * θ) = 0 := by
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne h.symm)) I_ne_zero
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_exp_mul_complex hc]
    have h1 : exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I ((d : ℤ) - d'), w215133]
      congr 1
      push_cast
      ring
    rw [h1]
    simp
  simp only [w852991, LinearMap.coe_mk, AddHom.coe_mk]
  refine mul_eq_zero_of_right _ ?_
  simp_rw [w167635]
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.integral_prod_mul (fun θ : ℝ => exp (c * θ)) (fun X : w574215 g → ℝ =>
      f (w144437 (w544374 ((0 : ℝ), X))) *
        exp (-(2 * Real.pi * I * ∑ p, (m p : ℂ) * (X p + w733444 g p * I) / (M : ℂ) ^ 2))), hθ, zero_mul]

end w439130.w611278
