module
public import P.M72557

@[expose] public section

noncomputable section
namespace w439130.v875870.w753611
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w052580 w667230

variable {F : Type} [Field F] [NumberField F]

open Classical in
def w707301 {ι : Type} (κ : ι → F) (φ : F) (c : w877358 F → ι) (T : Finset (w877358 F)) (h : T → F) (R : ℕ+)
    (w : w877358 F) : ℝ :=
  -Real.log (w.norm (κ (c w) / φ * if hw : w ∈ T then h ⟨w, hw⟩ else 1)) - (if w ∈ T then w.w370835 else 0) -
    Real.log (w.bound R)

theorem w813755 (hPL : w110534) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F) (hφ : φ ≠ 0)
    (c : w877358 F → ι) (T : Finset (w877358 F)) (h : T → F) (hh : ∀ w, h w ≠ 0) (R : ℕ+) :
    (w707301 κ φ c T h R).support.Finite ∧ ∑ᶠ w, w707301 κ φ c T h R w =
      (∑ᶠ w : w877358 F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.w370835) -
        2 * finrank ℚ F * Real.log (R : ℕ) := by
  classical
  obtain ⟨hm, hb, hp, hN, -⟩ := hPL F
  have hpos : ∀ (w : w877358 F) (x : F), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  set A : w877358 F → ℝ := fun w => Real.log (w.norm (κ (c w))) with hA
  set B : w877358 F → ℝ := fun w => Real.log (w.norm φ) with hB
  set C : w877358 F → ℝ :=
    fun w => if hw : w ∈ T then Real.log (w.norm (h ⟨w, hw⟩)) + w.w370835 else 0 with hC
  set D : w877358 F → ℝ := fun w => Real.log (w.bound R) with hD
  have w167635 : ∀ w, w707301 κ φ c T h R w = -A w + B w - C w - D w := by
    intro w
    have hk := hpos w _ (hκ (c w))
    have hf := hpos w _ hφ
    have hmul : ∀ x y : F, w.norm (x * y) = w.norm x * w.norm y := fun x y => (hm w x y).1
    have hinv : ∀ x : F, w.norm x⁻¹ = (w.norm x)⁻¹ := fun x => (hm w x x).2.1
    by_cases hw : w ∈ T
    · have hx := hpos w _ (hh ⟨w, hw⟩)
      simp only [w707301, hA, hB, hC, hD, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv,
        hinv]
      rw [Real.log_mul (by positivity) hx.ne', Real.log_mul hk.ne' (inv_pos.mpr hf).ne',
        Real.log_inv]
      ring
    · simp only [w707301, hA, hB, hC, hD, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv,
        hinv, mul_one]
      rw [Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
  have w428715 : ∀ w, w ∉ T → C w = 0 := fun w hw => by simp only [hC, hw, ↓reduceDIte]
  have w004698 : (Function.support A).Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨c w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one]
  have hBf : (Function.support B).Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have hCf : (Function.support C).Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (w428715 w (Finset.mem_coe.not.mp hT))
  have hDf : (Function.support D).Finite := (hp _ hR).1.subset fun w hw h1 =>
    hw (by simp only [hD, w877358.bound, h1, inv_one, max_self, Real.log_one])
  have w213516 : (Function.support fun w => -A w).Finite := 
    w004698.subset fun w hw h0 => hw (show -A w = 0 by rw [h0, neg_zero])
  have hAB : (Function.support fun w => -A w + B w).Finite :=
    (w213516.union hBf).subset (Function.support_add _ _)
  have w472866 : (Function.support fun w => -A w + B w - C w).Finite :=
    (hAB.union hCf).subset (Function.support_sub _ _)
  have heq : w707301 κ φ c T h R = fun w => -A w + B w - C w - D w := funext w167635
  refine ⟨heq ▸ (w472866.union hDf).subset (Function.support_sub _ _), ?_⟩
  rw [heq, finsum_sub_distrib w472866 hDf, finsum_sub_distrib hAB hCf, finsum_add_distrib w213516 hBf]
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have w599326 : ∑ᶠ w, D w = 2 * finrank ℚ F * Real.log (R : ℕ) := hN R
  have hsC : ∑ᶠ w, C w = ∑ w : T, (Real.log (w.1.norm (h w)) + w.1.w370835) := by
    rw [finsum_eq_sum_of_support_subset C (s := T) fun w hw => by
      by_contra hT
      exact hw (w428715 w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T C]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hC, w.2, ↓reduceDIte]
  have w941848 : ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.w370835) =
      -∑ w : T, (Real.log (w.1.norm (h w)) + w.1.w370835) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsB, w599326, hsC, w941848]
  ring

theorem w311359 (hPL : w110534) (w : w877358 F) {a b : ℕ} (h : a ≤ b) :
    w.bound (w439130.v875870.v038148 a) ≤ w.bound (w439130.v875870.v038148 b) := by
  obtain ⟨-, hb, -⟩ := hPL F
  have hd : a.factorial ∣ b.factorial := Nat.factorial_dvd_factorial h
  set M : ℕ+ := ⟨b.factorial / a.factorial, Nat.div_pos (Nat.factorial_le h) a.factorial_pos⟩
  have hM : w439130.v875870.v038148 b = w439130.v875870.v038148 a * M :=
    PNat.eq (by rw [PNat.mul_coe]; exact (Nat.mul_div_cancel' hd).symm)
  rw [hM, (hb w _ M).2.1]
  have h1 := (hb w (w439130.v875870.v038148 a) M).1
  have h2 := (hb w M M).1
  nlinarith

theorem v831672 (hPL : w110534) {ι : Type} [Fintype ι] (x : ι → F) (i₀ : ι) (hx : x i₀ = 1) :
    0 ≤ logHeight x := by
  obtain ⟨hm, -, -, -, hH⟩ := hPL F
  have hx0 : x ≠ 0 := fun h0 => by simpa [hx] using congrFun h0 i₀
  rw [hH ι x hx0]
  refine finsum_nonneg fun w => Real.log_nonneg ?_
  have h1 : w.norm 1 = 1 := by
    have h := (hm w 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
    rw [mul_one] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  calc (1 : ℝ) = w.norm (x i₀) := by rw [hx, h1]
    _ ≤ ⨆ i, w.norm (x i) :=
      le_ciSup (f := fun i => w.norm (x i)) (Set.finite_range _).bddAbove i₀

end w439130.v875870.w753611
