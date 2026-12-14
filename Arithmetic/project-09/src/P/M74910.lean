import P.M61363
import P.M66906
import P.M58735
import P.M37752

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff
open w439130.w772194.w775668 w439130.w772194.w618467 w439130.w772194.w880512

namespace w439130.w772194

variable {n : ℕ}

private theorem w921927 {g : v506607 n → ℂ} (hg : ContDiff ℝ ∞ g) (u : v506607 n) :
    ContDiff ℝ ∞ (fun z => v809484 g z u) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold v809484
  exact ((h.clm_apply contDiff_const).sub (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

private theorem w600296 {g : v506607 n → ℂ} (hg : ContDiff ℝ ∞ g) (u : v506607 n) :
    ContDiff ℝ ∞ (fun z => w117638 g z u) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold w117638
  exact ((h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

private theorem w936646 {g : v506607 n → ℂ} {y : v506607 n} (hy : y ∉ tsupport g) :
    fderiv ℝ g y = 0 := by
  by_contra h
  exact hy (support_fderiv_subset ℝ h)

private theorem w898220 {g : v506607 n → ℂ} {y : v506607 n} (hy : y ∉ tsupport g) (u : v506607 n) :
    v809484 g y u = 0 := by
  simp [v809484, w936646 hy]

private theorem w822800 {g : v506607 n → ℂ} {y : v506607 n} (hy : y ∉ tsupport g) (u : v506607 n) :
    w117638 g y u = 0 := by
  simp [w117638, w936646 hy]

private theorem w282110 {g : v506607 n → ℂ} (hg : HasCompactSupport g) (u : v506607 n) :
    HasCompactSupport (fun z => w117638 g z u) :=
  HasCompactSupport.intro hg fun _ hy => w822800 hy u

private theorem w379761 {f : v506607 n → ℂ} {K : Set (v506607 n)} (hK : IsCompact K)
    (hf : Continuous f) (h : ∀ y ∉ K, f y = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h)


private theorem v267993 {φ : v506607 n → ℝ} {A B : v506607 n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (w539986 : HasCompactSupport A) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (u v : v506607 n) :
    ∫ y, (v809484 A y u - v809484 (fun z => (φ z : ℂ)) y u * A y) *
        conj (v809484 B y v - v809484 (fun z => (φ z : ℂ)) y v * B y) * (Real.exp (-φ y) : ℂ) =
      (∫ y, A y * conj (B y) * conj (w117638 (fun z => v809484 (fun x => (φ x : ℂ)) z v) y u) *
          (Real.exp (-φ y) : ℂ)) +
        ∫ y, w117638 A y v * conj (w117638 B y u) * (Real.exp (-φ y) : ℂ) := by
  have hφc : ContDiff ℝ ∞ (fun z => (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hW : Continuous fun y => (Real.exp (-φ y) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have hG : ContDiff ℝ ∞ (fun z => v809484 B z v - v809484 (fun x => (φ x : ℂ)) z v * B z) :=
    (w921927 hB v).sub ((w921927 hφc v).mul hB)
  have hC := w600296 hB u
  have w671926 := hA.continuous
  have hB0 := hB.continuous
  have w819175 := hC.continuous
  have w821773 := (w921927 hC v).continuous
  have hQ := (w600296 (w921927 hφc v) u).continuous
  have hP := (w921927 hφc v).continuous
  have hD := (w600296 hA v).continuous
  rw [w563131 hφ hA w539986 hG u]
  have h3 := w563131 hφ hC (w282110 hBc u) hA v
  have key : ∀ y, A y * conj (w117638 (fun z => v809484 B z v - v809484 (fun x => (φ x : ℂ)) z v * B z) y u) *
      (Real.exp (-φ y) : ℂ) =
      conj ((v809484 (fun z => w117638 B z u) y v - v809484 (fun x => (φ x : ℂ)) y v * w117638 B y u) * conj (A y) *
        (Real.exp (-φ y) : ℂ)) -
      A y * conj (B y) * conj (w117638 (fun z => v809484 (fun x => (φ x : ℂ)) z v) y u) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [w868643 hφ hB y v u]
    simp only [map_sub, map_mul, conj_conj, conj_ofReal]
    ring
  simp_rw [key]
  have w674330 : Integrable fun y => conj ((v809484 (fun z => w117638 B z u) y v - v809484 (fun x => (φ x : ℂ)) y v *
      w117638 B y u) * conj (A y) * (Real.exp (-φ y) : ℂ)) :=
    w379761 w539986 (by fun_prop) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  have w399631 : Integrable fun y => A y * conj (B y) *
      conj (w117638 (fun z => v809484 (fun x => (φ x : ℂ)) z v) y u) * (Real.exp (-φ y) : ℂ) :=
    w379761 w539986 (by fun_prop) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  rw [integral_sub w674330 w399631, integral_conj, h3, map_neg, ← integral_conj]
  have e : ∀ y, conj (w117638 B y u * conj (w117638 A y v) * (Real.exp (-φ y) : ℂ)) =
      w117638 A y v * conj (w117638 B y u) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp only [map_mul, conj_conj, conj_ofReal]
    ring
  simp_rw [e]
  ring

private theorem w145582 {f : Fin n → Fin n → v506607 n → ℂ} (hf : ∀ j k, Integrable (f j k)) :
    ∫ y, ∑ j, ∑ k, f j k y = ∑ j, ∑ k, ∫ y, f j k y := by
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hf j k]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hf j k

private theorem w172236 (p : Fin n → Fin n → ℂ) :
    (((∑ j, ∑ k, ‖p k j - p j k‖ ^ 2) / 2 : ℝ) : ℂ) =
      ∑ j, ∑ k, p j k * conj (p j k) - ∑ j, ∑ k, p j k * conj (p k j) := by
  have e : ∀ j k, ((‖p k j - p j k‖ ^ 2 : ℝ) : ℂ) = p k j * conj (p k j) + p j k * conj (p j k) -
      p k j * conj (p j k) - p j k * conj (p k j) := by
    intro j k
    rw [ofReal_pow, ← mul_conj', map_sub]
    ring
  simp only [ofReal_div, ofReal_sum, e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k => p k j * conj (p k j)),
    Finset.sum_comm (f := fun j k => p k j * conj (p j k))]
  push_cast
  ring

private theorem w690377 {φ : v506607 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : v506607 n) :
    (w292380 φ y a : ℂ) = ∑ j, ∑ k, a j * conj (a k) *
      conj (w117638 (fun z => v809484 (fun x => (φ x : ℂ)) z (w984732 k)) y (w984732 j)) := by
  have h := congrArg conj (w988182 hφ y a)
  rw [conj_ofReal] at h
  rw [h]
  simp only [map_sum, map_mul, conj_conj]

theorem w087445 : w764855 := by
  intro n φ α hφ hα
  have hs : ∀ j, ContDiff ℝ ∞ (α j) := fun j => (hα j).1
  have hc : ∀ j, HasCompactSupport (α j) := fun j => (hα j).2.1
  have hφc : ContDiff ℝ ∞ (fun z => (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hK : IsCompact (⋃ j, tsupport (α j)) := isCompact_iUnion fun j => hc j
  have h0 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j, y ∉ tsupport (α j) :=
    fun y hy j h => hy (Set.mem_iUnion.2 ⟨j, h⟩)
  have z0 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j, α j y = 0 :=
    fun y hy j => image_eq_zero_of_notMem_tsupport (h0 y hy j)
  have w617143 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j u, v809484 (α j) y u = 0 := fun y hy j => w898220 (h0 y hy j)
  have w020316 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j u, w117638 (α j) y u = 0 := fun y hy j => w822800 (h0 y hy j)
  have cα : ∀ j, Continuous (α j) := fun j => (hs j).continuous
  have c1 : ∀ j u, Continuous fun y => v809484 (α j) y u := fun j u => (w921927 (hs j) u).continuous
  have c2 : ∀ j u, Continuous fun y => w117638 (α j) y u := fun j u => (w600296 (hs j) u).continuous
  have w915672 : ∀ u, Continuous fun y => v809484 (fun z => (φ z : ℂ)) y u := fun u => (w921927 hφc u).continuous
  have w905775 : ∀ u v, Continuous fun y => w117638 (fun z => v809484 (fun x => (φ x : ℂ)) z u) y v :=
    fun u v => (w600296 (w921927 hφc u) v).continuous
  have w333408 : Continuous fun y => (Real.exp (-φ y) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have w060453 : ∀ f : v506607 n → ℂ, Continuous f → (∀ y ∉ ⋃ j, tsupport (α j), f y = 0) → Integrable f :=
    fun f hf h => w379761 hK hf h
  have hN : 0 ≤ ∫ y, (∑ j, ∑ k, ‖w117638 (α j) y (w984732 k)‖ ^ 2) * Real.exp (-φ y) :=
    integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      sq_nonneg _) (Real.exp_pos _).le
  suffices h : (∫ y, (‖∑ j, (v809484 (α j) y (w984732 j) - v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y)‖ ^ 2 +
      (∑ j, ∑ k, ‖w117638 (α k) y (w984732 j) - w117638 (α j) y (w984732 k)‖ ^ 2) / 2) * Real.exp (-φ y)) =
      (∫ y, w292380 φ y (fun j => α j y) * Real.exp (-φ y)) +
        ∫ y, (∑ j, ∑ k, ‖w117638 (α j) y (w984732 k)‖ ^ 2) * Real.exp (-φ y) by
    rw [h]
    linarith

  apply ofReal_injective
  rw [ofReal_add, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_complex_ofReal]
  have pt : ∀ y, (((‖(∑ j, (v809484 (α j) y (w984732 j) - v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y))‖ ^ 2 +
      (∑ j, ∑ k, ‖w117638 (α k) y (w984732 j) - w117638 (α j) y (w984732 k)‖ ^ 2) / 2) * Real.exp (-φ y) : ℝ) : ℂ) =
      (∑ j, (v809484 (α j) y (w984732 j) - v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y)) * conj (∑ j, (v809484 (α j) y (w984732 j) - v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y)) * (Real.exp (-φ y) : ℂ) +
        (∑ j, ∑ k, w117638 (α j) y (w984732 k) * conj (w117638 (α j) y (w984732 k))) * (Real.exp (-φ y) : ℂ) -
        (∑ j, ∑ k, w117638 (α j) y (w984732 k) * conj (w117638 (α k) y (w984732 j))) * (Real.exp (-φ y) : ℂ) := by
    intro y
    have e := w172236 (fun j k => w117638 (α j) y (w984732 k))
    rw [ofReal_mul, ofReal_add, e, ofReal_pow, ← mul_conj']
    ring
  have w069785 : ∀ y, (((∑ j, ∑ k, ‖w117638 (α j) y (w984732 k)‖ ^ 2) * Real.exp (-φ y) : ℝ) : ℂ) =
      (∑ j, ∑ k, w117638 (α j) y (w984732 k) * conj (w117638 (α j) y (w984732 k))) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp only [ofReal_mul, ofReal_sum, ofReal_pow, mul_conj']
  have w066048 : ∀ y, ((w292380 φ y (fun j => α j y) * Real.exp (-φ y) : ℝ) : ℂ) =
      ∑ j, ∑ k, α j y * conj (α k y) *
        conj (w117638 (fun z => v809484 (fun x => (φ x : ℂ)) z (w984732 k)) y (w984732 j)) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [ofReal_mul, w690377 hφ]
    simp only [Finset.sum_mul]
  simp_rw [pt, w069785, w066048]
  have w769206 : Integrable fun y => (∑ j, (v809484 (α j) y (w984732 j) - v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y)) * conj (∑ j, (v809484 (α j) y (w984732 j) - v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y)) * (Real.exp (-φ y) : ℂ) :=
    w060453 _ (by fun_prop) fun y hy => by simp [z0 y hy, w617143 y hy]
  have iN : Integrable fun y => (∑ j, ∑ k, w117638 (α j) y (w984732 k) * conj (w117638 (α j) y (w984732 k))) * (Real.exp (-φ y) : ℂ) :=
    w060453 _ (by fun_prop) fun y hy => by simp [w020316 y hy]
  have iM : Integrable fun y => (∑ j, ∑ k, w117638 (α j) y (w984732 k) * conj (w117638 (α k) y (w984732 j))) * (Real.exp (-φ y) : ℂ) :=
    w060453 _ (by fun_prop) fun y hy => by simp [w020316 y hy]
  have w115341 : Integrable fun y => (∑ j, (v809484 (α j) y (w984732 j) - v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y)) * conj (∑ j, (v809484 (α j) y (w984732 j) - v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y)) * (Real.exp (-φ y) : ℂ) +
      (∑ j, ∑ k, w117638 (α j) y (w984732 k) * conj (w117638 (α j) y (w984732 k))) * (Real.exp (-φ y) : ℂ) := w769206.add iN
  rw [integral_sub w115341 iM, integral_add w769206 iN]
  have w951392 : ∀ j k, Integrable fun y => (v809484 (α j) y (w984732 j) - v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y) * conj (v809484 (α k) y (w984732 k) - v809484 (fun z => (φ z : ℂ)) y (w984732 k) * α k y) * (Real.exp (-φ y) : ℂ) :=
    fun j k => w060453 _ (by fun_prop) fun y hy => by simp [z0 y hy, w617143 y hy]
  have w674330 : ∀ j k, Integrable fun y => α j y * conj (α k y) *
      conj (w117638 (fun z => v809484 (fun x => (φ x : ℂ)) z (w984732 k)) y (w984732 j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => w060453 _ (by fun_prop) fun y hy => by simp [z0 y hy]
  have w399631 : ∀ j k, Integrable fun y => w117638 (α j) y (w984732 k) * conj (w117638 (α k) y (w984732 j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => w060453 _ (by fun_prop) fun y hy => by simp [w020316 y hy]
  have e1 : ∀ y, (∑ j, (v809484 (α j) y (w984732 j) - v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y)) * conj (∑ j, (v809484 (α j) y (w984732 j) - v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y)) * (Real.exp (-φ y) : ℂ) = ∑ j, ∑ k, (v809484 (α j) y (w984732 j) - v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y) * conj (v809484 (α k) y (w984732 k) - v809484 (fun z => (φ z : ℂ)) y (w984732 k) * α k y) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
  have e2 : ∀ y, (∑ j, ∑ k, w117638 (α j) y (w984732 k) * conj (w117638 (α k) y (w984732 j))) * (Real.exp (-φ y) : ℂ) =
      ∑ j, ∑ k, w117638 (α j) y (w984732 k) * conj (w117638 (α k) y (w984732 j)) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp_rw [Finset.sum_mul]
  simp_rw [e1, e2]
  rw [w145582 w951392, w145582 w674330, w145582 w399631]
  have hp : ∀ j k, ∫ y, (v809484 (α j) y (w984732 j) - v809484 (fun z => (φ z : ℂ)) y (w984732 j) * α j y) * conj (v809484 (α k) y (w984732 k) - v809484 (fun z => (φ z : ℂ)) y (w984732 k) * α k y) * (Real.exp (-φ y) : ℂ) =
      (∫ y, α j y * conj (α k y) *
        conj (w117638 (fun z => v809484 (fun x => (φ x : ℂ)) z (w984732 k)) y (w984732 j)) * (Real.exp (-φ y) : ℂ)) +
      ∫ y, w117638 (α j) y (w984732 k) * conj (w117638 (α k) y (w984732 j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => v267993 hφ (hs j) (hc j) (hs k) (hc k) (w984732 j) (w984732 k)
  simp only [hp, Finset.sum_add_distrib]
  ring

end w439130.w772194
