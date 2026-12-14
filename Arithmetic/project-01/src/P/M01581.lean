import P.M98322

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.v795747.w438592.w025780.w488051

open w439130.w772194.v795747

variable {N n : ℕ}

lemma w310208 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : ℂ) (y : v506607 N) : MvPolynomial.eval (a • y) p = a ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := hp (MvPolynomial.mem_support_iff.mp hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by simpa using hi)]
  ring

lemma w782781 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : v506607 N) (a : ℂ)
    (c : v506607 R) : v279246 σ y (a • c) = a • v279246 σ y c := by
  funext l
  simp only [v279246, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma w297389 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : v506607 N) {ι : Type}
    (s : Finset ι) (c : ι → v506607 R) : v279246 σ y (∑ i ∈ s, c i) = ∑ i ∈ s, v279246 σ y (c i) := by
  funext l
  simp only [v279246, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma w902110 {R P d : ℕ} {σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous d) (a : ℂ) (y : v506607 N) (c : v506607 R) :
    v279246 σ (a • y) c = a ^ d • v279246 σ y c := by
  funext l
  simp only [v279246, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, w310208 (hσ _ l)]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma w616502 (C : Pair N n) {a : ℂ} (ha : a ≠ 0) (y : v506607 N) (c : v506607 C.R) :
    v279246 C.field (a • y) (a ^ ((1 : ℤ) - C.e) • c) = a • v279246 C.field y c := by
  rw [w782781, w902110 C.degrees.1, smul_smul]
  congr 1
  rw [← zpow_natCast, ← zpow_add₀ ha]
  simp

lemma w685659 (C : Pair N n) {a : ℂ} (ha : a ≠ 0) (y : v506607 N) (c : Fin n → v506607 C.R) :
    C.v157218 (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) = a ^ (C.k + 1) • C.v157218 y c := by
  have w573381 : ∀ d, v279246 C.value (a • y) (a ^ ((1 : ℤ) - C.e) • d) = a ^ (C.k + 1) • v279246 C.value y d := by
    intro d
    rw [w782781, w902110 C.degrees.2.1, smul_smul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ha]
    congr 1
    push_cast
    ring
  funext a' l
  refine Fin.cases ?_ (fun j => ?_) a'
  · simp [Pair.v157218, w310208 (C.degrees.2.2 l)]
  · simp only [Pair.v157218, Fin.cons_succ, Pi.smul_apply]
    rw [w573381]
    rfl

lemma w953263 (hC : w889430) {C : Pair N n} {y : v506607 N}
    {c : Fin n → v506607 C.R} {a : ℂ} (ha : a ≠ 0) (h : C.v359387 y c) :
    C.v359387 (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) := by
  refine ⟨((hC N n C.toCone).2.2 y h.1).1 a ha |>.1, ?_⟩
  rw [w685659 C ha]
  exact h.2.units_smul (fun _ => Units.mk0 _ (pow_ne_zero _ ha))

lemma w541529 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (b : v506607 R) :
    Continuous fun z : v506607 N => v279246 σ z b := by
  refine continuous_pi fun l => ?_
  simp only [v279246]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (MvPolynomial.continuous_eval _)

lemma w569921 (C : Pair N n) (c : Fin n → v506607 C.R) :
    Continuous fun z : v506607 N => C.v157218 z c := by
  unfold Pair.v157218
  exact Continuous.finCons (continuous_pi fun a => (MvPolynomial.continuous_eval _))
    (continuous_pi fun j => w541529 _ _)

lemma w246463 (hF : w527779) {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ}
    (hφ : v935088 φ) {y : v506607 N} (hy : y ∈ C.w715738) (a : ℂ) (V : v506607 N) :
    C.v489398 δ φ y (a • V) = ‖a‖ ^ 2 * C.v489398 δ φ y V := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  rw [(hH y hy).2, (hH y hy).2]
  simp only [w098123, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']
  have : ((‖a‖ : ℂ) ^ 2) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

lemma w497374 (hF : w527779) {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ}
    (hφ : v935088 φ) {y : v506607 N} (hy : y ∈ C.w715738) (a : ℂ) : C.v489398 δ φ y (a • y) = 0 := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have h := ((hb y hy).2 0).2.2 1 a one_ne_zero
  simp only [one_smul, smul_zero, zero_add] at h
  rw [h]
  simpa using w246463 hF (δ := δ) hφ hy 0 0

end w439130.w772194.v795747.w438592.w025780.w488051
