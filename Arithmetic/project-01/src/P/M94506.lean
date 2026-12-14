import P.M98322
import P.M04318
import P.M58051
import P.M35319
import P.M38597
import P.M20279
import P.M81619
import P.M98579

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder

namespace w439130.w772194.v795747

open w439130.w772194.w438592.w265599.w655506
open w439130.w772194.w438592.w265599.w093113
open w439130.w772194.w438592.w265599.w111524
open w439130.w772194.w438592.w265599.w310281
open w439130.w772194.w438592.w265599.w647009
open w439130.w772194.w438592.w265599.w899588
open w439130.w772194.v795747.w438592.w265599.w842259

private def v517720 {P : ℕ} (u : v506607 P) : v506607 P := ((Real.sqrt (w142498 u))⁻¹ : ℂ) • u

private theorem w124187 {P : ℕ} (a : ℂ) (u : v506607 P) : w142498 (a • u) = ‖a‖ ^ 2 * w142498 u := by
  unfold w142498
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem w736067 {P : ℕ} {u : v506607 P} (hu : u ≠ 0) : 0 < w142498 u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  unfold w142498
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem w431558 {P : ℕ} {u : v506607 P} (hu : u ≠ 0) : w142498 (v517720 u) = 1 := by
  have hp := w736067 hu
  unfold v517720
  rw [w124187, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem w881978 {P : ℕ} {u : v506607 P} (hu : u ≠ 0) :
    u = (Real.sqrt (w142498 u) : ℂ) • v517720 u := by
  have hs : (Real.sqrt (w142498 u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (w736067 hu)).ne'
  unfold v517720
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem w473182 {P : ℕ} (u : v506607 P) {a : ℂ} (ha : ‖a‖ = 1) :
    v517720 (a • u) = a • v517720 u := by
  unfold v517720
  rw [w124187, ha, one_pow, one_mul, smul_comm]

private theorem w359650 {P : ℕ} {u : v506607 P} (hu : u ≠ 0) : ContinuousAt v517720 u := by
  have hc : Continuous (w142498 (ι := Fin P)) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2
  have hs : (Real.sqrt (w142498 u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (w736067 hu)).ne'
  show ContinuousAt (fun v : v506607 P => ((Real.sqrt (w142498 v))⁻¹ : ℂ) • v) u
  exact ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hc)).continuousAt.inv₀ hs).smul
    continuousAt_id

private theorem w113409 {N n : ℕ} (hG : w915377) (a : ℂ) (u : v506607 N) (V : Fin n → v506607 N) :
    v376252 (Fin.cons (a • u) V : Fin (n + 1) → v506607 N) = ‖a‖ ^ 2 * v376252 (Fin.cons u V : Fin (n + 1) → v506607 N) := by
  have h := ((hG N (n + 1)).1 (Fin.cons u V : Fin (n + 1) → v506607 N)).2.2
    (Matrix.diagonal (Fin.cons a fun _ => 1))
  have hB : (fun i => ∑ j, Matrix.diagonal (Fin.cons a fun _ => (1 : ℂ)) i j •
      (Fin.cons u V : Fin (n + 1) → v506607 N) j) = (Fin.cons (a • u) V : Fin (n + 1) → v506607 N) := by
    funext i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj.symm, zero_smul]) (by simp),
      Matrix.diagonal_apply_eq]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hB, Matrix.det_diagonal, Fin.prod_univ_succ] at h
  simpa using h


private theorem w877287 {N R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : v506607 N)
    (c : v506607 R) : v279246 σ y c = ∑ i, c i • fun l => MvPolynomial.eval y (σ i l) := by
  funext l
  simp [v279246, Finset.sum_apply]

private def w465629 {N n : ℕ} (C : Pair N n) (y : v506607 N) (i : Fin C.R) : v506607 N :=
  fun l => MvPolynomial.eval y (C.field i l)

private def w788551 {N n : ℕ} (C : Pair N n) (y : v506607 N) (i : Fin C.R) : v506607 C.P :=
  fun a => MvPolynomial.eval y (C.value i a)

private def w372793 {N n : ℕ} (C : Pair N n) (y : v506607 N) : v506607 C.P :=
  fun a => MvPolynomial.eval y (C.euler a)

private def w127933 {N n : ℕ} (C : Pair N n) (H : v506607 N → Fin N → Fin N → ℂ) (φ : v506607 N → ℝ)
    (y : v506607 N) (h : Matrix (Fin C.R) (Fin C.R) ℂ) : Prop :=
  (∃ m > 0, ∀ x : v506607 C.R, m * w142498 x ≤ (star x ⬝ᵥ h *ᵥ x).re) ∧
  (Matrix.of (H y) * w237570 (w465629 C y) h).trace.re < n ∧
  Real.exp (-φ y) / w142498 (w372793 C y) < w455640 n
    (w080445 (v517720 (w372793 C y)) * w237570 (w788551 C y) h * w080445 (v517720 (w372793 C y)))

private theorem w732634 {N R : ℕ} (s : Fin R → v506607 N) (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) :
    w237570 s (c₁ + c₂) = w237570 s c₁ + w237570 s c₂ := by
  simp only [w237570, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem w726804 {N R : ℕ} (s : Fin R → v506607 N) (t : ℝ) (c : Matrix (Fin R) (Fin R) ℂ) :
    w237570 s (t • c) = t • w237570 s c := by
  simp only [w237570, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

private theorem w736457 {k R : ℕ} (S : Matrix (Fin k) (Fin R) ℂ) (w : v506607 R) :
    w098123 (Sᴴ * S) w = w142498 (S *ᵥ w) := by
  unfold w098123 w142498
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem w289102 {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (t : ℝ) :
    (t • c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc.eq, star_trivial]

private theorem w659372 {R : ℕ} (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) (x : v506607 R) :
    (star x ⬝ᵥ (a • c₁ + b • c₂) *ᵥ x).re = a * (star x ⬝ᵥ c₁ *ᵥ x).re + b * (star x ⬝ᵥ c₂ *ᵥ x).re := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

private theorem w786372 {N R : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (s : Fin R → v506607 N)
    (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) :
    (A * w237570 s (a • c₁ + b • c₂)).trace.re = a * (A * w237570 s c₁).trace.re + b * (A * w237570 s c₂).trace.re := by
  rw [w732634, w726804, w726804, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]

private theorem w086785 {P : ℕ} : Continuous (w142498 (ι := Fin P)) :=
  continuous_finsetSum _ fun i _ => (continuous_norm.comp (continuous_apply i)).pow 2


theorem w523919 : w265599 := by
  intro w501723 w740395 w254772 w819823 N n C δ φ hsup
  obtain ⟨w359596, -, -⟩ := w740395 N n C.toPair.toCone
  obtain ⟨⟨H, w069535, hH⟩, ⟨w277002, w055743⟩, -, -⟩ := w819823 N n C δ φ hsup.1
  set S : Set (v506607 N) := {y ∈ C.w715738 | w142498 y = 1} with w677583
  have hcf : ∀ y c, v279246 C.field y c = ∑ i, c i • w465629 C.toPair y i := fun y c => w877287 _ _ _
  have w144612 : ∀ y c, v279246 C.value y c = ∑ i, c i • w788551 C.toPair y i := fun y c => w877287 _ _ _
  have w483853 : ∀ y (c : Fin n → v506607 C.R), C.v157218 y c =
      Fin.cons (w372793 C.toPair y) fun j => ∑ i, c j i • w788551 C.toPair y i := by
    intro y c
    simp only [Pair.v157218, w144612]
    rfl
  have w471291 : ∀ y ∈ C.w715738, Matrix.of (H y) *ᵥ y = 0 := by
    intro y hy
    refine w468291 ((hH y hy).1) fun V a => ?_
    have := ((w055743 y hy).2 V).2.2 1 a one_ne_zero
    rw [one_smul, one_smul, (hH y hy).2, (hH y hy).2] at this
    exact this
  have hu0 : ∀ y ∈ S, w372793 C.toPair y ≠ 0 := by
    rintro y ⟨hy, hy1⟩ hu
    obtain ⟨-, -, w441061, ⟨c, w924030, hcu⟩, -⟩ := C.fibre y hy
    have h0 : v279246 C.field y c = 0 := w441061 c (hcu.trans hu)
    rw [w924030] at h0
    subst h0
    simp [w142498] at hy1
  have w247376 : ∀ y ∈ S, 0 < w142498 (w372793 C.toPair y) := fun y hy => w736067 (hu0 y hy)
  have hv1 : ∀ y ∈ S, w142498 (v517720 (w372793 C.toPair y)) = 1 := fun y hy => w431558 (hu0 y hy)
  have w041178 : ∀ y ∈ S, ∀ ξ : v506607 C.P, ξ ⬝ᵥ v517720 (w372793 C.toPair y) = 0 → ξ ⬝ᵥ w372793 C.toPair y = 0 := by
    intro y hy ξ hξ
    rw [w881978 (hu0 y hy), dotProduct_smul, hξ, smul_zero]
  have w156420 : ∀ y ∈ S, ∀ V : Fin n → v506607 C.P, v376252 (Fin.cons (w372793 C.toPair y) V : Fin (n + 1) → v506607 C.P) =
      w142498 (w372793 C.toPair y) * v376252 (Fin.cons (v517720 (w372793 C.toPair y)) V : Fin (n + 1) → v506607 C.P) := by
    intro y hy V
    have h := w113409 w501723 (Real.sqrt (w142498 (w372793 C.toPair y)) : ℂ) (v517720 (w372793 C.toPair y)) V
    rw [← w881978 (hu0 y hy), Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (w247376 y hy).le] at h
    exact h
  have w441061 : ∀ y ∈ C.w715738, ∀ d : v506607 C.R, ∑ i, d i • w788551 C.toPair y i = 0 →
      ∑ i, d i • w465629 C.toPair y i = 0 := by
    intro y hy d hd
    have := (C.fibre y hy).2.2.1 d
    rw [hcf, w144612] at this
    exact this hd
  have w175219 : ∀ y ∈ S, ∃ d : v506607 C.R, ∑ i, d i • w788551 C.toPair y i = v517720 (w372793 C.toPair y) ∧
      Matrix.of (H y) *ᵥ ∑ i, d i • w465629 C.toPair y i = 0 := by
    intro y hy
    obtain ⟨d, w641150, w672845⟩ := (C.fibre y hy.1).2.2.2.1
    rw [hcf] at w641150
    rw [w144612] at w672845
    refine ⟨((Real.sqrt (w142498 (w372793 C.toPair y)))⁻¹ : ℂ) • d, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [w672845]
      rfl
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [w641150, Matrix.mulVec_smul, w471291 y hy.1, smul_zero]
  have w365541 : ∀ y ∈ C.w715738, ∀ (h : Matrix (Fin C.R) (Fin C.R) ℂ) (c : Fin n → v506607 C.R), y ∈ S → h.IsHermitian →
      (∀ ξ : v506607 C.P, ξ ⬝ᵥ v517720 (w372793 C.toPair y) = 0 →
        w142498 (fun j => ξ ⬝ᵥ ∑ i, c j i • w788551 C.toPair y i) = w098123 h fun i => ξ ⬝ᵥ w788551 C.toPair y i) →
      ∑ j, C.v489398 δ φ y (v279246 C.field y (c j)) = (Matrix.of (H y) * w237570 (w465629 C.toPair y) h).trace.re := by
    intro y hy h c hyS hh hξ
    simp only [(hH y hy).2, hcf]
    exact w932715 (hv1 y hyS) (hH y hy).1 hh (w441061 y hy) (w175219 y hyS) hξ
  have hΓ : ∀ y ∈ S, ∀ (h : Matrix (Fin C.R) (Fin C.R) ℂ) (c : Fin n → v506607 C.R), h.IsHermitian →
      (∀ ξ : v506607 C.P, ξ ⬝ᵥ v517720 (w372793 C.toPair y) = 0 →
        w142498 (fun j => ξ ⬝ᵥ ∑ i, c j i • w788551 C.toPair y i) = w098123 h fun i => ξ ⬝ᵥ w788551 C.toPair y i) →
      v376252 (C.v157218 y c) = w142498 (w372793 C.toPair y) * w455640 n (w080445 (v517720 (w372793 C.toPair y)) *
        w237570 (w788551 C.toPair y) h * w080445 (v517720 (w372793 C.toPair y))) := by
    intro y hy h c hh hξ
    rw [w483853, w156420 y hy, w084883 w501723 (hv1 y hy) hh hξ]
  have hconv : ∀ y ∈ S, Convex ℝ {h | h.IsHermitian ∧ w127933 C.toPair H φ y h} := by
    rintro y hyS c₁ ⟨hh₁, ⟨m₁, hm₁, w876203⟩, hΦ₁, w517565⟩ c₂ ⟨hh₂, ⟨m₂, hm₂, w361160⟩, hΦ₂, w986421⟩ a b ha hb hab
    have hy := hyS.1
    obtain ⟨c, hc⟩ := (w254772 N n C.toPair y hy).1
    have w127074 : ∀ i, w788551 C.toPair y i ∈ Submodule.span ℂ (Set.range
        (Fin.cons (v517720 (w372793 C.toPair y)) fun j => ∑ k, c j k • w788551 C.toPair y k :
          Fin (n + 1) → v506607 C.P)) := by
      intro i
      obtain ⟨a₀, a', hwa, -⟩ := ((w254772 N n C.toPair y hy).2.1 c hc).1 (Pi.single i 1)
      have hwi : v279246 C.value y (Pi.single i 1) = w788551 C.toPair y i := by
        rw [w144612]
        simp [Pi.single_apply]
      have w498909 : w372793 C.toPair y ∈ Submodule.span ℂ (Set.range
          (Fin.cons (v517720 (w372793 C.toPair y)) fun j => ∑ k, c j k • w788551 C.toPair y k :
            Fin (n + 1) → v506607 C.P)) := by
        have h0 : v517720 (w372793 C.toPair y) ∈ Submodule.span ℂ (Set.range
            (Fin.cons (v517720 (w372793 C.toPair y)) fun j => ∑ k, c j k • w788551 C.toPair y k :
              Fin (n + 1) → v506607 C.P)) := Submodule.subset_span ⟨0, by simp⟩
        have h1 := Submodule.smul_mem _ (Real.sqrt (w142498 (w372793 C.toPair y)) : ℂ) h0
        rwa [← w881978 (hu0 y hyS)] at h1
      rw [← hwi, hwa, w483853, Fin.cons_zero]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ w498909)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
      simp [w144612]
    obtain ⟨U, M, w728376⟩ := w540299 (hv1 y hyS) w127074
    have hpos : 0 < Real.exp (-φ y) / w142498 (w372793 C.toPair y) := div_pos (Real.exp_pos _) (w247376 y hyS)
    refine ⟨(w289102 hh₁ a).add (w289102 hh₂ b), ⟨a * m₁ + b * m₂, ?_, fun x => ?_⟩, ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · positivity
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hm₂
    · rw [w659372]
      nlinarith [mul_le_mul_of_nonneg_left (w876203 x) ha, mul_le_mul_of_nonneg_left (w361160 x) hb]
    · show (Matrix.of (H y) * w237570 (w465629 C.toPair y) (a • c₁ + b • c₂)).trace.re < n
      rw [w786372]
      have h1 : a * (Matrix.of (H y) * w237570 (w465629 C.toPair y) c₁).trace.re ≤ a * n :=
        mul_le_mul_of_nonneg_left hΦ₁.le ha
      have h2 : b * (Matrix.of (H y) * w237570 (w465629 C.toPair y) c₂).trace.re ≤ b * n :=
        mul_le_mul_of_nonneg_left hΦ₂.le hb
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hΦ₁ ha']
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hΦ₂
    · have hX : ∀ c : Matrix (Fin C.R) (Fin C.R) ℂ, c.IsHermitian → (∃ m > 0, ∀ x : v506607 C.R,
          m * w142498 x ≤ (star x ⬝ᵥ c *ᵥ x).re) → (Mᴴ * cᵀ * M).PosSemidef := by
        rintro c hc ⟨m, hm, w592248⟩
        exact (w704321 hc hm w592248).posSemidef.transpose.conjTranspose_mul_mul_same M
      have w101403 : ∀ c : Matrix (Fin C.R) (Fin C.R) ℂ, (Mᴴ * cᵀ * M).PosSemidef →
          w455640 n (w080445 (v517720 (w372793 C.toPair y)) * w237570 (w788551 C.toPair y) c *
            w080445 (v517720 (w372793 C.toPair y))) = (Mᴴ * cᵀ * M).det.re * v376252 (N := C.P) (fun a l => U l a) :=
        fun c hc => by rw [w728376 c, w329276 w501723 U hc]
      have hP₁ := hX c₁ hh₁ ⟨m₁, hm₁, w876203⟩
      have hP₂ := hX c₂ hh₂ ⟨m₂, hm₂, w361160⟩
      have w407714 := w101403 c₁ hP₁ ▸ w517565
      have w417705 := w101403 c₂ hP₂ ▸ w986421
      have w800877 : 0 ≤ (Mᴴ * c₁ᵀ * M).det.re := by
        have := hP₁.det_nonneg
        exact (Complex.nonneg_iff.1 this).1
      have hg : 0 < v376252 (N := C.P) (fun a l => U l a) := by
        by_contra hg
        push Not at hg
        have := mul_nonpos_of_nonneg_of_nonpos w800877 hg
        linarith
      have hsum : Mᴴ * (a • c₁ + b • c₂)ᵀ * M = ∑ i : Fin 2, ![a, b] i • ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M] i := by
        simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hlt := w513423 (n := n) Finset.univ ![a, b] ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M]
        (fun i _ => by fin_cases i <;> simp [ha, hb]) (by simp [hab])
        (fun i _ => by fin_cases i <;> simp [hP₁, hP₂]) (div_pos hpos hg)
        (fun i _ => by
          fin_cases i
          · simpa using (div_lt_iff₀ hg).2 w407714
          · simpa using (div_lt_iff₀ hg).2 w417705)
      have w888126 : (Mᴴ * (a • c₁ + b • c₂)ᵀ * M).PosSemidef := hsum ▸ by
        simpa using (hP₁.smul ha).add (hP₂.smul hb)
      show Real.exp (-φ y) / w142498 (w372793 C.toPair y) < w455640 n
        (w080445 (v517720 (w372793 C.toPair y)) * w237570 (w788551 C.toPair y) (a • c₁ + b • c₂) *
          w080445 (v517720 (w372793 C.toPair y)))
      rw [w101403 _ w888126, hsum]
      exact (div_lt_iff₀ hg).1 hlt
  have hopen : ∀ y ∈ S, ∀ h, w127933 C.toPair H φ y h →
      ∀ᶠ p in 𝓝 (y, h), p.1 ∈ S → w127933 C.toPair H φ p.1 p.2 := by
    rintro y hyS h ⟨⟨m, hm, w592248⟩, hΦ, hΓ⟩
    have hy := hyS.1
    have w890153 : Continuous fun p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ => w465629 C.toPair p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (C.field i l)).comp continuous_fst
    have hwc : Continuous fun p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ => w788551 C.toPair p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (C.value i l)).comp continuous_fst
    have huc : Continuous fun p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ => w372793 C.toPair p.1 :=
      continuous_pi fun l => (MvPolynomial.continuous_eval (C.euler l)).comp continuous_fst
    have hF : Continuous fun p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ => w237570 (w465629 C.toPair p.1) p.2 :=
      (w797546 (N := N) (R := C.R)).comp (w890153.prodMk continuous_snd)
    have w168374 : Continuous fun p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ => w237570 (w788551 C.toPair p.1) p.2 :=
      Continuous.comp (g := fun q : (Fin C.R → v506607 C.P) × Matrix (Fin C.R) (Fin C.R) ℂ => w237570 q.1 q.2)
        (f := fun p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ => (w788551 C.toPair p.1, p.2))
        w797546 (hwc.prodMk continuous_snd)
    have hT : ∀ p ∈ {p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}, p.1 ∈ C.w715738 := fun p hp => hp.1
    have w169195 : ContinuousWithinAt (fun p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ => Matrix.of (H p.1))
        {p | p.1 ∈ S} (y, h) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (y, h)) (w069535 y hy) continuous_fst.continuousWithinAt hT
    have w827775 : Continuous fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (q.1 * q.2).trace.re :=
      Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)
    have w769486 : ContinuousWithinAt (fun p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        (Matrix.of (H p.1) * w237570 (w465629 C.toPair p.1) p.2).trace.re) {p | p.1 ∈ S} (y, h) :=
      ContinuousAt.comp_continuousWithinAt (x := (y, h))
        (f := fun p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
          ((Matrix.of (H p.1) : Matrix (Fin N) (Fin N) ℂ), w237570 (w465629 C.toPair p.1) p.2))
        w827775.continuousAt (w169195.prodMk hF.continuousWithinAt)
    have hφw : ContinuousWithinAt (fun p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        Real.exp (-φ p.1) / w142498 (w372793 C.toPair p.1)) {p | p.1 ∈ S} (y, h) := by
      have : ContinuousWithinAt φ C.w715738 y :=
        (hsup.1.1.continuousOn.mono fun z hz => hz.1) y hy
      exact ((this.comp continuous_fst.continuousWithinAt hT).neg.rexp).div
        (w086785.comp huc).continuousWithinAt (w247376 y hyS).ne'
    have hN : ContinuousAt (fun p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ => v517720 (w372793 C.toPair p.1))
        (y, h) :=
      ContinuousAt.comp (g := v517720) (f := fun p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ => w372793 C.toPair p.1)
        (x := (y, h)) (w359650 (hu0 y hyS)) huc.continuousAt
    have hq : Continuous fun q : v506607 C.P × Matrix (Fin C.P) (Fin C.P) ℂ =>
        w455640 n (w080445 q.1 * q.2 * w080445 q.1) :=
      w488276.comp (((w552384.comp continuous_fst).matrix_mul continuous_snd).matrix_mul
        (w552384.comp continuous_fst))
    have w107990 : ContinuousAt (fun p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ => w455640 n
        (w080445 (v517720 (w372793 C.toPair p.1)) * w237570 (w788551 C.toPair p.1) p.2 *
          w080445 (v517720 (w372793 C.toPair p.1)))) (y, h) :=
      hq.continuousAt.comp (f := fun p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        (v517720 (w372793 C.toPair p.1), w237570 (w788551 C.toPair p.1) p.2)) (hN.prodMk w168374.continuousAt)
    have h1 : ∀ᶠ p in 𝓝[{p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}] (y, h),
        (Matrix.of (H p.1) * w237570 (w465629 C.toPair p.1) p.2).trace.re < n :=
      w769486.eventually_lt continuousWithinAt_const hΦ
    have h2 : ∀ᶠ p in 𝓝[{p : v506607 N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}] (y, h),
        Real.exp (-φ p.1) / w142498 (w372793 C.toPair p.1) < w455640 n
          (w080445 (v517720 (w372793 C.toPair p.1)) * w237570 (w788551 C.toPair p.1) p.2 *
            w080445 (v517720 (w372793 C.toPair p.1))) :=
      hφw.eventually_lt w107990.continuousWithinAt hΓ
    have h3 := (continuous_snd.tendsto (y, h)).eventually (w629243 hm w592248)
    have h12 := eventually_nhdsWithin_iff.1 (h1.and h2)
    filter_upwards [h12, h3] with p hp hp3 hpS
    exact ⟨⟨m / 2, by positivity, hp3⟩, (hp hpS).1, (hp hpS).2⟩
  have w713276 : ∀ y ∈ S, ∃ h, h.IsHermitian ∧ w127933 C.toPair H φ y h := by
    intro y hyS
    have hy := hyS.1
    have hy1 := hyS.2
    obtain ⟨c, hc, w992834, w627273⟩ := hsup.2 y hy
    set S' : Matrix (Fin n) (Fin C.R) ℂ := Matrix.of c with hS'
    have hξ : ∀ ξ : v506607 C.P, w142498 (fun j => ξ ⬝ᵥ ∑ i, c j i • w788551 C.toPair y i) =
        w098123 (S'ᴴ * S') fun i => ξ ⬝ᵥ w788551 C.toPair y i := by
      intro ξ
      rw [w736457]
      congr 1
      funext j
      rw [dotProduct_sum]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    have w760975 : (S'ᴴ * S').IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S'
    rw [w365541 y hy (S'ᴴ * S') c hyS w760975 fun ξ _ => hξ ξ] at w992834
    rw [hy1, one_pow, mul_one, hΓ y hyS (S'ᴴ * S') c w760975 fun ξ _ => hξ ξ] at w627273
    have w437484 : Real.exp (-φ y) / w142498 (w372793 C.toPair y) < w455640 n
        (w080445 (v517720 (w372793 C.toPair y)) * w237570 (w788551 C.toPair y) (S'ᴴ * S') *
          w080445 (v517720 (w372793 C.toPair y))) := by
      rw [div_lt_iff₀ (w247376 y hyS)]
      linarith
    have hcont : Continuous fun t : ℝ => S'ᴴ * S' + t • (1 : Matrix (Fin C.R) (Fin C.R) ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have w765527 : ∀ᶠ t in 𝓝 (0 : ℝ),
        (Matrix.of (H y) * w237570 (w465629 C.toPair y) (S'ᴴ * S' + t • 1)).trace.re < n := by
      have : Continuous fun t : ℝ => (Matrix.of (H y) * w237570 (w465629 C.toPair y) (S'ᴴ * S' + t • 1)).trace.re :=
        Complex.continuous_re.comp ((continuous_const.matrix_mul
          (w797546.comp (continuous_const.prodMk hcont))).matrix_trace)
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using w992834)
    have w676865 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (-φ y) / w142498 (w372793 C.toPair y) < w455640 n
        (w080445 (v517720 (w372793 C.toPair y)) * w237570 (w788551 C.toPair y) (S'ᴴ * S' + t • 1) *
          w080445 (v517720 (w372793 C.toPair y))) := by
      have : Continuous fun t : ℝ => w455640 n (w080445 (v517720 (w372793 C.toPair y)) *
          w237570 (w788551 C.toPair y) (S'ᴴ * S' + t • 1) * w080445 (v517720 (w372793 C.toPair y))) :=
        w488276.comp ((continuous_const.matrix_mul
          (w797546.comp (continuous_const.prodMk hcont))).matrix_mul continuous_const)
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using w437484)
    have w000881 : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds (w765527.and w676865)
    obtain ⟨t, ⟨w817380, w754369⟩, ht⟩ := (w000881.and self_mem_nhdsWithin).exists
    refine ⟨S'ᴴ * S' + t • 1, w760975.add (w289102 Matrix.isHermitian_one t), ⟨t, ht, fun x => ?_⟩,
      w817380, w754369⟩
    have := w736457 S' x
    unfold w098123 at this
    have hx : 0 ≤ w142498 (S' *ᵥ x) := Finset.sum_nonneg fun _ _ => by positivity
    have hxx : (star x ⬝ᵥ x).re = w142498 x := by
      simp only [w142498, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul, hxx]
    linarith
  have w138843 : ∀ y ∈ S, ∀ h, w127933 C.toPair H φ y h → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S →
      w127933 C.toPair H φ (a • y) h := by
    rintro y ⟨hy, hy1⟩ h ⟨w592248, hΦ, hΓ⟩ a ha ⟨hay, -⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨w641150, w672845, hde⟩ := C.degrees
    have hsa : w465629 C.toPair (a • y) = fun i => a ^ C.e • w465629 C.toPair y i := by
      funext i l
      simp [w465629, w310208 (w641150 i l) a y, smul_eq_mul]
    have hwa : w788551 C.toPair (a • y) = fun i => a ^ (C.e + C.k) • w788551 C.toPair y i := by
      funext i l
      simp [w788551, w310208 (w672845 i l) a y, smul_eq_mul]
    have hua : w372793 C.toPair (a • y) = a ^ (C.k + 1) • w372793 C.toPair y := by
      funext l
      simp [w372793, w310208 (hde l) a y, smul_eq_mul]
    have hae : ∀ m : ℕ, ‖a ^ m‖ = 1 := fun m => by rw [norm_pow, ha, one_pow]
    have w627908 : Matrix.of (H (a • y)) = Matrix.of (H y) := by
      refine w990137 (hH _ hay).1 (hH y hy).1 fun V => ?_
      rw [← (hH _ hay).2, ← (hH y hy).2]
      have := ((w055743 y hy).2 (a⁻¹ • V)).2.2 a 0 ha0
      rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
      rw [this, (hH y hy).2, (hH y hy).2, w522873, norm_inv, ha, inv_one, one_pow, one_mul]
    have hφa : φ (a • y) = φ y := hsup.1.2 a y ha0
    refine ⟨w592248, ?_, ?_⟩
    · show (Matrix.of (H (a • y)) * w237570 (w465629 C.toPair (a • y)) h).trace.re < n
      rw [w627908, hsa, w196965 _ _ (hae _)]
      exact hΦ
    · show Real.exp (-φ (a • y)) / w142498 (w372793 C.toPair (a • y)) < w455640 n
        (w080445 (v517720 (w372793 C.toPair (a • y))) * w237570 (w788551 C.toPair (a • y)) h *
          w080445 (v517720 (w372793 C.toPair (a • y))))
      rw [hφa, hua, w473182 _ (hae _), w597480 _ (hae _), w124187, hae, one_pow, one_mul, hwa,
        w196965 _ _ (hae _)]
      exact hΓ
  obtain ⟨hc, w234599⟩ := w514494 w359596 (fun y hy => hy.2) _ hconv hopen w713276 w138843
  refine ⟨hc, fun y hy hy1 => ?_⟩
  have hyS : y ∈ S := ⟨hy, hy1⟩
  obtain ⟨w760975, ⟨m, hm, w592248⟩, hΦ, w451060⟩ := w234599 y hyS
  refine ⟨w704321 w760975 hm w592248, fun c _ hξ => ⟨?_, ?_⟩⟩
  · have w474137 : ∀ ξ : v506607 C.P, ξ ⬝ᵥ v517720 (w372793 C.toPair y) = 0 →
        w142498 (fun j => ξ ⬝ᵥ ∑ i, c j i • w788551 C.toPair y i) =
          w098123 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (hc i j))
            fun i => ξ ⬝ᵥ w788551 C.toPair y i := fun ξ w218222 => by
      have := hξ ξ (w041178 y hyS ξ w218222)
      simp only [w144612] at this
      exact this
    rw [w365541 y hy _ c hyS w760975 w474137]
    exact hΦ.le
  · have w474137 : ∀ ξ : v506607 C.P, ξ ⬝ᵥ v517720 (w372793 C.toPair y) = 0 →
        w142498 (fun j => ξ ⬝ᵥ ∑ i, c j i • w788551 C.toPair y i) =
          w098123 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (hc i j))
            fun i => ξ ⬝ᵥ w788551 C.toPair y i := fun ξ w218222 => by
      have := hξ ξ (w041178 y hyS ξ w218222)
      simp only [w144612] at this
      exact this
    rw [hΓ y hyS _ c w760975 w474137]
    rw [div_lt_iff₀ (w247376 y hyS)] at w451060
    linarith

end w439130.w772194.v795747
