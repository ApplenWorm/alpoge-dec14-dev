import P.M61363
import P.M04318
import P.M58051
import P.M35319
import P.M38597
import P.M20279
import P.M81619

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open w439130.w772194.w438592.w265599.w655506

namespace w439130.w772194

open w439130.w772194.w438592.w265599.w093113
open w439130.w772194.w438592.w265599.w111524
open w439130.w772194.w438592.w265599.w310281
open w439130.w772194.w438592.w265599.w647009
open w439130.w772194.w438592.w265599.w899588

private def w127933 {N R : ℕ} (n : ℕ) (H : v506607 N → Fin N → Fin N → ℂ)
    (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (φ : v506607 N → ℝ) (y : v506607 N)
    (c : Matrix (Fin R) (Fin R) ℂ) : Prop :=
  (∃ m > 0, ∀ x : v506607 R, m * w142498 x ≤ (star x ⬝ᵥ c *ᵥ x).re) ∧
  (Matrix.of (H y) * w237570 (fun i l => MvPolynomial.eval y (σ i l)) c).trace.re < n ∧
  Real.exp (-φ y) <
    w455640 n (w080445 y * w237570 (fun i l => MvPolynomial.eval y (σ i l)) c * w080445 y)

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


theorem w523919 : w265599 := by
  intro w501723 w740395 w819823 N n C δ φ hsup
  obtain ⟨w359596, ⟨R, e, σ, hhom, w477261⟩, w167635⟩ := w740395 N n C.toCone
  obtain ⟨⟨H, w069535, hH⟩, ⟨w277002, w055743⟩, -, -⟩ := w819823 N n C δ φ hsup.1
  set S : Set (v506607 N) := {y ∈ C.w715738 | w142498 y = 1} with w677583
  set s : v506607 N → Fin R → v506607 N := fun y i l => MvPolynomial.eval y (σ i l) with w039754
  have w953624 : ∀ y ∈ C.w715738, ∀ i, C.v864413 y (s y i) := fun y hy i =>
    (w477261 y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have w471291 : ∀ y ∈ C.w715738, Matrix.of (H y) *ᵥ y = 0 := by
    intro y hy
    refine w468291 ((hH y hy).1) fun V a => ?_
    have := ((w055743 y hy).2 V).2.2 1 a one_ne_zero
    rw [one_smul, one_smul, (hH y hy).2, (hH y hy).2] at this
    exact this
  have hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ w127933 n H σ φ y c} := by
    rintro y ⟨hy, hy1⟩ c₁ ⟨hh₁, ⟨m₁, hm₁, w876203⟩, hΦ₁, w517565⟩ c₂ ⟨hh₂, ⟨m₂, hm₂, w361160⟩, hΦ₂, w986421⟩ a b ha hb hab
    obtain ⟨V, hV⟩ := (w167635 y hy).2.1
    have w127074 : ∀ i, s y i ∈ Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → v506607 N)) :=
      fun i => (w167635 y hy).2.2.1 _ hV _ (w953624 y hy i)
    obtain ⟨U, M, w728376⟩ := w540299 hy1 w127074
    refine ⟨(w289102 hh₁ a).add (w289102 hh₂ b), ⟨a * m₁ + b * m₂, ?_, fun x => ?_⟩, ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · positivity
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hm₂
    · rw [w659372]
      nlinarith [mul_le_mul_of_nonneg_left (w876203 x) ha, mul_le_mul_of_nonneg_left (w361160 x) hb]
    · show (Matrix.of (H y) * w237570 (s y) (a • c₁ + b • c₂)).trace.re < n
      rw [w786372]
      have h1 : a * (Matrix.of (H y) * w237570 (s y) c₁).trace.re ≤ a * n := mul_le_mul_of_nonneg_left hΦ₁.le ha
      have h2 : b * (Matrix.of (H y) * w237570 (s y) c₂).trace.re ≤ b * n := mul_le_mul_of_nonneg_left hΦ₂.le hb
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hΦ₁ ha']
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hΦ₂
    · have hX : ∀ c : Matrix (Fin R) (Fin R) ℂ, c.IsHermitian → (∃ m > 0, ∀ x : v506607 R,
          m * w142498 x ≤ (star x ⬝ᵥ c *ᵥ x).re) → (Mᴴ * cᵀ * M).PosSemidef := by
        rintro c hc ⟨m, hm, w592248⟩
        exact (w704321 hc hm w592248).posSemidef.transpose.conjTranspose_mul_mul_same M
      have w101403 : ∀ c : Matrix (Fin R) (Fin R) ℂ, (Mᴴ * cᵀ * M).PosSemidef →
          w455640 n (w080445 y * w237570 (s y) c * w080445 y) =
            (Mᴴ * cᵀ * M).det.re * v376252 (N := N) (fun a l => U l a) := fun c hc => by
        rw [w728376 c, w329276 w501723 U hc]
      have hP₁ := hX c₁ hh₁ ⟨m₁, hm₁, w876203⟩
      have hP₂ := hX c₂ hh₂ ⟨m₂, hm₂, w361160⟩
      have w407714 := w101403 c₁ hP₁ ▸ w517565
      have w417705 := w101403 c₂ hP₂ ▸ w986421
      have w800877 : 0 ≤ (Mᴴ * c₁ᵀ * M).det.re := by
        have := hP₁.det_nonneg
        exact (Complex.nonneg_iff.1 this).1
      have hg : 0 < v376252 (N := N) (fun a l => U l a) := by
        by_contra hg
        push Not at hg
        have := mul_nonpos_of_nonneg_of_nonpos w800877 hg
        linarith [Real.exp_pos (-φ y)]
      have hsum : Mᴴ * (a • c₁ + b • c₂)ᵀ * M = ∑ i : Fin 2, ![a, b] i • ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M] i := by
        simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hlt := w513423 (n := n) Finset.univ ![a, b] ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M]
        (fun i _ => by fin_cases i <;> simp [ha, hb]) (by simp [hab])
        (fun i _ => by fin_cases i <;> simp [hP₁, hP₂]) (div_pos (Real.exp_pos (-φ y)) hg)
        (fun i _ => by
          fin_cases i
          · simpa using (div_lt_iff₀ hg).2 w407714
          · simpa using (div_lt_iff₀ hg).2 w417705)
      have w888126 : (Mᴴ * (a • c₁ + b • c₂)ᵀ * M).PosSemidef := hsum ▸ by
        simpa using (hP₁.smul ha).add (hP₂.smul hb)
      show Real.exp (-φ y) < w455640 n (w080445 y * w237570 (s y) (a • c₁ + b • c₂) * w080445 y)
      rw [w101403 _ w888126, hsum]
      exact (div_lt_iff₀ hg).1 hlt
  have hopen : ∀ y ∈ S, ∀ c, w127933 n H σ φ y c →
      ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → w127933 n H σ φ p.1 p.2 := by
    rintro y ⟨hy, hy1⟩ c ⟨⟨m, hm, w592248⟩, hΦ, hΓ⟩
    have w890153 : Continuous fun p : v506607 N × Matrix (Fin R) (Fin R) ℂ => s p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (σ i l)).comp continuous_fst
    have hF : Continuous fun p : v506607 N × Matrix (Fin R) (Fin R) ℂ => w237570 (s p.1) p.2 :=
      w797546.comp (w890153.prodMk continuous_snd)
    have hT : ∀ p ∈ {p : v506607 N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}, p.1 ∈ C.w715738 := fun p hp => hp.1
    have w169195 : ContinuousWithinAt (fun p : v506607 N × Matrix (Fin R) (Fin R) ℂ => Matrix.of (H p.1))
        {p | p.1 ∈ S} (y, c) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (y, c)) (w069535 y hy) continuous_fst.continuousWithinAt hT
    have w827775 : Continuous fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (q.1 * q.2).trace.re :=
      Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)
    have w769486 : ContinuousWithinAt (fun p : v506607 N × Matrix (Fin R) (Fin R) ℂ =>
        (Matrix.of (H p.1) * w237570 (s p.1) p.2).trace.re) {p | p.1 ∈ S} (y, c) :=
      ContinuousAt.comp_continuousWithinAt (x := (y, c))
        (f := fun p : v506607 N × Matrix (Fin R) (Fin R) ℂ =>
          ((Matrix.of (H p.1) : Matrix (Fin N) (Fin N) ℂ), w237570 (s p.1) p.2))
        w827775.continuousAt (w169195.prodMk hF.continuousWithinAt)
    have hφw : ContinuousWithinAt (fun p : v506607 N × Matrix (Fin R) (Fin R) ℂ => Real.exp (-φ p.1))
        {p | p.1 ∈ S} (y, c) := by
      have : ContinuousWithinAt φ C.w715738 y :=
        (hsup.1.1.continuousOn.mono fun z hz => hz.1) y hy
      exact (this.comp continuous_fst.continuousWithinAt hT).neg.rexp
    have w107990 : Continuous fun p : v506607 N × Matrix (Fin R) (Fin R) ℂ =>
        w455640 n (w080445 p.1 * w237570 (s p.1) p.2 * w080445 p.1) :=
      w488276.comp
        (((w552384.comp continuous_fst).matrix_mul hF).matrix_mul (w552384.comp continuous_fst))
    have h1 : ∀ᶠ p in 𝓝[{p : v506607 N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}] (y, c),
        (Matrix.of (H p.1) * w237570 (s p.1) p.2).trace.re < n :=
      w769486.eventually_lt continuousWithinAt_const hΦ
    have h2 : ∀ᶠ p in 𝓝[{p : v506607 N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}] (y, c),
        Real.exp (-φ p.1) < w455640 n (w080445 p.1 * w237570 (s p.1) p.2 * w080445 p.1) :=
      hφw.eventually_lt w107990.continuousWithinAt hΓ
    have h3 := (continuous_snd.tendsto (y, c)).eventually (w629243 hm w592248)
    have h12 := eventually_nhdsWithin_iff.1 (h1.and h2)
    filter_upwards [h12, h3] with p hp hp3 hpS
    exact ⟨⟨m / 2, by positivity, hp3⟩, (hp hpS).1, (hp hpS).2⟩
  have w713276 : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ w127933 n H σ φ y c := by
    rintro y ⟨hy, hy1⟩
    obtain ⟨V, hV, w622191, w903278⟩ := hsup.2 y hy
    have hVs : ∀ j, V j ∈ Submodule.span ℂ (Set.range (s y)) := fun j =>
      (w477261 y hy (V j)).1 (by simpa using hV.2.1 j.succ)
    choose Sc hSc using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hVs j)
    set S' : Matrix (Fin n) (Fin R) ℂ := Matrix.of Sc
    have hξ : ∀ ξ : v506607 N, ξ ⬝ᵥ y = 0 → w142498 (fun j => ξ ⬝ᵥ V j) = w098123 (S'ᴴ * S') fun i => ξ ⬝ᵥ s y i := by
      intro ξ _
      rw [w736457]
      congr 1
      funext j
      rw [← hSc j, dotProduct_sum]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have w760975 : (S'ᴴ * S').IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S'
    have w120671 := w504595 hy1 (hH y hy).1 (w471291 y hy) w760975 hξ
    have w782111 := w084883 w501723 hy1 w760975 hξ
    simp only [(hH y hy).2] at w622191
    rw [w120671] at w622191
    rw [hy1, one_pow, mul_one, w782111] at w903278
    have hcont : Continuous fun t : ℝ => S'ᴴ * S' + t • (1 : Matrix (Fin R) (Fin R) ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have w765527 : ∀ᶠ t in 𝓝 (0 : ℝ), (Matrix.of (H y) * w237570 (s y) (S'ᴴ * S' + t • 1)).trace.re < n := by
      have : Continuous fun t : ℝ => (Matrix.of (H y) * w237570 (s y) (S'ᴴ * S' + t • 1)).trace.re :=
        Complex.continuous_re.comp ((continuous_const.matrix_mul
          (w797546.comp (continuous_const.prodMk hcont))).matrix_trace)
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using w622191)
    have w676865 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (-φ y) <
        w455640 n (w080445 y * w237570 (s y) (S'ᴴ * S' + t • 1) * w080445 y) := by
      have : Continuous fun t : ℝ => w455640 n (w080445 y * w237570 (s y) (S'ᴴ * S' + t • 1) *
          w080445 y) :=
        w488276.comp ((continuous_const.matrix_mul
          (w797546.comp (continuous_const.prodMk hcont))).matrix_mul continuous_const)
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using w903278)
    have w000881 : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds (w765527.and w676865)
    obtain ⟨t, ⟨w817380, w754369⟩, ht⟩ := (w000881.and self_mem_nhdsWithin).exists
    refine ⟨S'ᴴ * S' + t • 1, w760975.add (w289102 Matrix.isHermitian_one t), ⟨t, ht, fun x => ?_⟩, w817380, w754369⟩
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
  have w138843 : ∀ y ∈ S, ∀ c, w127933 n H σ φ y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S →
      w127933 n H σ φ (a • y) c := by
    rintro y ⟨hy, hy1⟩ c ⟨w592248, hΦ, hΓ⟩ a ha ⟨hay, -⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have hsa : s (a • y) = fun i => a ^ e • s y i := by
      funext i l
      simp [s, w310208 (hhom i l) a y, smul_eq_mul]
    have hae : ‖a ^ e‖ = 1 := by rw [norm_pow, ha, one_pow]
    have w627908 : Matrix.of (H (a • y)) = Matrix.of (H y) := by
      refine w990137 (hH _ hay).1 (hH y hy).1 fun V => ?_
      rw [← (hH _ hay).2, ← (hH y hy).2]
      have := ((w055743 y hy).2 (a⁻¹ • V)).2.2 a 0 ha0
      rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
      rw [this, (hH y hy).2, (hH y hy).2, w522873, norm_inv, ha, inv_one, one_pow, one_mul]
    have hφa : φ (a • y) = φ y := hsup.1.2 a y ha0
    refine ⟨w592248, ?_, ?_⟩
    · show (Matrix.of (H (a • y)) * w237570 (s (a • y)) c).trace.re < n
      rw [w627908, hsa, w196965 _ _ hae]
      exact hΦ
    · show Real.exp (-φ (a • y)) < w455640 n (w080445 (a • y) * w237570 (s (a • y)) c * w080445 (a • y))
      rw [hφa, hsa, w196965 _ _ hae, w597480 _ ha]
      exact hΓ
  obtain ⟨c, hc⟩ := w514494 w359596 (fun y hy => hy.2) _ hconv hopen w713276 w138843
  refine ⟨R, e, σ, c, hhom, fun y hy hy1 => ?_⟩
  have hyS : y ∈ S := ⟨hy, hy1⟩
  obtain ⟨w760975, ⟨m, hm, w592248⟩, hΦ, hΓ⟩ := hc y hyS
  refine ⟨w953624 y hy, fun V hV => (w477261 y hy V).1 hV, w704321 w760975 hm w592248, fun b _ hξ => ⟨?_, ?_⟩⟩
  · have := w504595 hy1 (hH y hy).1 (w471291 y hy) w760975 hξ
    simp only [(hH y hy).2]
    rw [this]
    exact hΦ.le
  · rw [w084883 w501723 hy1 w760975 hξ]
    exact hΓ.le

end w439130.w772194
