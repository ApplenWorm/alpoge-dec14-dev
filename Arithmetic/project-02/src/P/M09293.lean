import P.M45309
import P.M24923

noncomputable section

namespace w439130.w705092.w303889

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open w541206 w742786
open w772194 (v506607 w142498)
open w541206 w742786
open w772194 (v506607 w142498)

namespace w106665

def v081207 {m : ℕ} (d : Fin m → ℝ) (ξ : v506607 m) : v506607 m := fun i => (d i : ℂ) * ξ i

lemma w066356 {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) (ξ : v506607 m) :
    v081207 d⁻¹ (v081207 d ξ) = ξ := by
  funext i; simp [v081207, hd i]

lemma w482060 {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) (ξ : v506607 m) :
    v081207 d (v081207 d⁻¹ ξ) = ξ := by
  funext i; simp [v081207, hd i]

lemma w005827 {m : ℕ} (d : Fin m → ℝ) : Differentiable ℂ (v081207 d) :=
  differentiable_pi.2 fun i => (differentiable_const _).mul (differentiable_apply i)

def w317785 {m : ℕ} (d : Fin m → ℝ) : v506607 m →ₗ[ℝ] v506607 m :=
  LinearMap.pi fun i => (d i • LinearMap.id).comp (LinearMap.proj i)

lemma w766387 {m : ℕ} (d : Fin m → ℝ) (ξ : v506607 m) : w317785 d ξ = v081207 d ξ := by
  funext i; simp [w317785, v081207, Complex.real_smul]

def w885182 {m : ℕ} (d : Fin m → ℝ) (hd : ∀ i, d i ≠ 0) : v506607 m ≃ₜ v506607 m where
  toFun := v081207 d
  invFun := v081207 d⁻¹
  left_inv := w066356 hd
  right_inv := w482060 hd
  continuous_toFun := (w005827 d).continuous
  continuous_invFun := (w005827 d⁻¹).continuous

def v675756 {X : Type} {m : ℕ} (U : w166840 X m) (d : Fin m → ℝ) : w166840 X m :=
  ⟨U.Ω, fun x => v081207 d (U.p x),
    MvPolynomial.aeval (fun i => MvPolynomial.C ((d i)⁻¹ : ℂ) * MvPolynomial.X i) U.Δ⟩

def w396367 (n : ℕ) (δ : ℝ) : Fin (n + 1) → ℝ := Fin.cons 1 fun _ => δ

lemma w625817 {n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (i : Fin (n + 1)) : w396367 n δ i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [w396367, hδ]

lemma w915952 {k m : ℕ} (g : Fin k → MvPolynomial (Fin m) ℂ) (P : MvPolynomial (Fin k) ℂ)
    (ξ : v506607 m) : MvPolynomial.eval ξ (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval ξ (g j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, MvPolynomial.eval_X]

lemma w993721 {X : Type} {m : ℕ} (U : w166840 X m) (d : Fin m → ℝ) (ξ : v506607 m) :
    MvPolynomial.eval ξ (v675756 U d).Δ = MvPolynomial.eval (v081207 d⁻¹ ξ) U.Δ := by
  rw [v675756, w915952]
  refine congrArg (fun v => MvPolynomial.eval v U.Δ) ?_
  funext i
  simp [v081207]

lemma w547860 {X : Type} {m : ℕ} (U : w166840 X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (ξ : v506607 m) : (v675756 U d).v288850 ξ = U.v288850 (v081207 d⁻¹ ξ) := by
  ext x
  simp only [w166840.v288850, v675756, mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [← h, w066356 hd]
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [h, w482060 hd]

lemma w395045 {X : Type} [TopologicalSpace X] {m : ℕ} (U : w166840 X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (hU : U.w169128) : (v675756 U d).w169128 := by
  obtain ⟨h0, h1, h2, h3⟩ := hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply h0
    apply MvPolynomial.funext
    intro η
    have := congrArg (MvPolynomial.eval (v081207 d η)) h
    rw [w993721, w066356 hd] at this
    simpa using this
  · intro x hx
    show MvPolynomial.eval (v081207 d (U.p x)) (v675756 U d).Δ ≠ 0
    rw [w993721, w066356 hd]
    exact h1 x hx
  · have := h2.homeomorph_comp (w885182 d hd)
    have hs : {ξ | MvPolynomial.eval ξ (v675756 U d).Δ ≠ 0} =
        (w885182 d hd).symm ⁻¹' {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, mem_preimage, w993721]
      rfl
    rw [hs]
    exact this
  · intro ξ
    rw [w547860 U hd]
    exact h3 _

lemma w970149 {X : Type} {n : ℕ} (U : w166840 X (n + 1)) (t : ℂ) (δ : ℝ) :
    ((v675756 U (w396367 n δ)).slice (Pi.single 0 t)).Ω = (U.slice (Pi.single 0 t)).Ω := by
  ext x
  simp [w166840.slice, v675756, v081207, w396367, Fin.succ_ne_zero]

lemma w141785 {X : Type} {n : ℕ} (U : w166840 X (n + 1)) (t : ℂ) (δ : ℝ) (x : X) :
    ((v675756 U (w396367 n δ)).slice (Pi.single 0 t)).p x =
      v081207 (fun _ => δ) ((U.slice (Pi.single 0 t)).p x) := by
  funext i
  simp [w166840.slice, v675756, v081207, w396367, Fin.tail]

lemma w783745 {X : Type} {n : ℕ} (V : w166840 X (n + 1)) (a : v506607 (n + 1)) (η : v506607 n) :
    MvPolynomial.eval η (V.slice a).Δ =
      MvPolynomial.eval (Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η) V.Δ := by
  simp only [w166840.slice]
  rw [w915952]
  refine congrArg (fun v => MvPolynomial.eval v V.Δ) ?_
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

lemma w852960 {X : Type} {n : ℕ} (U : w166840 X (n + 1)) (t : ℂ) {δ : ℝ} (hδ : δ ≠ 0)
    (h : (U.slice (Pi.single 0 t)).Δ ≠ 0) : ((v675756 U (w396367 n δ)).slice (Pi.single 0 t)).Δ ≠ 0 := by
  intro h0
  apply h
  apply MvPolynomial.funext
  intro η
  have := congrArg (MvPolynomial.eval (v081207 (fun _ => δ) η)) h0
  rw [w783745, w993721] at this
  rw [w783745]
  simp only [map_zero] at this ⊢
  convert this using 3
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [v081207, w396367, Fin.succ_ne_zero]
  · simp [v081207, w396367, hδ]

lemma w272169 {m : ℕ} (d : Fin m → ℝ) : LinearMap.det (w317785 d) = ∏ i, d i ^ 2 := by
  unfold w317785
  rw [LinearMap.det_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex, mul_one]

lemma w903852 {X : Type} [TopologicalSpace X] {m : ℕ} (V W : w166840 X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (w976298 : W.Ω = V.Ω) (hp : ∀ x, W.p x = v081207 d (V.p x)) {f : X → ℂ}
    (hf : V.w750543 f) : W.w750543 f := by
  intro O σ ⟨hO, w617200, hσ⟩
  have hS : V.w166675 (v081207 d ⁻¹' O) (σ ∘ v081207 d) := by
    refine ⟨hO.preimage (w005827 d).continuous,
      w617200.comp (w005827 d).continuous.continuousOn (fun η hη => hη), fun η hη => ?_⟩
    obtain ⟨h1, h2⟩ := hσ _ hη
    refine ⟨w976298 ▸ h1, ?_⟩
    rw [hp] at h2
    have h3 := congrArg (v081207 d⁻¹) h2
    simpa [Function.comp, w066356 hd] using h3
  have h := (hf _ _ hS).comp (w005827 d⁻¹).differentiableOn
    (fun ξ hξ => by simpa [Set.mem_preimage, w482060 hd] using hξ)
  refine h.congr fun ξ _ => ?_
  simp [Function.comp, w482060 hd]

lemma w680740 {X : Type} {m : ℕ} (V W : w166840 X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (w976298 : W.Ω = V.Ω) (hp : ∀ x, W.p x = v081207 d (V.p x)) (g : X → ℝ≥0∞) :
    W.v296260 g = ENNReal.ofReal |(LinearMap.det (w317785 d⁻¹))⁻¹| * V.v296260 g := by
  have w423081 : ∀ ξ, W.v288850 ξ = V.v288850 (v081207 d⁻¹ ξ) := by
    intro ξ; ext x
    simp only [w166840.v288850, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, w976298, hp]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2, w066356 hd]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, w482060 hd]⟩
  have hd' : ∀ i, (d⁻¹) i ≠ 0 := fun i => by simp [hd i]
  have w557112 : LinearMap.det (w317785 d⁻¹) ≠ 0 := by
    rw [w272169]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hd' i)
  set Φ : v506607 m → ℝ≥0∞ := fun η => ∑' x : V.v288850 η, g x with hΦ
  have h1 : W.v296260 g = ∫⁻ ξ, Φ (v081207 d⁻¹ ξ) := by
    unfold w166840.v296260; congr 1; funext ξ; rw [w423081 ξ]
  have h2 : ∫⁻ ξ, Φ (v081207 d⁻¹ ξ) =
      ∫⁻ η, Φ η ∂(Measure.map (w885182 d⁻¹ hd').toMeasurableEquiv volume) :=
    (lintegral_map_equiv Φ (w885182 d⁻¹ hd').toMeasurableEquiv).symm
  have h3 : Measure.map (w885182 d⁻¹ hd').toMeasurableEquiv (volume : Measure (v506607 m)) =
      Measure.map (w317785 d⁻¹) volume := by
    congr 1
  rw [h1, h2, h3, Measure.map_linearMap_addHaar_eq_smul_addHaar _ w557112, lintegral_smul_measure,
    smul_eq_mul]
  rfl

lemma w913475 (n : ℕ) (δ : ℝ) :
    LinearMap.det (w317785 (w396367 n δ)⁻¹) = LinearMap.det (w317785 (fun _ : Fin n => δ)⁻¹) := by
  rw [w272169, w272169, Fin.prod_univ_succ]
  simp [w396367]

variable {X : Type} [TopologicalSpace X] {m : ℕ}

lemma w384589 (l : v602443) {U : w166840 X m} (hU : U.w169128) (h : ℕ → X → ℝ≥0∞)
    (hc : ∀ j, ContinuousOn (h j) U.Ω) (H : X → ℝ≥0∞)
    (hH : ∀ x ∈ U.Ω, Tendsto (fun j => h j x) atTop (𝓝 (H x))) :
    U.v296260 H ≤ liminf (fun j => U.v296260 (h j)) atTop := by
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨-, -, -, hμ⟩ := (l.mass m X U hU).1
  obtain ⟨μ, -, -, w749115⟩ := hμ
  have hmeas : ∀ j, Measurable (U.Ω.domRestrict (h j)) := fun j => (hc j).domRestrict.measurable
  have w918774 : U.Ω.domRestrict H = fun x => liminf (fun j => h j x.1) atTop := by
    funext x; exact ((hH x.1 x.2).liminf_eq).symm
  have w403411 : Measurable (U.Ω.domRestrict H) := by
    rw [w918774]; exact Measurable.liminf hmeas
  rw [(w749115 H w403411).2]
  have hj : ∀ j, U.v296260 (h j) = ∫⁻ x, h j x.1 ∂μ := fun j => (w749115 _ (hmeas j)).2
  simp_rw [hj]
  have w990265 : (fun x : U.Ω => H x.1) = fun x => liminf (fun j => h j x.1) atTop := w918774
  rw [w990265]
  exact lintegral_liminf_le' fun j => (hmeas j).aemeasurable

lemma w255371 (l : v602443) {U : w166840 X m} (hU : U.w169128) (G : X → ℂ) (w : X → ℝ)
    (hG : ContinuousOn G U.Ω) (hw : ContinuousOn w U.Ω) (hw0 : ∀ x ∈ U.Ω, 0 < w x)
    (h : U.v296260 (fun x => ENNReal.ofReal (‖G x‖ ^ 2 * w x)) = 0) : ∀ x ∈ U.Ω, G x = 0 := by
  intro x hx
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨-, -, -, hμ⟩ := (l.mass m X U hU).1
  obtain ⟨μ, -, hpos, w749115⟩ := hμ
  have w783857 : ContinuousOn (fun x => ENNReal.ofReal (‖G x‖ ^ 2 * w x)) U.Ω :=
    ENNReal.continuous_ofReal.comp_continuousOn ((hG.norm.pow 2).mul hw)
  have hcont := w783857.domRestrict
  rw [(w749115 _ hcont.measurable).2] at h
  have h0 := (lintegral_eq_zero_iff hcont.measurable).1 h
  have h1 := (Continuous.ae_eq_iff_eq μ hcont continuous_const).1 h0
  have hx0 : ENNReal.ofReal (‖G x‖ ^ 2 * w x) = 0 := congrFun h1 ⟨x, hx⟩
  rw [ENNReal.ofReal_eq_zero] at hx0
  have hw1 := hw0 x hx
  have : ‖G x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖G x‖]
  have : ‖G x‖ = 0 := by nlinarith [norm_nonneg (G x)]
  exact norm_eq_zero.1 this

lemma w599539 {Y : Type} {k : ℕ} (V : w166840 Y k) {g g' : Y → ℝ≥0∞} (h : ∀ x ∈ V.Ω, g x ≤ g' x) :
    V.v296260 g ≤ V.v296260 g' :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => h x.1 x.2.1

lemma w159767 {Y : Type} {k : ℕ} (V : w166840 Y k) (a : ℝ≥0∞) (ha : a ≠ ⊤) (g : Y → ℝ≥0∞) :
    V.v296260 (fun x => a * g x) = a * V.v296260 g := by
  unfold w166840.v296260
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' a _ ha

end w106665

namespace w106665

variable {X : Type} [TopologicalSpace X]

lemma w783438 {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) : LinearMap.det (w317785 d) ≠ 0 := by
  have h : w317785 d ∘ₗ w317785 d⁻¹ = LinearMap.id :=
    LinearMap.ext fun ξ => by simp [w766387, w482060 hd]
  intro h0
  have := congrArg LinearMap.det h
  rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at this
  exact zero_ne_one this

lemma w584610 {k : ℕ} (v : v506607 k) : 0 ≤ w142498 v := Finset.sum_nonneg fun _ _ => by positivity

lemma w362753 (l : v602443) {k : ℕ} {U : w166840 X k} (hU : U.w169128) : U.w026923 U.α := by
  refine ⟨k + 1, (Fin.cons (fun _ : X => (1 : ℂ)) (fun (i : Fin k) (x : X) => U.p x i) :
    Fin (k + 1) → X → ℂ), ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (l.w998366 k X U hU).1 (MvPolynomial.C 1)
    · simpa using (l.w998366 k X U hU).1 (MvPolynomial.X j)
  · intro x _
    have h : w439130.w705092.v728589 (Fin.cons (fun _ : X => (1 : ℂ))
        (fun (i : Fin k) (x : X) => U.p x i) : Fin (k + 1) → X → ℂ) x = 1 + w142498 (U.p x) := by
      simp [w439130.w705092.v728589, w142498, Fin.sum_univ_succ]
    refine ⟨by rw [h]; linarith [w584610 (U.p x)], by rw [h]; rfl⟩

def v489123 {n : ℕ} (δ : ℝ) (ξ : v506607 (n + 1)) : ℝ := ((1 + w142498 (v081207 (w396367 n δ) ξ)) ^ 2)⁻¹

lemma w403267 (n : ℕ) (i : Fin (n + 1)) : Continuous fun δ : ℝ => w396367 n δ i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [w396367] using continuous_const
  · simpa [w396367] using continuous_id'

lemma w548398 (n : ℕ) : Continuous fun q : ℝ × v506607 (n + 1) => v489123 q.1 q.2 := by
  unfold v489123 w142498 v081207
  refine Continuous.inv₀ ?_ (fun q => ?_)
  · refine (continuous_const.add (continuous_finsetSum _ fun i _ => ?_)).pow 2
    exact ((Complex.continuous_ofReal.comp ((w403267 n i).comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd)).norm.pow 2
  · positivity

lemma w530569 {n : ℕ} (ξ : v506607 (n + 1)) : v489123 0 ξ = ((1 + ‖ξ 0‖ ^ 2) ^ 2)⁻¹ := by
  unfold v489123 w142498 v081207
  simp [Fin.sum_univ_succ, w396367]

lemma w026361 {n : ℕ} (ξ : v506607 (n + 1)) : v489123 1 ξ = ((1 + w142498 ξ) ^ 2)⁻¹ := by
  have : v081207 (w396367 n 1) ξ = ξ := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [v081207, w396367]
  rw [v489123, this]

lemma w576746 {n : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (ξ : v506607 (n + 1)) : v489123 1 ξ ≤ v489123 δ ξ := by
  rw [w026361]; unfold v489123
  have hle : w142498 (v081207 (w396367 n δ) ξ) ≤ w142498 ξ := by
    unfold w142498 v081207
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi : |w396367 n δ i| ≤ 1 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [w396367]
      · simp [w396367, abs_of_nonneg h0, h1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have := sq_nonneg ‖ξ i‖
    have h2 : |w396367 n δ i| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (w396367 n δ i)]
    nlinarith
  have := w584610 (v081207 (w396367 n δ) ξ)
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma w529570 {n : ℕ} (δ : ℝ) (ξ : v506607 (n + 1)) : 0 < v489123 δ ξ := by
  unfold v489123; have := w584610 (v081207 (w396367 n δ) ξ)
  positivity

lemma w093632 {Y : Type} {k : ℕ} (V : w166840 Y k) {ι : Type} [Fintype ι] (g : ι → Y → ℂ) (m : ℕ)
    (x : Y) : V.v434556 g 0 m x = ENNReal.ofReal (((1 + w142498 (V.p x)) ^ m)⁻¹) := by
  unfold w166840.v434556
  have := w584610 (V.p x)
  rw [neg_zero, ENNReal.rpow_zero, one_mul, ENNReal.ofReal_inv_of_pos (by positivity)]

lemma v467398 {Y : Type} {k : ℕ} (V : w166840 Y k) {ι : Type} [Fintype ι] (g : ι → Y → ℂ)
    (m : ℕ) (x : Y) : V.v434556 g 0 m x ≤ 1 := by
  rw [w093632]
  have := w584610 (V.p x)
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))

lemma w242095 (z : ℂ) (w : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal w = ENNReal.ofReal (‖z‖ ^ 2 * w) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma w872195 {a : ℝ} (ha : 0 < a) : Real.exp (-(2 * Real.log a)) = (a ^ 2)⁻¹ := by
  rw [Real.exp_neg, show 2 * Real.log a = Real.log (a ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)]

lemma v791119 (x : v938478) {n : ℕ} {U : w166840 X (n + 1)} (t : ℂ) (hU : U.w169128)
    (hΔ : (U.slice (Pi.single 0 t)).Δ ≠ 0) (f : X → ℂ) (hf : f ∈ (U.slice (Pi.single 0 t)).v179057 0) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ F, U.w750543 F ∧ (∀ x ∉ U.Ω, F x = 0) ∧
      EqOn F f (U.slice (Pi.single 0 t)).Ω ∧
      U.v296260 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * v489123 δ (U.p x))) ≤ K := by
  obtain ⟨C, hC⟩ := x n
  obtain ⟨hfh, w029106, hfm⟩ := hf
  have w240451 : (U.slice (Pi.single 0 t)).v296260 (fun x => ‖f x‖ₑ ^ 2) < ⊤ := by
    simpa using hfm
  refine ⟨C * ENNReal.ofReal (1 + w142498 (Pi.single 0 t : v506607 (n + 1))) *
    (U.slice (Pi.single 0 t)).v296260 (fun x => ‖f x‖ₑ ^ 2), ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) w240451.ne
  intro δ hδ hδ1
  have hd : ∀ i, w396367 n δ i ≠ 0 := w625817 hδ.ne'
  have hd' : ∀ _ : Fin n, δ ≠ 0 := fun _ => hδ.ne'
  have hVs : (v675756 U (w396367 n δ)).w169128 := w395045 U hd hU
  have w335354 : ((v675756 U (w396367 n δ)).slice (Pi.single 0 t)).Δ ≠ 0 := w852960 U t hδ.ne' hΔ
  have hmem : f ∈ ((v675756 U (w396367 n δ)).slice (Pi.single 0 t)).v124024
      (((v675756 U (w396367 n δ)).slice (Pi.single 0 t)).v434556 (fun i : Empty => i.elim) 0 1) := by
    refine ⟨w903852 _ _ hd' (w970149 U t δ) (w141785 U t δ) hfh, ?_, ?_⟩
    · intro x hx; exact w029106 x (by rwa [w970149] at hx)
    · rw [w680740 (U.slice (Pi.single 0 t)) _ hd' (w970149 U t δ) (w141785 U t δ)]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (w599539 _ fun x _ => ?_) w240451)
      calc ‖f x‖ₑ ^ 2 *
            ((v675756 U (w396367 n δ)).slice (Pi.single 0 t)).v434556 (fun i : Empty => i.elim) 0 1 x
          ≤ ‖f x‖ₑ ^ 2 * 1 := by gcongr; exact v467398 _ _ _ _
        _ = ‖f x‖ₑ ^ 2 := mul_one _
  obtain ⟨F, hF, w839783, w172889⟩ := hC X (v675756 U (w396367 n δ)) (Pi.single 0 t) Empty (fun i => i.elim) 0 1
    hVs w335354 (fun i => i.elim) le_rfl le_rfl f hmem
  refine ⟨F, ?_, hF.2.1, ?_, ?_⟩
  · exact w903852 (v675756 U (w396367 n δ)) U (d := (w396367 n δ)⁻¹) (fun i => inv_ne_zero (hd i)) rfl
      (fun x => (w066356 hd _).symm) hF.1
  · intro x hx; exact w839783 (by rwa [w970149])
  · rw [w680740 U (v675756 U (w396367 n δ)) hd rfl (fun x => rfl),
      w680740 (U.slice (Pi.single 0 t)) _ hd' (w970149 U t δ) (w141785 U t δ), w913475] at w172889
    have w336326 : ENNReal.ofReal |(LinearMap.det (w317785 (fun _ : Fin n => δ)⁻¹))⁻¹| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact abs_pos.2 (inv_ne_zero (w783438 fun i => inv_ne_zero (hd' i)))
    have hint : U.v296260 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * v489123 δ (U.p x))) =
        U.v296260 (fun x => ‖F x‖ₑ ^ 2 *
          (v675756 U (w396367 n δ)).v434556 (fun i : Empty => i.elim) 0 (1 + 1) x) := by
      congr 1; funext x; rw [w093632, w242095]; rfl
    rw [hint]
    refine (ENNReal.mul_le_mul_iff_right w336326 ENNReal.ofReal_ne_top).1 (w172889.trans ?_)
    rw [mul_left_comm]
    gcongr
    refine w599539 _ fun x _ => ?_
    calc ‖f x‖ₑ ^ 2 * ((v675756 U (w396367 n δ)).slice (Pi.single 0 t)).v434556 (fun i : Empty => i.elim) 0 1 x
        ≤ ‖f x‖ₑ ^ 2 * 1 := by gcongr; exact v467398 _ _ _ _
      _ = ‖f x‖ₑ ^ 2 := mul_one _


lemma v044035 : w156229 := by
  intro l x n X _ U t hU hΔ f hf
  obtain ⟨K, hK, w424931⟩ := v791119 x t hU hΔ f hf
  have hδ : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]⟩
  choose w821864 w023467 hF0 w839783 w115941 using fun k : ℕ => w424931 _ (hδ k).1 (hδ k).2
  have w738369 : ContinuousOn U.p U.Ω := (l.w793227 _ X U hU).1
  have w211247 : ∀ δ, ContinuousOn (fun x => v489123 δ (U.p x)) U.Ω := fun δ =>
    ((w548398 n).comp (continuous_const.prodMk continuous_id)).comp_continuousOn w738369
  let φ : X → ℝ := (2 : ℝ) • U.α
  have w123776 : U.w021741 φ := Submodule.smul_mem _ _ (Submodule.subset_span (w362753 l hU))
  obtain ⟨hfin, -⟩ := (l.w329465 _ X U hU).2 φ w123776
  have w354342 : ∀ x, Real.exp (-φ x) = v489123 1 (U.p x) := fun x => by
    have := w584610 (U.p x)
    rw [w026361]
    exact w872195 (by positivity)
  have w658719 : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) U.Ω := by
    simp_rw [w354342]; exact ENNReal.continuous_ofReal.comp_continuousOn (w211247 1)
  have w245269 : ∀ v ∈ Submodule.span ℂ (U.v179057 φ), v ∈ U.v179057 φ := by
    intro v w573381
    have h1 := (l.mass _ X U hU).2.1 _ w658719
    have h2 : v ∈ (Submodule.span ℂ (U.v124024 fun x => ENNReal.ofReal (Real.exp (-φ x))) :
      Set (X → ℂ)) := w573381
    rw [h1] at h2; exact h2
  have w177548 : ∀ F : X → ℂ, U.v296260 (fun x => ‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      U.v296260 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * v489123 1 (U.p x))) := fun F => by
    congr 1; funext x; rw [w354342, w242095]
  have w399561 : ∀ (k : ℕ) (F : X → ℂ), U.v296260 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * v489123 1 (U.p x))) ≤
      U.v296260 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * v489123 (1 / ((k : ℝ) + 1)) (U.p x))) := fun k F =>
    w599539 _ fun x _ => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (w576746 (hδ k).1.le (hδ k).2 _) (sq_nonneg _))
  have w102697 : ∀ k, w821864 k ∈ Submodule.span ℂ (U.v179057 φ) := fun k =>
    Submodule.subset_span ⟨w023467 k, hF0 k, by
      rw [w177548]; exact lt_of_le_of_lt ((w399561 k _).trans (w115941 k)) hK.lt_top⟩
  let B := Module.finBasis ℂ (Submodule.span ℂ (U.v179057 φ))
  let G : (Fin (Module.finrank ℂ (Submodule.span ℂ (U.v179057 φ))) → ℂ) → X → ℂ :=
    fun c x => ∑ i, c i * (B i : X → ℂ) x
  have w297803 : ∀ c, G c = ((B.equivFun.symm c : Submodule.span ℂ (U.v179057 φ)) : X → ℂ) := by
    intro c; funext x; simp [G, Module.Basis.equivFun_symm_apply, Finset.sum_apply]
  have w082127 : ∀ c, G c ∈ U.v179057 φ := fun c => w297803 c ▸ w245269 _ (B.equivFun.symm c).2
  have w767837 : ∀ c, ContinuousOn (G c) U.Ω := fun c =>
    (l.w793227 _ X U hU).2.2.2.2.2.1 _ (w082127 c).1
  have w860779 : ∀ x, Continuous fun c => G c x := fun x =>
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have w752929 : ∀ c δ, ContinuousOn (fun x => ENNReal.ofReal (‖G c x‖ ^ 2 * v489123 δ (U.p x))) U.Ω :=
    fun c δ => ENNReal.continuous_ofReal.comp_continuousOn (((w767837 c).norm.pow 2).mul (w211247 δ))
  let cF : ℕ → Fin (Module.finrank ℂ (Submodule.span ℂ (U.v179057 φ))) → ℂ :=
    fun k => B.equivFun ⟨w821864 k, w102697 k⟩
  have w927910 : ∀ k, G (cF k) = w821864 k := by intro k; rw [w297803]; simp [cF]
  let w487940 : (Fin (Module.finrank ℂ (Submodule.span ℂ (U.v179057 φ))) → ℂ) → ℝ≥0∞ :=
    fun c => U.v296260 fun x => ENNReal.ofReal (‖G c x‖ ^ 2 * v489123 1 (U.p x))
  have w523360 : ∀ k, w487940 (cF k) ≤ K := fun k => by
    simp only [w487940]; rw [w927910]; exact (w399561 k _).trans (w115941 k)
  have w321477 : ∀ (r : ℝ) c, w487940 ((r : ℂ) • c) = ENNReal.ofReal (r ^ 2) * w487940 c := by
    intro r c
    simp only [w487940]
    rw [← w159767 _ _ ENNReal.ofReal_ne_top]
    congr 1; funext x
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    have : G ((r : ℂ) • c) x = r * G c x := by
      simp only [G, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]
  have w688041 : ∀ c, (∀ x ∈ U.Ω, G c x = 0) → c = 0 := by
    intro c hc
    have h0 : G c = 0 := funext fun x => by
      by_cases hx : x ∈ U.Ω
      · exact hc x hx
      · exact (w082127 c).2.1 x hx
    rw [w297803] at h0
    have : B.equivFun.symm c = 0 := Subtype.ext h0
    have h3 := congrArg B.equivFun this
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h3
  have w800715 : ∃ lam > (0 : ℝ), ∀ u ∈ sphere (0 : Fin (Module.finrank ℂ
      (Submodule.span ℂ (U.v179057 φ))) → ℂ) 1, ENNReal.ofReal lam ≤ w487940 u := by
    by_contra hcon
    push Not at hcon
    choose u hu hlt using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨u0, hu0, ψ, hψ, hlim⟩ := (isCompact_sphere _ 1).tendsto_subseq hu
    have w574495 := w384589 l hU (fun j x => ENNReal.ofReal (‖G (u (ψ j)) x‖ ^ 2 * v489123 1 (U.p x)))
      (fun j => w752929 _ 1) (fun x => ENNReal.ofReal (‖G u0 x‖ ^ 2 * v489123 1 (U.p x)))
      (fun x _ => ENNReal.tendsto_ofReal
        (((((w860779 x).tendsto u0).comp hlim).norm.pow 2).mul_const _))
    have hz : w487940 u0 = 0 := by
      refine le_antisymm ?_ bot_le
      refine ge_of_tendsto' (f := fun J : ℕ => ENNReal.ofReal (1 / ((J : ℝ) + 1)))
        (by simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) fun J => ?_
      refine w574495.trans (Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_))
      filter_upwards [Filter.eventually_ge_atTop J] with j hj
      refine (hlt (ψ j)).le.trans (ENNReal.ofReal_le_ofReal ?_)
      have : (J : ℝ) ≤ ψ j := by exact_mod_cast hj.trans (hψ.id_le j)
      gcongr
    have h0 := w688041 u0 (w255371 l hU (G u0) (fun x => v489123 1 (U.p x)) (w767837 u0) (w211247 1)
      (fun x _ => w529570 _ _) hz)
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu0
    exact zero_ne_one hu0
  obtain ⟨lam, w605702, w899916⟩ := w800715
  have w700477 : ∀ k, cF k ∈ closedBall (0 : Fin (Module.finrank ℂ
      (Submodule.span ℂ (U.v179057 φ))) → ℂ) (Real.sqrt (K.toReal / lam)) := by
    intro k
    rw [mem_closedBall_zero_iff]
    by_cases h0 : cF k = 0
    · rw [h0, norm_zero]; exact Real.sqrt_nonneg _
    have hn : 0 < ‖cF k‖ := norm_pos_iff.2 h0
    have hu : ((‖cF k‖⁻¹ : ℝ) : ℂ) • cF k ∈ sphere (0 : Fin (Module.finrank ℂ
        (Submodule.span ℂ (U.v179057 φ))) → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ hn.ne']
    have h1 := (w899916 _ hu).trans_eq (w321477 _ _)
    have h2 : ENNReal.ofReal lam ≤ ENNReal.ofReal (‖cF k‖⁻¹ ^ 2 * K.toReal) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK]
      gcongr
      exact w523360 k
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    rw [Real.le_sqrt' hn, le_div_iff₀ w605702]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖cF k‖)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul] at h3
    linarith
  obtain ⟨c0, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall w700477
  refine ⟨G c0, ⟨(w082127 c0).1, (w082127 c0).2.1, ?_⟩, ?_⟩
  · have w797745 : ∀ ξ : v506607 (n + 1), Tendsto (fun j => v489123 (1 / ((ψ j : ℝ) + 1)) ξ) atTop
        (𝓝 (v489123 0 ξ)) := fun ξ =>
      (((w548398 n).comp (continuous_id.prodMk continuous_const)).tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    have w574495 := w384589 l hU
      (fun j x => ENNReal.ofReal (‖G (cF (ψ j)) x‖ ^ 2 * v489123 (1 / ((ψ j : ℝ) + 1)) (U.p x)))
      (fun j => w752929 _ _) (fun x => ENNReal.ofReal (‖G c0 x‖ ^ 2 * v489123 0 (U.p x)))
      (fun x _ => ENNReal.tendsto_ofReal
        (((((w860779 x).tendsto c0).comp hlim).norm.pow 2).mul (w797745 (U.p x))))
    have hle : U.v296260 (fun x => ENNReal.ofReal (‖G c0 x‖ ^ 2 * v489123 0 (U.p x))) ≤ K :=
      w574495.trans (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun j => by
        simp only [w927910]; exact w115941 (ψ j)))
    refine lt_of_eq_of_lt ?_ (hle.trans_lt hK.lt_top)
    congr 1; funext x
    dsimp only
    rw [w530569, ← w242095, w872195 (by positivity)]
  · intro x hx
    have h1 : Tendsto (fun j => G (cF (ψ j)) x) atTop (𝓝 (G c0 x)) :=
      ((w860779 x).tendsto c0).comp hlim
    have h2 : (fun j => G (cF (ψ j)) x) = fun _ => f x := funext fun j => by
      rw [w927910]; exact w839783 _ hx
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm

end w106665

theorem w106665 : w156229 := by
  open w106665 in exact v044035

end w439130.w705092.w303889
