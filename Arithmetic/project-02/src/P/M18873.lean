import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)


namespace w306589

variable {X : Type} {n : ℕ}

theorem w635371 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem w446735 {ι : Type} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ w142498 v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem w811651 [TopologicalSpace X] (U : w166840 X n) {f g : X → ℂ}
    (hfg : ∀ x ∈ U.Ω, f x = g x) (hf : U.w750543 f) :
    U.w750543 g := by
  intro O σ hσ
  refine (hf O σ hσ).congr ?_
  intro ξ hξ
  exact (hfg _ (hσ.2.2 ξ hξ).1).symm

theorem w772980 [TopologicalSpace X] (U : w166840 X n) {f g : X → ℂ} (hf : U.w750543 f)
    (hg : U.w750543 g) : U.w750543 (f * g) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

theorem w244508 [TopologicalSpace X] (U : w166840 X n) (c : ℂ) : U.w750543 fun _ => c :=
  fun _ _ _ => differentiableOn_const c

def w999897 [TopologicalSpace X] (U : w166840 X n) : Submodule ℂ (X → ℂ) where
  carrier := {f | U.w750543 f ∧ ∀ x ∉ U.Ω, f x = 0}
  add_mem' := fun {f g} hf hg =>
    ⟨fun O σ hσ => (hf.1 O σ hσ).add (hg.1 O σ hσ), fun x hx => by
      simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl⟩
  smul_mem' := fun c {f} hf =>
    ⟨fun O σ hσ => (hf.1 O σ hσ).const_smul c, fun x hx => by simp [hf.2 x hx]⟩

theorem w922756 (U : w166840 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x = g' x) :
    U.v296260 g = U.v296260 g' := by
  unfold w166840.v296260
  congr 1
  funext ξ
  exact tsum_congr fun x => h x x.2.1

theorem w599539 (U : w166840 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.v296260 g ≤ U.v296260 g' :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => h x x.2.1

theorem w159767 (U : w166840 X n) (c : ℝ≥0∞) (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    U.v296260 (fun x => c * g x) = c * U.v296260 g := by
  unfold w166840.v296260
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' c _ hc

theorem w597906 [TopologicalSpace X] (U : w166840 X n) {w w' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, w x = w' x) :
    U.v124024 w = U.v124024 w' := by
  ext f
  simp only [w166840.v124024, Set.mem_ofPred_eq]
  rw [w922756 U (g' := fun x => ‖f x‖ₑ ^ 2 * w' x) (fun x hx => by rw [h x hx])]

theorem w242095 (z : ℂ) (t : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp t) = ENNReal.ofReal (‖z‖ ^ 2 * Real.exp t) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem w093632 {ι : Type} [Fintype ι] (V : w166840 X n) (W : ι → X → ℂ) (B : X → ℝ)
    (k : ℕ) (x : X)    (hpos : 0 < v728589 W x) (hB : B x = Real.log (v728589 W x)) :
    V.v434556 W 1 k x = ENNReal.ofReal (Real.exp (-(B + (k : ℝ) • V.α) x)) := by
  have ht : 0 < 1 + w142498 (V.p x) := by linarith [w635371 (V.p x)]
  simp only [w166840.v434556, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w166840.α, hB]
  rw [ENNReal.rpow_neg_one, ← ENNReal.ofReal_inv_of_pos hpos, ← Real.log_pow, ← Real.log_mul
    hpos.ne' (pow_pos ht k).ne', Real.exp_neg, Real.exp_log (mul_pos hpos (pow_pos ht k)), mul_inv,
    ENNReal.ofReal_mul (inv_nonneg.2 hpos.le)]

variable [TopologicalSpace X]

theorem w071463 (U : w166840 X n) {h g : X → ℂ} {φ : X → ℝ} (hh : U.w750543 h)
    (hle : ∀ x ∈ U.Ω, ‖h x‖ ^ 2 ≤ 1 + w142498 (U.p x)) (hg : g ∈ U.v179057 φ) :
    h * g ∈ U.v179057 (φ + U.α) := by
  obtain ⟨hgh, hg0, hgm⟩ := hg
  refine ⟨w772980 U hh hgh, fun x hx => by simp [hg0 x hx],
    lt_of_le_of_lt (w599539 U fun x hx => ?_) hgm⟩
  have hpos : 0 < 1 + w142498 (U.p x) := by linarith [w635371 (U.p x)]
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [w242095, w242095]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Real.exp (-(φ x + U.α x)) = Real.exp (-φ x) / (1 + w142498 (U.p x)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (U.α x), w166840.α, Real.exp_log hpos]
    ring
  rw [e, norm_mul, mul_pow]
  calc ‖h x‖ ^ 2 * ‖g x‖ ^ 2 * (Real.exp (-φ x) / (1 + w142498 (U.p x)))
      = (‖h x‖ ^ 2 / (1 + w142498 (U.p x))) * (‖g x‖ ^ 2 * Real.exp (-φ x)) := by ring
    _ ≤ 1 * (‖g x‖ ^ 2 * Real.exp (-φ x)) :=
        mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (hle x hx) hpos.le) (by positivity)
    _ = ‖g x‖ ^ 2 * Real.exp (-φ x) := one_mul _

theorem w809105 (l : v602443) (U : w166840 X n) (hU : U.w169128) (i : Fin n) :
    U.w750543 fun x => U.p x i := by
  have := ((l.w998366 n X U hU).1 (MvPolynomial.X i)).1
  simpa using this

theorem w056267 (l : v602443) (U : w166840 X n) (hU : U.w169128) {B : X → ℝ} (hB : U.w026923 B)
    (c : ℝ) :
    U.w021741 (B + c • U.α) :=
  Submodule.add_mem _ (Submodule.subset_span hB)
    (Submodule.smul_mem _ c (Submodule.subset_span (l.w998366 n X U hU).2.2.2.2.2.2.1))

theorem w102741 (l : v602443) (U : w166840 X n) (hU : U.w169128) {φ : X → ℝ}
    (hφ : U.w021741 φ) :
    ContinuousOn φ U.Ω :=
  ((l.w998366 n X U hU).2.2.2.2.2.2.2.2 φ hφ).1

theorem w425074 (l : v602443) (U : w166840 X n) (hU : U.w169128) {f : X → ℂ} (hf : U.w750543 f)
    {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) :
    ContinuousOn (fun x => ‖f x‖ ^ 2 * Real.exp (-φ x)) U.Ω :=
  ((((l.w793227 n X U hU).2.2.2.2.2.1 f hf).norm).pow 2).mul
    (Real.continuous_exp.comp_continuousOn hφ.neg)

theorem w437868 (l : v602443) (U : w166840 X n) (hU : U.w169128) {φ : X → ℝ}
    (hφ : U.w021741 φ) :
    (Submodule.span ℂ (U.v179057 φ) : Set (X → ℂ)) = U.v179057 φ :=
  (l.mass n X U hU).2.1 _ (ENNReal.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn (w102741 l U hU hφ).neg))

theorem w869252 (l : v602443) (U : w166840 X n) (hU : U.w169128) {φ : X → ℝ}
    (hφ : U.w021741 φ) (f : X → ℂ) :
    f ∈ Submodule.span ℂ (U.v179057 φ) ↔ f ∈ U.v179057 φ := by
  rw [← SetLike.mem_coe, w437868 l U hU hφ]

theorem w876153 (l : v602443) (U : w166840 X n) (hU : U.w169128) {ι : Type} (s : Finset ι)
    (F : ι → X → ℝ) (hF : ∀ i, ContinuousOn (F i) U.Ω) :
    U.v296260 (fun x => ∑ i ∈ s, ENNReal.ofReal (F i x)) =
      ∑ i ∈ s, U.v296260 fun x => ENNReal.ofReal (F i x) := by
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hμ⟩ := (l.mass n X U hU).1.2.2.2
  have hm : ∀ i, Measurable (U.Ω.domRestrict fun x => ENNReal.ofReal (F i x)) := fun i =>
    (continuousOn_iff_continuous_domRestrict.1
      (ENNReal.continuous_ofReal.comp_continuousOn (hF i))).measurable
  have hms : Measurable (U.Ω.domRestrict fun x => ∑ i ∈ s, ENNReal.ofReal (F i x)) := by
    have := Finset.measurable_sum s (fun i _ => hm i)
    convert this using 1
    funext x
    simp [Set.domRestrict_apply]
  rw [(hμ _ hms).2]
  simp only [fun i => (hμ _ (hm i)).2]
  exact lintegral_finsetSum s fun i _ => hm i

theorem w869276 (l : v602443) (U : w166840 X n) (hU : U.w169128) {φ : X → ℝ} (hφ : U.w021741 φ)
    {g : X → ℂ} (hg : U.w750543 g) (hg0 : ∀ x ∉ U.Ω, g x = 0) (h1 : g ∈ U.v179057 (φ + U.α))
    (hp : ∀ i, (fun x => U.p x i * g x) ∈ U.v179057 (φ + U.α)) : g ∈ U.v179057 φ := by
  refine ⟨hg, hg0, ?_⟩
  have hα : ContinuousOn (φ + U.α) U.Ω := w102741 l U hU
    (Submodule.add_mem _ hφ (Submodule.subset_span (l.w998366 n X U hU).2.2.2.2.2.2.1))
  let F : Option (Fin n) → X → ℝ := fun i x =>
    ‖Option.elim i (g x) (fun j => U.p x j * g x)‖ ^ 2 * Real.exp (-(φ + U.α) x)
  have hF : ∀ i, ContinuousOn (F i) U.Ω := by
    intro i
    cases i with
    | none => exact w425074 l U hU hg hα
    | some j => exact w425074 l U hU (w772980 U (w809105 l U hU j) hg) hα
  have heq : U.v296260 (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      U.v296260 (fun x => ∑ i ∈ Finset.univ, ENNReal.ofReal (F i x)) := by
    congr 1
    funext x
    have hpos : 0 < 1 + w142498 (U.p x) := by linarith [w635371 (U.p x)]
    rw [w242095, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    congr 1
    have e : Real.exp (-(φ x + U.α x)) = Real.exp (-φ x) / (1 + w142498 (U.p x)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (U.α x), w166840.α, Real.exp_log hpos]
      ring
    have hs : ∑ j, ‖U.p x j‖ ^ 2 = w142498 (U.p x) := rfl
    simp only [F, Fintype.sum_option, Option.elim_none, Option.elim_some, norm_mul, mul_pow,
      Pi.add_apply, e]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hs]
    field_simp
  rw [heq, w876153 l U hU _ F hF]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  cases i with
  | none => exact lt_of_eq_of_lt (congrArg U.v296260 (funext fun x => (w242095 _ _).symm)) h1.2.2
  | some j =>
    exact lt_of_eq_of_lt (congrArg U.v296260 (funext fun x => (w242095 _ _).symm)) (hp j).2.2

theorem w343256 (l : v602443) (U : w166840 X (n + 1)) (hU : U.w169128) (a : v506607 (n + 1))
    (ha : (U.slice a).Δ ≠ 0) {B : X → ℝ} (m : ℕ) {F : X → ℂ}
    (hF : F ∈ U.v179057 (B + ((m + 1 : ℕ) : ℝ) • U.α))
    (w749115 : (U.slice a).v296260 (fun x => ‖F x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
        ENNReal.ofReal (1 + w142498 ((U.slice a).p x))) < ⊤) :
    (U.slice a).Ω.indicator F ∈ (U.slice a).v179057 (B + (m : ℝ) • (U.slice a).α) := by
  have w285604 := (l.slice n X U hU).2 a ha
  refine ⟨w811651 _ (fun x hx => (Set.indicator_of_mem hx F).symm) (w285604.2.2.1 F hF.1),
    fun x hx => Set.indicator_of_notMem hx F, ?_⟩
  obtain ⟨C, hC⟩ := w285604.2.2.2.2.2.1
  refine lt_of_le_of_lt (w599539 _ (g' := fun x => ENNReal.ofReal (Real.exp ((m + 1) * C)) *
    (‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
      ENNReal.ofReal (1 + w142498 ((U.slice a).p x)))) fun x hx => ?_) ?_
  · rw [Set.indicator_of_mem hx, w242095]
    have w316332 : ENNReal.ofReal (Real.exp ((m + 1) * C) * ((‖F x‖ ^ 2 *
        Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) * (1 + w142498 ((U.slice a).p x)))) =
        ENNReal.ofReal (Real.exp ((m + 1) * C)) * (‖F x‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
            ENNReal.ofReal (1 + w142498 ((U.slice a).p x))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), w242095]
    rw [← w316332]
    apply ENNReal.ofReal_le_ofReal
    have w660189 := hC x hx
    have ht : 0 < 1 + w142498 ((U.slice a).p x) := by linarith [w635371 ((U.slice a).p x)]
    have w459056 : 1 + w142498 ((U.slice a).p x) = Real.exp ((U.slice a).α x) := (Real.exp_log ht).symm
    rw [w459056]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    have w354342 : Real.exp (-(B x + m * (U.slice a).α x)) ≤ Real.exp (((m : ℝ) + 1) * C +
        (-(B x + ((m : ℝ) + 1) * U.α x) + (U.slice a).α x)) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left w660189 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    rw [Real.exp_add, Real.exp_add] at w354342
    calc _ ≤ ‖F x‖ ^ 2 * (Real.exp (((m : ℝ) + 1) * C) *
          (Real.exp (-(B x + ((m : ℝ) + 1) * U.α x)) * Real.exp ((U.slice a).α x))) :=
        mul_le_mul_of_nonneg_left w354342 (by positivity)
      _ = _ := by ring
  · rw [w159767 _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top w749115

theorem w518013 (ext : v938478) (U : w166840 X (n + 1)) (hU : U.w169128) (a : v506607 (n + 1))
    (ha : (U.slice a).Δ ≠ 0) {r : ℕ} (W : Fin r → X → ℂ) (w939007 : ∀ i, U.w418478 (W i))
    {B : X → ℝ} (hW : ∀ x ∈ U.Ω, 0 < v728589 W x ∧ B x = Real.log (v728589 W x)) (m : ℕ)
    (hm : 1 ≤ m)
    {f : X → ℂ} (hf : f ∈ (U.slice a).v179057 (B + (m : ℝ) • (U.slice a).α)) :
    ∃ F ∈ U.v179057 (B + ((m + 1 : ℕ) : ℝ) • U.α), (U.slice a).Ω.indicator F = f := by
  obtain ⟨C, hC⟩ := ext n
  have hf' : f ∈ (U.slice a).v124024 ((U.slice a).v434556 W 1 m) := by
    rw [w597906 (U.slice a)
      (w' := fun x => ENNReal.ofReal (Real.exp (-(B + (m : ℝ) • (U.slice a).α) x)))
      (fun x hx => w093632 _ W B m x (hW x hx.1).1 (hW x hx.1).2)]
    exact hf
  obtain ⟨F, hF, w214820, -⟩ := hC X U a (Fin r) W 1 m hU ha (fun i => (w939007 i).1)
    zero_le_one hm f hf'
  refine ⟨F, ?_, ?_⟩
  · rw [w597906 U
      (w' := fun x => ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)))
      (fun x hx => w093632 _ W B (m + 1) x (hW x hx).1 (hW x hx).2)] at hF
    exact hF
  · funext x
    by_cases hx : x ∈ (U.slice a).Ω
    · rw [Set.indicator_of_mem hx, w214820 hx]
    · rw [Set.indicator_of_notMem hx, hf.2.1 x hx]

theorem w252556 {σ : Type} {P : MvPolynomial σ ℂ} {e : ℕ} (hP : P.IsHomogeneous e)
    (t : ℂ) (u : σ → ℂ) : MvPolynomial.eval (t • u) P = t ^ e * MvPolynomial.eval u P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hP.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem w763253 (l : v602443) (k : ℕ) (Q : MvPolynomial (Fin k) ℂ) (hQ : Q ≠ 0) :
    ∀ᵐ a : v506607 k, MvPolynomial.eval a Q ≠ 0 := by
  let T : w166840 (v506607 k) k := ⟨Set.univ, id, 1⟩
  have hcov : IsCoveringMapOn (T.Ω.domRestrict T.p) {ξ | MvPolynomial.eval ξ T.Δ ≠ 0} := by
    have h : T.Ω.domRestrict T.p = Homeomorph.Set.univ (v506607 k) := by
      funext x
      rfl
    rw [h]
    exact (Homeomorph.Set.univ (v506607 k)).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun x _ => (Set.finite_singleton x).preimage (Homeomorph.injective _).injOn)
      (Homeomorph.isLocalHomeomorph _).isLocalHomeomorphOn
  have hT : T.w169128 := ⟨one_ne_zero, fun x _ => by simp [T], hcov,
    fun ξ => (Set.finite_singleton ξ).subset fun x hx => hx.2⟩
  have w938110 : T.w750543 fun a => MvPolynomial.eval a Q := ((l.w998366 k _ T hT).1 Q).1
  have w713276 : ∃ x ∈ T.Ω, MvPolynomial.eval x Q ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hQ (MvPolynomial.funext fun x => by simpa using h x trivial)
  have := ((l.w793227 k _ T hT).2.2.2.2.2.2.1 isPreconnected_univ _ w938110 w713276).2
  rw [MeasureTheory.ae_iff]
  convert this using 2
  ext a
  simp [T]

def wt {k : ℕ} (a : v506607 (k + 1)) : Option (Fin (k + 1)) → ℂ :=
  fun v => Option.elim v (-a 0) fun j => if j = 0 then 1 else -a j

def w292694 {k : ℕ} : Option (Fin (k + 1)) → MvPolynomial (Fin (k + 1)) ℂ :=
  fun v => Option.elim v (-MvPolynomial.X 0) fun j => if j = 0 then 1 else -MvPolynomial.X j

theorem w471943 {k : ℕ} (a : v506607 (k + 1)) (v : Option (Fin (k + 1))) :
    MvPolynomial.eval a (w292694 v) = wt a v := by
  cases v with
  | none => simp [w292694, wt]
  | some j => by_cases hj : j = 0 <;> simp [w292694, wt, hj]

theorem w674998 {k : ℕ} (P : MvPolynomial (Option (Fin (k + 1))) ℂ) (a : v506607 (k + 1)) :
    MvPolynomial.eval a (MvPolynomial.aeval w292694 P) = MvPolynomial.eval (wt a) P := by
  induction P using MvPolynomial.induction_on <;> simp_all [w471943]

theorem w810877 {k : ℕ} {P : MvPolynomial (Option (Fin (k + 1))) ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) (hP0 : P ≠ 0) : MvPolynomial.aeval w292694 P ≠ 0 := by
  intro hQ
  have hz : ∀ a, MvPolynomial.eval (wt a) P = 0 := fun a => by
    rw [← w674998, hQ, map_zero]
  apply hP0
  have h2 : MvPolynomial.X (some 0) * P = 0 := MvPolynomial.funext fun v => by
    simp only [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases ht : v (some 0) = 0
    · simp [ht]
    · let a : v506607 (k + 1) := fun j =>
        if j = 0 then -(v none) / v (some 0) else -(v (some j)) / v (some 0)
      have w573381 : v = v (some 0) • wt a := by
        funext w
        cases w with
        | none =>
          simp only [wt, a, Option.elim_none, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
          field_simp
        | some j =>
          by_cases hj : j = 0
          · subst hj
            simp [wt]
          · simp only [wt, a, Option.elim_some, hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
            field_simp
      have : MvPolynomial.eval v P = 0 := by
        rw [w573381, w252556 hP, hz, mul_zero]
      rw [this, mul_zero]
  exact (mul_eq_zero.1 h2).resolve_left (MvPolynomial.X_ne_zero _)

def w464435 (U : w166840 X (n + 1)) : Option (Fin (n + 1)) → X → ℂ :=
  fun v => Option.elim v 1 fun j x => U.p x j

theorem w419676 (l : v602443) (U : w166840 X (n + 1)) (hU : U.w169128) (i : Option (Fin (n + 1))) :
    U.w750543 (w464435 U i) := by
  cases i with
  | none => exact w244508 U 1
  | some j => exact w809105 l U hU j

omit [TopologicalSpace X] in
theorem w079176 (U : w166840 X (n + 1)) (i : Option (Fin (n + 1))) (x : X) :
    ‖w464435 U i x‖ ^ 2 ≤ 1 + w142498 (U.p x) := by
  cases i with
  | none => simp [w464435, w635371 (U.p x)]
  | some j => simp only [w464435, Option.elim_some]; linarith [w446735 (U.p x) j]

omit [TopologicalSpace X] in
theorem w172153 (U : w166840 X (n + 1)) (a : v506607 (n + 1)) :
    (∑ i, wt a i • w464435 U i) = U.v489398 a := by
  funext x
  simp [Finset.sum_apply, Fintype.sum_option, Fin.sum_univ_succ, w464435, wt, w166840.v489398,
    Fin.succ_ne_zero]
  ring

omit [TopologicalSpace X] in
theorem w506126 (U : w166840 X (n + 1)) (a : v506607 (n + 1)) {x : X} (hx : x ∈ (U.slice a).Ω) :
    U.v489398 a x = 0 :=
  sub_eq_zero.2 hx.2

end w306589

theorem w306589 : w494023 := by
  intro l ext sat div w942729 w972899 n X _ U B m hU hB hm
  have hBf : U.w026923 B := hB
  obtain ⟨r, W, w939007, hW⟩ := hB
  have t1 := w306589.w056267 l U hU hBf ((m + 1 : ℕ) : ℝ)
  have t0 := w306589.w056267 l U hU hBf (m : ℝ)
  have w184031 := (l.w329465 (n + 1) X U hU).2
  have : FiniteDimensional ℂ (Submodule.span ℂ (U.v179057 (B + ((m + 1 : ℕ) : ℝ) • U.α))) :=
    (w184031 _ t1).1
  have : FiniteDimensional ℂ (Submodule.span ℂ (U.v179057 (B + (m : ℝ) • U.α))) := (w184031 _ t0).1
  obtain ⟨χ, hχ, w585990⟩ := w972899 n X U (B + ((m + 1 : ℕ) : ℝ) • U.α) hU t1
  have w424931 : ∀ k : ℕ,
      B + ((m + (k + 1) : ℕ) : ℝ) • U.α = (B + ((m + k : ℕ) : ℝ) • U.α) + U.α := by
    intro k
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have w420966 : ∀ k : ℕ, U.w021741 (B + ((m + k : ℕ) : ℝ) • U.α) := fun k =>
    w306589.w056267 l U hU hBf _
  obtain ⟨P, e, hP0, w627885, w106157⟩ := sat (X → ℂ) (Option (Fin (n + 1))) (w306589.w464435 U)
    (w306589.w999897 U) (Submodule.span ℂ (U.v832321 χ))
    (fun k => Submodule.span ℂ (U.v179057 (B + ((m + k : ℕ) : ℝ) • U.α)))
    (fun i g hg => ⟨w306589.w772980 U (w306589.w419676 l U hU i) hg.1,
      fun x hx => by simp [hg.2 x hx]⟩)
    (fun k i g hg => by
      have hg' := (w306589.w869252 l U hU (w420966 k) g).1 hg
      refine (w306589.w869252 l U hU (w420966 (k + 1)) _).2 ?_
      rw [w424931 k]
      exact w306589.w071463 U (w306589.w419676 l U hU i)
        (fun x _ => w306589.w079176 U i x) hg')
    (fun k g hg hi => by
      refine (w306589.w869252 l U hU (w420966 k) g).2 ?_
      have hi' : ∀ i,
          w306589.w464435 U i * g ∈ U.v179057 ((B + ((m + k : ℕ) : ℝ) • U.α) + U.α) :=
        fun i => by
          rw [← w424931 k]
          exact (w306589.w869252 l U hU (w420966 (k + 1)) _).1 (hi i)
      have h1 := hi' none
      simp only [w306589.w464435, Option.elim_none, one_mul] at h1
      exact w306589.w869276 l U hU (w420966 k) hg.1 hg.2 h1 (fun j => hi' (some j)))
    (Submodule.span_le.2 fun f hf => ⟨hf.1, hf.2.1⟩)
    (Module.Finite.iff_fg.1 (w184031 χ hχ).2.1)
  let b := Module.finBasis ℂ (Submodule.span ℂ (U.v179057 (B + ((m + 1 : ℕ) : ℝ) • U.α)))
  have w534733 : ∀ j, (b j : X → ℂ) ∈ U.v179057 (B + ((m + 1 : ℕ) : ℝ) • U.α) := fun j =>
    (w306589.w869252 l U hU t1 _).1 (b j).2
  have w345000 : ∀ᵐ a : v506607 (n + 1), ∀ j,
      (U.slice a).v296260 (fun x => ‖(b j : X → ℂ) x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
        ENNReal.ofReal (1 + w142498 ((U.slice a).p x))) < ⊤ := by
    refine ae_all_iff.2 fun j => w942729 n X U _ hU ?_ (w534733 j).2.2
    exact (ENNReal.continuous_ofReal.comp_continuousOn (w306589.w425074 l U hU
      (w534733 j).1 (w306589.w102741 l U hU t1))).congr
      fun x _ => w306589.w242095 _ _
  have w546674 : ∀ᵐ a : v506607 (n + 1), MvPolynomial.eval (w306589.wt a) P ≠ 0 := by
    filter_upwards [w306589.w763253 l (n + 1) _ (w306589.w810877 w627885 hP0)]
      with a ha
    rwa [w306589.w674998] at ha
  filter_upwards [(l.slice n X U hU).1, w345000, w546674] with a ha w749115 hPa
  have w285604 := (l.slice n X U hU).2 a ha
  have w014643 := w306589.w056267 l (U.slice a) w285604.1 (w285604.2.2.2.2.1 B hBf) (m : ℝ)
  let r₀ : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f => (U.slice a).Ω.indicator f
      map_add' := fun f g => by
        funext x
        by_cases hx : x ∈ (U.slice a).Ω <;> simp [hx]
      map_smul' := fun c f => by
        funext x
        by_cases hx : x ∈ (U.slice a).Ω <;> simp [hx] }
  let r' := r₀.comp (Submodule.span ℂ (U.v179057 (B + ((m + 1 : ℕ) : ℝ) • U.α))).subtype
  have hrange : LinearMap.range r' =
      Submodule.span ℂ ((U.slice a).v179057 (B + (m : ℝ) • (U.slice a).α)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      show r₀ (v : X → ℂ) ∈ _
      rw [← b.sum_repr v, Submodule.coe_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [Submodule.coe_smul, map_smul]
      refine Submodule.smul_mem _ _ ((w306589.w869252 l _ w285604.1 w014643 _).2 ?_)
      exact w306589.w343256 l U hU a ha m (w534733 j) (w749115 j)
    · intro f hf
      obtain ⟨F, hF, hFf⟩ := w306589.w518013 ext U hU a ha W w939007 hW m hm
        ((w306589.w869252 l _ w285604.1 w014643 f).1 hf)
      exact ⟨⟨F, (w306589.w869252 l U hU t1 F).2 hF⟩, hFf⟩
  have w254759 : B + ((m + 1 : ℕ) : ℝ) • U.α = (B + (m : ℝ) • U.α) + U.α := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  let μ₀ := LinearMap.mulLeft ℂ (U.v489398 a)
  have w853659 : ∀ g : Submodule.span ℂ (U.v179057 (B + (m : ℝ) • U.α)),
      (μ₀.comp (Submodule.span ℂ (U.v179057 (B + (m : ℝ) • U.α))).subtype) g ∈
        Submodule.span ℂ (U.v179057 (B + ((m + 1 : ℕ) : ℝ) • U.α)) := by
    intro g
    have hg := (w306589.w869252 l U hU t0 g).1 g.2
    show U.v489398 a * (g : X → ℂ) ∈ _
    rw [← w306589.w172153 U a, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ ((w306589.w869252 l U hU t1 _).2 ?_)
    rw [w254759]
    exact w306589.w071463 U (w306589.w419676 l U hU i)
      (fun x _ => w306589.w079176 U i x) hg
  let μ := (μ₀.comp (Submodule.span ℂ (U.v179057 (B + (m : ℝ) • U.α))).subtype).codRestrict
    (Submodule.span ℂ (U.v179057 (B + ((m + 1 : ℕ) : ℝ) • U.α))) w853659
  have hinj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hg' : U.v489398 a * (g : X → ℂ) = 0 := congrArg Subtype.val hg
    have hgm := (w306589.w869252 l U hU t0 g).1 g.2
    have h0 := (div n X U a g hU hgm.1).1 (fun x _ => by simpa using congrFun hg' x)
    apply Subtype.ext
    funext x
    show (g : X → ℂ) x = 0
    by_cases hx : x ∈ U.Ω
    · exact h0 x hx
    · exact hgm.2.1 x hx
  have w441061 : LinearMap.range μ = LinearMap.ker r' := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      rw [LinearMap.mem_ker]
      show (U.slice a).Ω.indicator (U.v489398 a * (g : X → ℂ)) = 0
      funext x
      by_cases hx : x ∈ (U.slice a).Ω
      · rw [Set.indicator_of_mem hx, Pi.mul_apply, w306589.w506126 U a hx, zero_mul]
        rfl
      · rw [Set.indicator_of_notMem hx]
        rfl
    · intro F hF
      rw [LinearMap.mem_ker] at hF
      have w115941 := (w306589.w869252 l U hU t1 F).1 F.2
      have hF0 : ∀ x ∈ (U.slice a).Ω, (F : X → ℂ) x = 0 := fun x hx => by
        have := congrFun hF x
        rwa [show r' F = (U.slice a).Ω.indicator (F : X → ℂ) from rfl,
          Set.indicator_of_mem hx] at this
      obtain ⟨g, hg, w295084⟩ := (div n X U a F hU w115941.1).2.1 hF0
      have hg' : U.w750543 (U.Ω.indicator g) :=
        w306589.w811651 U (fun x hx => (Set.indicator_of_mem hx g).symm) hg
      have w839783 : U.v489398 a * U.Ω.indicator g = (F : X → ℂ) := by
        funext x
        by_cases hx : x ∈ U.Ω
        · rw [Pi.mul_apply, Set.indicator_of_mem hx]
          exact (w295084 x hx).symm
        · rw [Pi.mul_apply, Set.indicator_of_notMem hx, mul_zero]
          exact (w115941.2.1 x hx).symm
      have w044530 : U.Ω.indicator g ∈ U.v832321 χ :=
        w585990 a _ hg' (fun x hx => Set.indicator_of_notMem hx g) (by rw [w839783]; exact w115941)
      have hg0 := w106157 (w306589.wt a) hPa _ (Submodule.subset_span w044530)
        (by rw [w306589.w172153, w839783]; exact F.2)
      refine ⟨⟨U.Ω.indicator g, hg0⟩, ?_⟩
      apply Subtype.ext
      exact w839783
  have hrn := LinearMap.finrank_range_add_finrank_ker r'
  rw [hrange, ← w441061, LinearMap.finrank_range_of_inj hinj] at hrn
  simp only [dim]
  omega


end w439130.w705092.v028199
