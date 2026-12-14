module
public import P.M30832
import P.M01807
import P.M94857
import P.M48627

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466

theorem w946560 {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v)
    (c : ι → ℝ) : μ.map (fun x => ∑ i, c i * x i) =
      gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal := by
  exact v878938.w946560 (X := fun i (x : ι → ℝ) => x i) (fun i => measurable_pi_apply i) h c

theorem w713697 {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (v : ι → ℝ≥0) (h : ∀ c : ι → ℝ,
      μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set c : ι → ℝ := fun i => L (Pi.single i 1)
  have hc : ∀ i, ⇑(L.comp (.single ℝ (fun _ : ι => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [c, mul_comm,
      show (Pi.single i t : ι → ℝ) = t • Pi.single i 1 by ext j; by_cases j = i <;> simp [*]]
  have hL : ⇑L = fun x => ∑ i, c i * x i := funext fun x => by
    rw [← ContinuousLinearMap.sum_comp_single (L := L) (v := x)]
    exact Finset.sum_congr rfl fun i _ => congrFun (hc i) (x i)
  rw [charFunDual_pi]
  simp_rw [charFunDual_eq_charFun_map_one, hc, hL, h, charFun_map_mul, charFun_gaussianReal,
    ← Complex.exp_sum]
  congr 1
  push_cast [Real.coe_toNNReal _ (sq_nonneg _)]
  simp [Finset.sum_div, mul_comm]

variable {L : Type} [w694147 L]

theorem v645707.w575245 {y : w560912 L} {v : ℝ≥0} (h : y.v008408 = gaussianReal 0 v) : v645707 y := by
  have w573381 : w225675 y ^ 2 = v := by rw [w560912.w748461, h, v878938.w404325]
  rw [v645707, h, w573381, Real.toNNReal_coe]

theorem v645707.v570375 {y : w560912 L} (h : v645707 y) (h0 : y ≠ 0) (a : ℝ) : y.v008408 {a} = 0 := by
  have : (w225675 y ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (pow_pos (dist_pos.2 h0) 2)).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) this
  rw [h]; exact measure_singleton a

theorem v645707.v296260 {y : w560912 L} (h : v645707 y) : v296260 L = 1 := by
  rw [← w560912.w501527 y, h]; simp

theorem v645707.w997410 {y : w560912 L} (h : v645707 y) : w080701.w523772 y := by
  intro k
  have hm := memLp_id_gaussianReal (μ := 0) (v := 1) ((2 * k : ℕ) : ℝ≥0)
  rw [ENNReal.coe_natCast] at hm
  rw [h, ← Real.sq_sqrt (sq_nonneg (w225675 y)), Real.sqrt_sq (w603083 y), v878938.w144996,
    integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, w462433]
  refine ⟨?_, le_of_eq (mul_comm _ _)⟩
  refine (hm.integrable_norm_pow'.const_mul (w225675 y ^ (2 * k))).congr (.of_forall fun t => ?_)
  simp [Real.norm_eq_abs, (even_two_mul k).pow_abs]

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : w420018 Ω L)

private theorem w603284 {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.w499190 (∑ j ∈ s, g j) = w080701.w381257 s fun j => C.w499190 (g j) := by
  rw [w080701.w381257, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp [C.w020489]
  | cons a l ih => simp [C.w246466, ih]

private theorem w230211 (h : v296260 L = 1) : IsProbabilityMeasure C.ν := by
  have : C.ν.real Set.univ = 1 := by rw [← C.w950659 _ .univ, C.w600719]; exact h
  exact ⟨by simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using this⟩

variable {C} {z : w560912 L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (w263609 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include w263609 hg eg

private theorem w723610 : w560912.w663959 (C.w499190 g) z = μ.map fun q => (g' q.1, q.2) := by
  refine w560912.w562734 _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    C.w871590 g hg eg a,    ← w263609 {ω | a ≤ g' ω} b (hg measurableSet_Ici)]
  congr 1

private theorem w682214 (b : ℝ≥0) :
    (b • z ⊞₂ C.w499190 g).v008408 = μ.map fun q => g' q.1 + b * q.2 := by
  have h2 : w560912.w663959 z (C.w499190 g) = μ.map fun q => (q.2, g' q.1) := by
    rw [w560912.w240448, w723610 w263609 hg eg, Measure.map_map measurable_swap (by fun_prop)]; rfl
  rw [w560912.w773403, w560912.v050755, ← w560912.w955736 (C.w499190 g), w560912.w895427, h2,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext q; simp [add_comm]

end Cells

section w806029
variable {J : Type} [Fintype J] (C : w420018 (J → ℝ) L) {x : J → w560912 L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.w499190 (f j) = x j)
include hf hx

private theorem w314459 (a : J → ℝ≥0) :
    ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.w499190 g = w080701.w381257 Finset.univ fun j => a j • x j := by
  classical
  have key : ∀ s : Finset J, (⇑(∑ j ∈ s, (a j : ℝ) • f j) : (J → ℝ) → ℝ) =ᵐ[C.ν]
      fun q => ∑ j ∈ s, (a j : ℝ) * q j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 C.ν
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add ((a i : ℝ) • f i) (∑ j ∈ s, (a j : ℝ) • f j),
        Lp.coeFn_smul (a i : ℝ) (f i), hf i, ih] with q h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  refine ⟨∑ j, (a j : ℝ) • f j, key _, ?_⟩
  rw [w603284]
  exact w080701.w660159 fun j _ => by rw [C.w308769, hx]

omit [Fintype J] in
private theorem w658807 (j k : J) : ∫ q, q j * q k ∂C.ν = w530770 (x j) (x k) := by
  rw [← hx j, ← hx k, C.w744208, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf j, hf k] with q hj hk
  simp [hj, hk, mul_comm]

end w806029

theorem w686169 {J : Type} [Fintype J] (C : w420018 (J → ℝ) L) {x : J → w560912 L}
    {f : J → Lp ℝ 2 C.ν} (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.w499190 (f j) = x j)
    {z : w560912 L} (hz : ∀ a, C.w911999 (z.step a)) (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0),
      v645707 (b • z ⊞₂ w080701.w381257 Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * w530770 (x j) (x k) + 2 * b * ∑ j, c j * w530770 (x j) z +
          b ^ 2 * w225675 z ^ 2).toNNReal := by
  obtain ⟨μ, _, h1, h2, w263609, -⟩ := C.w255103 hz
  have := w230211 C (h 0 0).v296260
  have : IsProbabilityMeasure μ :=
    ⟨by rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, h1,
      measure_univ]⟩
  refine ⟨μ, inferInstance, h1, w263609, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have hX : ∀ i, Measurable (X i) := fun i => by cases i <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0,
      μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := fun a => by
    obtain ⟨g, eg, hl⟩ := w314459 C hf hx (a ∘ some)
    have hn : v645707 _ := h (a ∘ some) (a none)
    rw [← hl, v645707] at hn
    refine ⟨_, Eq.trans ?_ hn⟩
    rw [w682214 w263609 (by fun_prop) eg]
    congr 1; funext q; simp [X, Fintype.sum_option, add_comm]
  have key := v878938.w946560 (μ := μ) hX cone (fun i => i.elim b c)
  have e1 : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = w530770 (x j) (x k) := fun j k => by
    rw [← w658807 C hf hx j k, ← h1, integral_map measurable_fst.aemeasurable (by fun_prop)]
  have e2 : ∀ j, ∫ q, q.1 j * q.2 ∂μ = w530770 (x j) z := fun j => by
    rw [← hx j, w560912.w360990, w723610 w263609 (measurable_pi_apply j) (hf j),
      integral_map (by fun_prop) (by fun_prop)]
  have w376330 : ∀ j, ∫ q, q.2 * q.1 j ∂μ = w530770 (x j) z := fun j => by
    rw [← e2 j]; congr 1; funext q; ring
  have w694113 : ∫ q, q.2 * q.2 ∂μ = w225675 z ^ 2 := by
    rw [w560912.w748461, ← h2, integral_map measurable_snd.aemeasurable (by fun_prop)]; simp [sq]
  convert key using 2
  · funext q; simp [X, Fintype.sum_option, add_comm]
  · congr 1
    simp only [Fintype.sum_option, X, Option.elim, e1, e2, w376330, w694113]
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
    ring_nf
    rw [Finset.sum_mul]

theorem w019764 {J : Type} [Fintype J] (C : w420018 (J → ℝ) L) {x : J → w560912 L}
    {f : J → Lp ℝ 2 C.ν} (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.w499190 (f j) = x j)
    (h : ∀ a : J → ℝ≥0, v645707 (w080701.w381257 Finset.univ fun j => a j • x j))
    (w775305 : ∀ j k, j ≠ k → w530770 (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (w225675 (x j) ^ 2).toNNReal := by
  have := w230211 C (h 0).v296260
  refine w713697 C.ν _ fun c => ?_
  have cone : ∀ a : J → ℝ≥0, ∃ v : ℝ≥0,
      C.ν.map (fun q => ∑ j, (a j : ℝ) * q j) = gaussianReal 0 v := fun a => by
    obtain ⟨g, eg, hl⟩ := w314459 C hf hx a
    have hn : v645707 _ := h a
    rw [← hl, v645707] at hn
    exact ⟨_, (Measure.map_congr eg).symm.trans ((C.w964579 g).symm.trans hn)⟩
  rw [w946560 C.ν cone c]
  congr 1
  simp only [w658807 C hf hx]
  rw [Finset.sum_congr rfl fun j _ =>
    Finset.sum_eq_single j (fun k _ hk => by rw [w775305 j k (Ne.symm hk), mul_zero]) (by simp)]
  rw [Real.toNNReal_sum_of_nonneg fun j _ => by
    rw [w206583]; exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w206583, ← Real.toNNReal_mul (sq_nonneg _)]
  ring_nf

theorem w286025 {V V' z : w560912 L} (o : w560912.w880964 V V') (k : w560912.w746031 V V' z)
    (h : ∀ a b : ℝ≥0, v645707 (a • z ⊞₂ b • V)) (c : ℝ≥0) : v645707 (z ⊞₂ c • V') := by
  have comm : w560912.w469112 (fun _ : Unit => V) (fun _ => V') :=
    ⟨fun _ => o, fun _ _ => ⟨o.w472739, o.w190929⟩⟩
  obtain ⟨C, hc, w028350⟩ := comm.w957648
  obtain ⟨f, hf, w118556, w128546⟩ := w560912.w638511 C hc ()
  obtain ⟨μ, hμ, -, w263609, w451795⟩ := w686169 C (x := fun _ => V) (f := fun _ => f) (fun _ => hf)
    (fun _ => w118556) (z := z) (fun a => w028350 _ fun _ => k a)
    (fun a b => by simpa [Finset.univ_unique, w080701.w068635] using h b (a ()))
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => c * -q () := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, hf] with q h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.neg_apply, h3, smul_eq_mul]
  have hl : C.w499190 ((c : ℝ) • -f) = c • V' := by rw [C.w308769, w128546]
  have w922698 : (1 : ℝ≥0) • z = z := by rw [w560912.v050755, w560912.w955736]
  have e : (z ⊞₂ c • V').v008408 = μ.map fun q => ∑ j : Unit, -(c : ℝ) * q.1 j + (1 : ℝ) * q.2 := by
    rw [← w922698, ← hl, w682214 w263609 (by fun_prop) eg 1]
    congr 1; funext q; simp
  exact v645707.w575245 (e.trans (w451795 _ 1))

end w357961.w560388
