module

public import P.M77897
public import P.M26432
public import P.M80717

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912
open w903466 w919496
variable {L : Type*} [w694147 L] {x x' n n' y : w560912 L} {S T : L}

private theorem w160010 (a b : L) : v560712 a b = rel a b + rel b a := by
  have := w919496.w391512 a b
  simp only [w919496.v560712, w919496.rel, inf_comm b a]; linarith

theorem w880964.w982359 (hx : w880964 x x') (hn : w880964 n n') (h : w746031 n n' x) (h' : w746031 n n' x') :
    w746031 x x' n ∧ w746031 x x' n' := by
  constructor <;> refine (hx.w584887 _).2 ?_ <;> linarith [(hn.w584887 x).1 h,
    (hn.w584887 x').1 h', hx.w572674 n, hx.w572674 n', w044525 x n, w044525 x n', w044525 x' n,
    w044525 x' n']

theorem w880964.w953082 (h : w880964 x x') (hS : w911999 x x' S) (hT : w911999 x x' T) :
    w911999 x x' (S ⊔ T) ∧ w911999 x x' (S ⊓ T) :=
  ⟨h.w426676.2.2.1 hS hT, h.w426676.2.2.2.1 hS hT⟩

theorem w742688 (x x' : w560912 L) : w911999 x x' ⊥ := by
  simp [w911999, w390320]

theorem w880964.w573892 (h : w880964 x x') : x.v463997 + x'.v463997 = 0 := by
  rw [h.v463997]; ring

theorem w880964.w959651 (h : w880964 x x') : w911999 x x' ⊤ := h.w426676.2.1

theorem w880964.w428213 (h : w880964 x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, w911999 x x' (A j)) : w911999 x x' (s.sup A) :=
  Finset.sup_induction (w742688 x x')
    (fun _ ha _ hb => h.w426676.2.2.1 ha hb) hA

theorem w911999.smul (h : w911999 x x' S) (c : ℝ≥0) : w911999 (c • x) (c • x') S := by
  simp_all [w911999, w659468, ← mul_add]

theorem w880964.w219155 (h : w880964 x x') (h' : w880964 x y) (hy : w746031 x x' y) : y = x' :=
  h.v193183 hy h.w190929
    ((h'.symm : y ⊞₂ x = 0).trans (Eq.symm h.symm))

theorem w880964.w342281 (h : w880964 x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  refine disjoint_iff.1 ((h.w497637 a).disjoint.mono_right ?_)
  exact le_biSup _ (mem_Ioi.2 (by linarith))

theorem w700465 (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥)
    (hm : 0 ≤ x.v463997 + x'.v463997) : w880964 x x' := by
  refine w044329 (fun a b => ?_) (by rwa [w745794])
  rw [w767154]; split_ifs with hab
  exacts [le_top, (h a b (not_le.1 hab)).le]

theorem w880964.v933416 (h : w880964 x x') (c : ℝ) : w880964 (x.v933416 c) (x'.v933416 (-c)) := by
  refine w700465 (fun a b hab => ?_) ?_
  · simp only [w328518, sub_neg_eq_add]; exact h.w342281 (by linarith)
  · rw [w669734, w669734]; linarith [h.w573892]

theorem w880964.v930172 (hx : w880964 x x') (hn : w880964 n n') (h : w746031 n n' x') (h' : w746031 x x' n) :
    dist x' n' = dist x n := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, v758105 x' n', v758105 x n, (w098175 hx).1,
    (w098175 hn).1]
  linarith [(hn.w584887 x').1 h, (hx.w584887 n).1 h', w044525 x' n, w044525 n x]

theorem w936414 {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : w560912 L) :
    (c • x).v311397 (c * A) = c • x.v311397 A := by
  refine w560912.ext (funext fun a => ?_)
  simp only [w664324, w927538 hc, NNReal.coe_mul, div_le_iff₀ (NNReal.coe_pos.2 hc.bot_lt),
    neg_mul, mul_comm (A : ℝ)]

private theorem w511143 (x y : w560912 L) :
    ∫ p, |p.1 - p.2| ∂w663959 x y = ∫ a, v560712 (x.step a) (y.step a) := by
  have hyx := w848414 y x
  rw [w240448 x y, integral_map measurable_swap.aemeasurable (by fun_prop)] at hyx
  simp only [← max_zero_add_max_neg_zero_eq_abs_self, neg_sub, w160010]
  rw [integral_add (w685910 x y) (w685910 y x), ← w848414,
    ← hyx]
  exact integral_add ((w811940 x y).sub (w495244 x y)).pos_part
    ((w495244 x y).sub (w811940 x y)).pos_part

theorem w929879 {R η : ℝ} (hR : 0 ≤ R) (hx : v804745 x R) (hy : v804745 y R)
    (h : ∀ a, v560712 (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (w678893 _ _).trans (h 0)
  have w110546 : ∀ a, a ∉ Ioc (-R) R → v560712 (x.step a) (y.step a) = 0 := fun a ha => by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with h | h
    · simp [hx.low a h, hy.low a h, w919496.v560712]
    · simp [hx.high a h, hy.high a h, w919496.v560712]
  have hI : ∫ a, v560712 (x.step a) (y.step a) ≤ 2 * R * η := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero w110546]
    refine (Real.le_norm_self _).trans
      ((norm_setIntegral_le_of_norm_le_const (C := η) measure_Ioc_lt_top fun a _ => ?_).trans_eq ?_)
    · exact (Real.norm_of_nonneg (w678893 _ _)).trans_le (h a)
    · rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have hsq := w511143 x y ▸ (w542077 hx hy).1
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt hη]; nlinarith

theorem w074529 {η : ℝ} (h : ∀ a, v560712 (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.v311397 A) + dist y (y.v311397 A) + 2 * A * √η := by
  have hc : dist (x.v311397 A) (y.v311397 A) ≤ 2 * A * √η := by
    refine w929879 A.2 (w750666 x A) (w750666 y A) (fun a => ?_)
    rw [w664324, w664324]
    split_ifs <;> first | exact h a | simpa [w919496.v560712] using (w678893 _ _).trans (h 0)
  linarith [dist_triangle4 x (x.v311397 A) (y.v311397 A) y, dist_comm (y.v311397 A) y]

theorem w469328 {L' : Type*} [w694147 L'] {y : w560912 L'} (h : x.v008408 = y.v008408) (A : ℝ≥0) :
    dist x (x.v311397 A) = dist y (y.v311397 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w387374, w387374, h]

private theorem w827059 (w : w560912 L) : Continuous fun z : w560912 L => w530770 z w := by
  simp only [w903466.w530770, w903466.w225675]
  fun_prop

private theorem w019925 {g : ℝ → ℝ} (ae : g =ᵐ[volume] 0) {a : ℝ}
    (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : g a = 0 := by
  by_contra w713276
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hg.eventually_ne w713276)
  have h0 : volume (Ioo l a) = 0 := measure_mono_null hsub (ae_iff.1 ae)
  simp at h0; linarith [mem_Iio.1 hl]

section Map
variable {L' : Type*} [w694147 L'] (f : L →o L') (w573381 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem w348033 {V : w560912 L}
    (h : w530770 (v470658 f w573381 ht V) (v470658 f w573381 ht y) ≤ w530770 V y) (a : ℝ) :
    w530770 (v777704 (f (V.step a))) (v470658 f w573381 ht y) = w530770 (v777704 (V.step a)) y := by
  set g : ℝ → ℝ := fun b => w530770 (v777704 (f (V.step b))) (v470658 f w573381 ht y) - w530770 (v777704 (V.step b)) y
  have w586492 : ∀ b, 0 ≤ g b := fun b =>
    sub_nonneg.2 (by simpa [w051598] using (w023146 f w573381 ht (v777704 (V.step b)) y).1)
  have hA := w527455 (v470658 f w573381 ht V) (v470658 f w573381 ht y)
  have hB := w527455 V y
  have w439874 : Integrable g :=
    (hA.sub hB).congr (ae_of_all _ fun b => by simp [g, w040377, w274516])
  have w122798 : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg w586492 w439874).1 (le_antisymm ?_ (integral_nonneg w586492))
    have := sub_nonpos.2 h
    rw [w447700 (v470658 f w573381 ht V), w447700 V y, ← integral_sub hA hB] at this
    simpa [g, w040377, w274516] using this
  have gc : Tendsto g (𝓝[<] a) (𝓝 (g a)) := by
    simpa only [Function.comp_def, w040377, g] using
      (((w827059 _).tendsto _).comp (w646039 (v470658 f w573381 ht V) a)).sub
        (((w827059 y).tendsto _).comp (w646039 V a))
  exact sub_eq_zero.1 (w019925 w122798 gc)

theorem w293785 {V : w560912 L}
    (h : w530770 (v470658 f w573381 ht V) (v470658 f w573381 ht y) ≤ w530770 V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    w530770 (v470658 f w573381 ht x) (v470658 f w573381 ht y) = w530770 x y := by
  rw [w447700 (v470658 f w573381 ht x), w447700 x y]
  simp only [w040377, w274516]
  congr 1; funext a; congr 1
  rcases hx a with e | e | ⟨b, e⟩
  · simp [e, ht, w259590, w274516]
  · simp [e, w309117 f w573381, w390320]
  · rw [e]; exact w348033 f w573381 ht h b
end Map

end w560912
end w357961
