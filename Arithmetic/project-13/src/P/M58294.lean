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

theorem w880964.w982359 (hx : w880964 x x') (hn : w880964 n n') (h : w746031 n n' x) (h' : w746031 n n' x') :
    w746031 x x' n ∧ w746031 x x' n' := by
  rw [hn.w584887, w044525 x, w044525 x] at h
  rw [hn.w584887, w044525 x', w044525 x'] at h'
  rw [hx.w584887, hx.w584887]
  constructor <;> linarith [hx.w572674 n, hx.w572674 n']

theorem w880964.w953082 (h : w880964 x x') (hS : w911999 x x' S) (hT : w911999 x x' T) :
    w911999 x x' (S ⊔ T) ∧ w911999 x x' (S ⊓ T) := by
  unfold w911999 at *
  constructor <;> linarith [h.w572674 (v777704 (S ⊔ T)), h.w572674 (v777704 (S ⊓ T)), w057316 x S T,
    w057316 x' S T]

theorem w742688 (x x' : w560912 L) : w911999 x x' ⊥ := by simp [w911999, w390320]

theorem w880964.w573892 (h : w880964 x x') : x.v463997 + x'.v463997 = 0 := by rw [← w115079, h, w745794]

theorem w880964.w959651 (h : w880964 x x') : w911999 x x' ⊤ := by
  simpa [w911999, w226703, w120078] using h.w573892

theorem w880964.w428213 (h : w880964 x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, w911999 x x' (A j)) : w911999 x x' (s.sup A) :=
  Finset.sup_induction (w742688 x x') (fun _ a _ b => (h.w953082 a b).1) hA

theorem w911999.smul (h : w911999 x x' S) (c : ℝ≥0) : w911999 (c • x) (c • x') S := by
  rw [w911999, w659468, w659468, ← mul_add, h, mul_zero]

theorem w880964.w219155 (h : w880964 x x') (h' : w880964 x y) (hy : w746031 x x' y) : y = x' :=
  h.v193183 hy h.w190929 (Eq.trans h'.symm (Eq.symm h.symm))

theorem w880964.w342281 (h : w880964 x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  have := w570824 x x' a b
  rwa [h, v974325, w185575 hab, le_bot_iff] at this

theorem w700465 (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥) (hm : 0 ≤ x.v463997 + x'.v463997) : w880964 x x' := by
  refine w044329 (fun a b => ?_) (by rwa [w745794])
  rcases le_or_gt (a + b) 0 with hab | hab
  · rw [v974325, w747297 hab]; exact le_top
  · rw [h a b hab]; exact bot_le

theorem w880964.v933416 (h : w880964 x x') (c : ℝ) : w880964 (x.v933416 c) (x'.v933416 (-c)) :=
  w700465 (fun a b hab => h.w342281 (by linarith))
    (by rw [w669734, w669734]; linarith [h.w573892])

theorem w880964.v930172 (hx : w880964 x x') (hn : w880964 n n') (h : w746031 n n' x') (h' : w746031 x x' n) :
    dist x' n' = dist x n := by
  rw [hn.w584887] at h
  rw [hx.w584887, w044525 n, w044525 n] at h'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, v758105, v758105, (w098175 hx).1, (w098175 hn).1]
  linarith

theorem w936414 {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : w560912 L) : (c • x).v311397 (c * A) = c • x.v311397 A := by
  have hc' : (0 : ℝ) < c := by positivity
  ext a
  rw [w664324, w927538 hc, w927538 hc, w664324]
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl) <;> rw [div_le_iff₀' hc', NNReal.coe_mul]
  rw [mul_neg]

theorem w929879 {R η : ℝ} (hR : 0 ≤ R) (hx : v804745 x R) (hy : v804745 y R)
    (h : ∀ a, v560712 (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (w678893 _ _).trans (h 0)
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (w663959 x y) := (w811940 x y).sub (w495244 x y)
  have w318804 : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (w663959 x y) := (w495244 x y).sub (w811940 x y)
  have swap : ∫ p, max (p.2 - p.1) 0 ∂w663959 x y = ∫ a, rel (y.step a) (x.step a) := by
    rw [← w848414, w240448 x y, integral_map measurable_swap.aemeasurable (by fun_prop)]
    rfl
  have abs : ∫ p, |p.1 - p.2| ∂w663959 x y = ∫ a, v560712 (x.step a) (y.step a) := by
    simp only [w189959]
    rw [integral_add (w685910 x y) (w685910 y x), ← swap, ← w848414,
      ← integral_add int.pos_part w318804.pos_part]
    congr 1
    ext p
    rw [← neg_sub p.1 p.2, max_zero_add_max_neg_zero_eq_abs_self]
  have bound : ∫ a, v560712 (x.step a) (y.step a) ≤ 2 * R * η := by
    have e : ∫ a, (Ioc (-R) R).indicator (fun _ => η) a = 2 * R * η := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
        smul_eq_mul]
      ring
    rw [← e]
    refine integral_mono_of_nonneg (ae_of_all _ fun a => w678893 _ _)
      ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)) (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a
    · simp only [indicator_of_notMem ha]
      rcases not_and_or.1 ha with l | l
      · rw [hx.low a (not_lt.1 l), hy.low a (not_lt.1 l), w445792]
      · rw [hx.high a (not_le.1 l), hy.high a (not_le.1 l), w445792]
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ((w542077 hx hy).1.trans ?_)
  rw [abs, mul_pow, Real.sq_sqrt hη, sq, mul_assoc (2 * R)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

theorem w074529 {η : ℝ} (h : ∀ a, v560712 (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.v311397 A) + dist y (y.v311397 A) + 2 * A * √η := by
  have w305471 : dist (x.v311397 A) (y.v311397 A) ≤ 2 * A * √η :=
    w929879 A.2 (w750666 x A) (w750666 y A) fun a => by
      rw [w664324, w664324]
      split_ifs
      exacts [(w445792 _).trans_le ((w678893 _ _).trans (h a)), h a,
        (w445792 _).trans_le ((w678893 _ _).trans (h a))]
  linarith [dist_triangle4 x (x.v311397 A) (y.v311397 A) y, dist_comm y (y.v311397 A)]

theorem w469328 {L' : Type*} [w694147 L'] {y : w560912 L'} (h : x.v008408 = y.v008408) (A : ℝ≥0) :
    dist x (x.v311397 A) = dist y (y.v311397 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w387374, w387374, h]

section Map
variable {L' : Type*} [w694147 L'] (f : L →o L') (w573381 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem w348033 {V : w560912 L} (h : w530770 (v470658 f w573381 ht V) (v470658 f w573381 ht y) ≤ w530770 V y) (a : ℝ) :
    w530770 (v777704 (f (V.step a))) (v470658 f w573381 ht y) = w530770 (v777704 (V.step a)) y := by
  rw [← w040377 f w573381 ht, w315221, w315221, w202104 f w573381 ht h]

theorem w293785 {V : w560912 L} (h : w530770 (v470658 f w573381 ht V) (v470658 f w573381 ht y) ≤ w530770 V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    w530770 (v470658 f w573381 ht x) (v470658 f w573381 ht y) = w530770 x y := by
  rw [w447700, w447700 x y, w274516]
  congr 1
  ext a
  congr 1
  rcases hx a with e | e | ⟨b, e⟩ <;> rw [w040377, e]
  · rw [ht, w226703, w226703, w120078, w120078, w274516]
  · rw [w309117 f w573381, w390320, w390320, w468558, w468558]
  · exact w348033 f w573381 ht h b
end Map

end w560912
end w357961
