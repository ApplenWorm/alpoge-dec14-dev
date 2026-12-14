module

public import P.M18843
public import P.M09174
public import P.M00188

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

namespace v556251
variable {T : v556251} {A B n : T.Sub Unit}

theorem w281279 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  w738040.w306537 (N := T.tow738040) ⟨A, hA⟩ ⟨B, hB⟩

theorem w083358 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (w573381 : T.tow738040.w907786 B ≤ T.tow738040.w907786 A) : A = B := by
  refine le_antisymm h (T.strict ?_)
  have e := w533828 hB hA h
  have z : (T.rel B A).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 z).resolve_right (w281279 hB hA)

theorem w190289 (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) :
    A ≤ B := by
  refine T.strict (((ENNReal.toReal_eq_zero_iff _).1 ?_).resolve_right hfin)
  refine le_antisymm (le_of_not_gt fun hpos => ?_) ENNReal.toReal_nonneg
  linarith [h _ (half_pos hpos)]

theorem w432352 (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    (T.rel (T.w857491 (-ε) n) n).toReal = ε := by
  have hC := T.w455080 _ hn
  have le : n ≤ T.w857491 (-ε) n := (w033000 hC).ge.trans (w884251 (by linarith) hC)
  rw [w533828 (w366062 _ hn) hn le, w823448 _ hn]
  simp

theorem w604725 (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.w857491 (-ε) n) : A ≤ n := by
  have fin : ∀ ε, T.rel (T.w857491 (-ε) n) n ≠ ∞ := fun ε =>
    w281279 (w366062 _ hn) hn
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.w857491 (-ε) n) n := fun ε hε => by
    simpa only [T.w644840 (h ε hε), zero_add] using T.w668624 A (T.w857491 (-ε) n) n
  refine w190289 (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε => ?_
  rw [← w432352 hn hε.le]
  exact ENNReal.toReal_mono (fin ε) (key ε hε)

theorem v992012.w857491 {φ : ℝ} (h : T.v992012 n φ) (hn : n ∈ T.C Unit) (t : ℝ) :
    T.v992012 (T.w857491 t n) (φ + |t|) := by
  have ho : T.o ∈ T.C Unit := w323218
  exact ⟨(w884251 (by linarith [le_abs_self t]) ho).trans
      ((w571527 t φ ho).trans_le ((w369498 t (T.w647272 _ _ ho) hn).2 h.1)),
    ((w369498 t hn (T.w647272 _ _ ho)).2 h.2).trans
      ((w571527 t (-φ) ho).symm.trans_le (w884251 (by linarith [neg_abs_le t]) ho))⟩

end v556251

namespace w877358
variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) {y : w560912 𝔏} {R φ δ : ℝ}

theorem w148507 (hy : y.v804745 R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.w857491 (-β) (v.w199037 (y.step β)) ≤ n) : (v.w893878 y).pt.1 ≤ n := by
  refine v556251.w190289 (v556251.w281279 (v.w893878 y).pt.2 hn) fun δ hδ => ?_
  set z := y.v189190 δ 0 hδ
  have hz : (v.w893878 z).pt.1 ≤ n := (v.w255624 z (hy.w375817 hδ)).2 <|
    Set.forall_mem_range.2 fun β =>
      ((v556251.w369498 _ (v.pure _).1 (v.pure _).1).2 (v.w199037.mono (w560912.w299680 y hδ β))).trans
        (h β)
  have w881442 : v.T.rel (v.w893878 y).pt.1 n ≤ v.T.rel (v.w893878 y).pt.1 (v.w893878 z).pt.1 := by
    simpa only [v.T.w644840 hz, add_zero] using v.T.w668624 _ (v.w893878 z).pt.1 n
  refine (ENNReal.toReal_mono (v556251.w281279 (v.w893878 y).pt.2 (v.w893878 z).pt.2) w881442).trans
    <| (v556251.w075919 _ _).trans <| (v.w905990.dist_le_mul y z).trans ?_
  simpa [v.w136977] using w560912.w756577 (θ := 0) hδ y

theorem w917559 (y y' : w560912 𝔏) {n} (h0 : v.w907786 n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n v887503.o := by
  have key := (v.w453492 y y').2.2.2.2 n v887503.o h0 v.w464316
  simp only [v.w206923, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact w560912.w937714 v.w136977 y y'

theorem w388680 (y : w560912 𝔏) {n n'} (h0 : v.w907786 n = 0) (w918091 : v.w907786 n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * w225675 y * dist n n' := by
  have w384365 : ∀ m, v.b 0 m = 0 := fun m => by simpa using v.w110835 0 0 0 m
  have key := (v.w453492 y 0).2.2.2.2 n n' h0 w918091
  simp only [w384365, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact w560912.w937714 v.w136977 y 0

theorem w749349 (n : v.T.tow738040.X) : v.T.w605439 (v.w199037 ⊥) n.pt.1 = 0 := by
  rw [v.w422231]
  exact v556251.w753899 n.pt.2

theorem w865786 {n : v.T.tow738040.X} (h0 : v.w907786 n = 0) :
    v.T.w605439 (v.w199037 ⊤) n.pt.1 = 0 := by
  have e := v556251.w034898 (ι := Unit) n.pt.2
  rw [v556251.w972527] at e
  rw [v.w557385, e, show v.T.tow738040.w907786 n.pt.1 = 0 from h0, mul_zero]

theorem w228073 {n : v.T.tow738040.X} (hb : v.T.v992012 n.pt.1 φ) {S S' : 𝔏}
    (h : S ≤ S') :
    |v.T.w605439 (v.w199037 S') n.pt.1 - v.T.w605439 (v.w199037 S) n.pt.1| ≤ φ * (val S' - val S) := by
  simpa only [v.w324993] using
    v556251.w447706 (v.pure S) (v.pure S') (v.w199037.mono h) n.pt.2 hb

theorem w493107 (hy : y.v804745 R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.tow738040.X}
    (h0 : v.w907786 n = 0) (hb : v.T.v992012 n.pt.1 φ) {C : ℤ → 𝔏}
    (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i) (high : ∀ i : ℤ, C i ≤ y.step (i * δ))
    {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.w605439 (v.w199037 (C i)) n.pt.1| ≤
      δ * (2 * dist n v887503.o + φ) := by
  set z := y.v189190 δ 0 hδ
  have hz : v.b z n =
      δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.w605439 (v.w199037 (y.step (i * δ))) n.pt.1 := by
    rw [v.w832949 z (hy.w375817 hδ) n h0]
    exact hy.w272237 hδ (fun S => v.T.w605439 (v.w199037 S) n.pt.1) (v.w749349 n)
      (v.w865786 h0) hK
  have move : |v.b y n - v.b z n| ≤ 2 * δ * dist n v887503.o :=
    (v.w917559 y z h0).trans (by
    gcongr; simpa [v.w136977] using w560912.w756577 (θ := 0) hδ y)
  have w274198 := w188149 (fun i : ℤ => val (y.step (i * δ))) (-K) (2 * K)
  rw [show -(K : ℤ) + ((2 * K : ℕ) : ℤ) = K by push_cast; ring] at w274198
  have vb : ∀ a b : 𝔏, val a - val b ≤ 1 := fun a b => by
    linarith [w694147.w021539 a, w694147.w919790 b, v.w136977]
  have steps : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K,
      (v.T.w605439 (v.w199037 (y.step (i * δ))) n.pt.1 - v.T.w605439 (v.w199037 (C i)) n.pt.1)| ≤ φ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ =>
      (v.w228073 hb (high i)).trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (w919496.w472769 (low i)) _) hφ)).trans ?_
    rw [← Finset.mul_sum, w274198]
    exact mul_le_of_le_one_right hφ (vb _ _)
  rw [Finset.sum_sub_distrib, abs_le] at steps
  rw [abs_le] at move ⊢
  have u := mul_le_mul_of_nonneg_left steps.2 hδ.le
  have w := mul_le_mul_of_nonneg_left steps.1 hδ.le
  constructor <;> linarith

end w877358

end w357961
