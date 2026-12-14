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
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin A hA).1, (T.fin B hB).2⟩) (T.w668624 A _ B)

theorem w083358 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (w573381 : T.tow738040.w907786 B ≤ T.tow738040.w907786 A) : A = B := by
  have le : (⟨A, hA⟩ : T.L Unit) ≤ ⟨B, hB⟩ := h
  exact congrArg Subtype.val (le.eq_or_lt.resolve_right fun lt => (T.w391940 Unit lt).not_ge w573381)

theorem w190289 (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) : A ≤ B := by
  refine T.strict ((ENNReal.toReal_eq_zero_iff _).1 ?_ |>.resolve_right hfin)
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε) ENNReal.toReal_nonneg

theorem w432352 (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) : (T.rel (T.w857491 (-ε) n) n).toReal = ε := by
  have hC := T.w455080 _ hn
  have le : n ≤ T.w857491 (-ε) n := (w033000 hC).ge.trans (w884251 (by linarith) hC)
  have := w629995 (w366062 (-ε) hn) hn
  rw [v498322, T.w644840 le, w823448 _ hn] at this
  simpa using this

theorem w604725 (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.w857491 (-ε) n) : A ≤ n := by
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.w857491 (-ε) n) n := fun ε hε =>
    (T.w668624 A _ n).trans (by rw [T.w644840 (h ε hε), zero_add])
  have fin := fun ε => w281279 (w366062 (-ε) hn) hn
  exact w190289 (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε =>
    (ENNReal.toReal_mono (fin ε) (key ε hε)).trans (w432352 hn hε.le).le

theorem v992012.w857491 {φ : ℝ} (h : T.v992012 n φ) (hn : n ∈ T.C Unit) (t : ℝ) : T.v992012 (T.w857491 t n) (φ + |t|) := by
  have ho := fun s => T.w647272 s _ (w323218 (T := T))
  constructor
  · refine (w884251 (show t + φ ≤ _ by linarith [le_abs_self t]) w323218).trans ?_
    rw [w571527 _ _ w323218]
    exact (w369498 t (ho _) hn).2 h.1
  · refine le_trans ?_ (w884251 (show _ ≤ t + -φ by linarith [neg_abs_le t]) w323218)
    rw [w571527 _ _ w323218]
    exact (w369498 t hn (ho _)).2 h.2
end v556251

namespace w877358
variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) {y : w560912 𝔏} {R φ δ : ℝ}

theorem w148507 (hy : y.v804745 R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.w857491 (-β) (v.w199037 (y.step β)) ≤ n) : (v.w893878 y).pt.1 ≤ n := by
  refine v556251.w190289 (v556251.w281279 (v.w893878 y).pt.2 hn) fun δ hδ => ?_
  have le : (v.w893878 (y.v189190 δ 0 hδ)).pt.1 ≤ n := by
    refine (v.w255624 _ (hy.w375817 hδ)).2 ?_
    rintro _ ⟨β, rfl⟩
    exact ((v556251.w369498 _ (v.pure _).1 (v.pure _).1).2 (v.w199037.mono (w560912.w299680 y hδ β))).trans (h β)
  have h₁ : v.T.rel (v.w893878 y).pt.1 n ≤ v.T.rel (v.w893878 y).pt.1 (v.w893878 (y.v189190 δ 0 hδ)).pt.1 :=
    (v.T.w668624 _ _ n).trans (by rw [v.T.w644840 le, add_zero])
  have h₂ := v.w905990.dist_le_mul y (y.v189190 δ 0 hδ)
  have h₃ := w560912.w756577 (θ := 0) hδ y
  rw [v.w136977, Real.sqrt_one, mul_one] at h₃
  rw [NNReal.coe_one, one_mul] at h₂
  exact (ENNReal.toReal_mono (v556251.w281279 (v.w893878 y).pt.2 (v.w893878 _).pt.2) h₁).trans
    ((v556251.w075919 _ _).trans (h₂.trans h₃))

theorem w917559 (y y' : w560912 𝔏) {n} (h0 : v.w907786 n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n v887503.o := by
  have h := (v.w453492 y y').2.2.2.2 n v887503.o h0 v.w464316
  rw [v.w206923, v.w206923, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (w560912.w937714 v.w136977 y y') dist_nonneg)

theorem w388680 (y : w560912 𝔏) {n n'} (h0 : v.w907786 n = 0) (w918091 : v.w907786 n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * w225675 y * dist n n' := by
  have zero : ∀ n, v.b 0 n = 0 := fun n => by simpa using v.w110835 0 0 0 n
  have h := (v.w453492 y 0).2.2.2.2 n n' h0 w918091
  rw [zero, zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (w560912.w937714 v.w136977 y 0) dist_nonneg)

theorem w749349 (n : v.T.tow738040.X) : v.T.w605439 (v.w199037 ⊥) n.pt.1 = 0 := by
  rw [v.w422231, v556251.w753899 n.pt.2]

theorem w865786 {n : v.T.tow738040.X} (h0 : v.w907786 n = 0) : v.T.w605439 (v.w199037 ⊤) n.pt.1 = 0 := by
  have := v556251.w034898 (ι := Unit) n.pt.2
  rw [v556251.w972527] at this
  rw [v.w557385, this]
  exact mul_eq_zero_of_right _ h0

theorem w228073 {n : v.T.tow738040.X} (hb : v.T.v992012 n.pt.1 φ) {S S' : 𝔏} (h : S ≤ S') :
    |v.T.w605439 (v.w199037 S') n.pt.1 - v.T.w605439 (v.w199037 S) n.pt.1| ≤ φ * (val S' - val S) := by
  rw [← v.w324993, ← v.w324993]
  exact v556251.w447706 (v.pure S) (v.pure S') (v.w199037.mono h) n.pt.2 hb

theorem w493107 (hy : y.v804745 R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.tow738040.X} (h0 : v.w907786 n = 0)
    (hb : v.T.v992012 n.pt.1 φ) {C : ℤ → 𝔏} (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i)
    (high : ∀ i : ℤ, C i ≤ y.step (i * δ)) {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.w605439 (v.w199037 (C i)) n.pt.1| ≤
      δ * (2 * dist n v887503.o + φ) := by
  have h₁ := v.w917559 y (y.v189190 δ 0 hδ) h0
  have h₂ := w560912.w756577 (θ := 0) hδ y
  rw [v.w136977, Real.sqrt_one, mul_one] at h₂
  rw [v.w832949 _ (hy.w375817 hδ) n h0, hy.w272237 hδ (fun S => v.T.w605439 (v.w199037 S) n.pt.1)
    (v.w749349 n) (v.w865786 h0) hK] at h₁
  have h₃ : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.w605439 (v.w199037 (y.step (i * δ))) n.pt.1 -
      ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.w605439 (v.w199037 (C i)) n.pt.1| ≤ φ := by
    have w274198 := w188149 (fun i => val (y.step (i * δ))) (-K) (2 * K)
    rw [show -(K : ℤ) + (2 * K : ℕ) = K by push_cast; ring] at w274198
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, φ * (val (y.step (i * δ)) - val (y.step ((i + 1 : ℤ) * δ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
            (v.w228073 hb (high i)).trans <|
              mul_le_mul_of_nonneg_left (sub_le_sub_left (w919496.w472769 (low i)) _) hφ
      _ ≤ φ := by
          rw [← Finset.mul_sum, w274198]
          refine mul_le_of_le_one_right hφ ?_
          linarith [w694147.w021539 (y.step ((-K + 1 : ℤ) * δ)), w694147.w919790 (y.step ((K + 1 : ℤ) * δ)),
            v.w136977]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, mul_sub] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := n) (y := v887503.o))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₄).trans ?_)
  linarith
end w877358

end w357961
