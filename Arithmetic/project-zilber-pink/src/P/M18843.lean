module
public import P.M35644
public import P.M47425
public import P.M54380
public import P.M58991
import P.M64608

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

theorem v556251.w480488 (T : v556251) {𝔏 : Type} [w694147 𝔏] (hm : v296260 𝔏 = 1) (w199037 : 𝔏 →o T.tov747052.Sub Unit)
    (pure : ∀ S, T.v229830 (w199037 S)) (w324993 : ∀ S, T.v857391 (w199037 S) = val S) :
    ∃ w893878 : w560912 𝔏 → T.tow738040.X, Continuous w893878 ∧ ∀ y : w560912 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.w857491 (-β) (w199037 (y.step β))) (w893878 y).pt.1 :=
  v556251.w286355.w480488 ⟨hm, w199037, pure, w324993⟩

structure w877358 (𝔏 : Type) [w694147 𝔏] where
  T : v556251
  w136977 : v296260 𝔏 = 1
  w199037 : 𝔏 →o T.tov747052.Sub Unit
  pure : ∀ S, T.v229830 (w199037 S)
  w324993 : ∀ S, T.v857391 (w199037 S) = val S
  B : Set T.tow738040.X
  w014900 : w248633 B
  w893878 : w560912 𝔏 → T.tow738040.X
  w662393 : ∀ y, w893878 y ∈ B
  w197083 : Continuous w893878
  w255624 : ∀ y : w560912 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.w857491 (-β) (w199037 (y.step β))) (w893878 y).pt.1

namespace w877358
variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)
def w907786 (n : v.T.tow738040.X) : ℝ := v.T.tow738040.w907786 n.pt.1
def v885041 (y : w560912 𝔏) : v.T.tow738040.X := v.w893878 y.w219048
def b (y : w560912 𝔏) (n : v.T.tow738040.X) : ℝ := w427330 (fun ξ : ℝ≥0 => v.v885041 (ξ • y)) n
def w317291 (T : v556251) (hm : v296260 𝔏 = 1) (w199037 : 𝔏 →o T.tov747052.Sub Unit)
    (pure : ∀ S, T.v229830 (w199037 S)) (w324993 : ∀ S, T.v857391 (w199037 S) = val S) : w877358 𝔏 where
  T := T
  w136977 := hm
  w199037 := w199037
  pure := pure
  w324993 := w324993
  B := Set.univ
  w014900 := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨v887503.o, trivial⟩⟩
  w893878 := (T.w480488 hm w199037 pure w324993).choose
  w662393 _ := trivial
  w197083 := (T.w480488 hm w199037 pure w324993).choose_spec.1
  w255624 := (T.w480488 hm w199037 pure w324993).choose_spec.2

open v556251.w286355

private def pre : v.T.w286355 𝔏 := ⟨v.w136977, v.w199037, v.pure, v.w324993⟩

private theorem w010413 {y : w560912 𝔏} (hy : (Set.range y.step).Finite) : v.pre.w945424 y.step (v.w893878 y).pt.1 :=
  v.w255624 y hy

private theorem w642352 {Y : Type} [MetricSpace Y] {f g : w560912 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : w560912 𝔏, (Set.range y.step).Finite → f y = g y) (y : w560912 𝔏) : f y = g y :=
  congrFun (hf.ext_on w560912.w524577 hg h) y

theorem w557385 : v.w199037 ⊤ = v.T.o := v556251.w286355.w557385 v.pre
theorem w422231 : v.w199037 ⊥ = ⊥ := v556251.w286355.w422231 v.pre

theorem w905990 : LipschitzWith 1 v.w893878 :=
  LipschitzWith.mk_one <| isClosed_property2 (p := fun a a' => dist (v.w893878 a) (v.w893878 a') ≤ dist a a')
    w560912.w524577.denseRange_val
    (isClosed_le ((v.w197083.comp continuous_fst).dist (v.w197083.comp continuous_snd)) continuous_dist)
    fun a a' => (v.w010413 a.2).v591684 (v.w010413 a'.2) (w560912.w408578 a.2) (w560912.w408578 a'.2)

private theorem v576431 (a b : w560912 𝔏) : dist (v.w893878 a) (v.w893878 b) ≤ dist a b := by
  simpa using v.w905990.dist_le_mul a b

private theorem w019107 : v.w893878 0 = v887503.o :=
  w995036 ((IsLUB.unique (v.w010413 w560912.v926655) w326057).trans w848476.symm)

private theorem w206075 (y : w560912 𝔏) : dist (v.w893878 y) v887503.o = w225675 y :=
  w642352 (v.w197083.dist continuous_const)
    (continuous_id.dist continuous_const) (fun _ hy => (v.w010413 hy).w904648 (w560912.w408578 hy)) y

private theorem w077750 (y : w560912 𝔏) : w375085 (fun ξ : ℝ≥0 => v.w893878 (ξ • y)) (w225675 y) := fun s t => by
  refine le_antisymm ((v.v576431 _ _).trans_eq (w903466.w520121 y s t)) ?_
  have h := abs_dist_sub_le (v.w893878 (s • y)) (v.w893878 (t • y)) v887503.o
  rwa [v.w206075, v.w206075, w903466.w889675, w903466.w889675, ← sub_mul, abs_mul,
    abs_of_nonneg (w903466.w603083 y), mul_comm] at h

private theorem w504797 (ξ : ℝ≥0) (y : w560912 𝔏) : v.v885041 (ξ • y) = v.w893878 (ξ • y.w219048) :=
  congrArg v.w893878 (w560912.w500733 ξ y)

private theorem w993595 (y : w560912 𝔏) : w375085 (fun ξ : ℝ≥0 => v.v885041 (ξ • y)) (w225675 y.w219048) := by
  simpa only [v.w504797] using v.w077750 y.w219048

private theorem w452192 (y : w560912 𝔏) : v.v885041 ((0 : ℝ≥0) • y) = v887503.o := by
  rw [v.w504797, w903466.zero_smul', v.w019107]

private theorem w461905 (y : w560912 𝔏) (n : v.T.tow738040.X) :
    v.b y n = w427330 (fun ξ : ℝ≥0 => v.w893878 (ξ • y.w219048)) n :=
  congrArg (w427330 · n) (funext fun ξ => v.w504797 ξ y)

theorem w023221 (y : w560912 𝔏) : v.w907786 (v.w893878 y) = y.v463997 :=
  w642352 (f := fun y => v.w907786 (v.w893878 y)) (v887503.w383946.comp v.w197083) w560912.w395044
    (fun y hy => by rw [w907786, (v.w010413 hy).w907786 (w560912.w408578 hy), (w560912.w408578 hy).w499633]) y

theorem w495249 (y : w560912 𝔏) (c : ℝ) : (v.w893878 (y.v933416 c)).pt.1 = v.T.w857491 (-c) (v.w893878 y).pt.1 := by
  have e : v.w893878 (y.v933416 c) = (v.w893878 y).shift c := by
    refine w642352 (f := fun y => v.w893878 (y.v933416 c)) (g := fun y => (v.w893878 y).shift c)
      (v.w197083.comp (w560912.w842354 c).continuous)
      ((Isometry.of_dist_eq fun F G => v887503.w071193 c F G).continuous.comp v.w197083) (fun y hy => ?_) y
    refine w995036 (IsLUB.unique (v.w010413 (w560912.w083121 hy c)) ?_)
    rw [v887503.w488223, w380054]
    exact (v.w010413 hy).w857491 (w560912.w408578 hy) c
  rw [e, v887503.w488223, w380054]

theorem w261241 (y : w560912 𝔏) : (v.v885041 y).pt.1 = v.T.w857491 y.v463997 (v.w893878 y).pt.1 := by
  show (v.w893878 (y.v933416 (-y.v463997))).pt.1 = _
  rw [w495249, neg_neg]

theorem w016002 : v.v885041 0 = v887503.o := (congrArg v.w893878 w560912.w598705).trans v.w019107

theorem w870149 (y : w560912 𝔏) : v.v885041 y ∈ v.B := v.w662393 _

theorem w464316 : v.w907786 v887503.o = 0 := by rw [← v.w019107, w023221, w560912.w745794]

theorem w832949 (y : w560912 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.w907786 n = 0) :
    v.b y n = ∫ β, v.T.w605439 (v.w199037 (y.step β)) n.pt.1 := by
  have hc : (Set.range y.w219048.step).Finite := w560912.w083121 hy _
  have w918091 : v.T.tow738040.w907786 n.pt.1 = 0 := h0
  rw [v.w461905, w725332 (P := v.pre) hc (fun ξ => v.w010413 (w560912.w534226 hc ξ))
    (v.w077750 y.w219048) (by rw [w903466.zero_smul', v.w019107]) n]
  simp only [w941489, w560912.w219048, w560912.w328518, w918091, ite_self, sub_zero]
  exact integral_sub_right_eq_self (fun β => v.T.w605439 (v.w199037 (y.step β)) n.pt.1) (-y.v463997)

theorem w453492 (y y' : w560912 𝔏) : dist (v.v885041 y) (v.v885041 y') ≤ dist y.w219048 y'.w219048 ∧ v.w907786 (v.v885041 y) = 0 ∧
    w375085 (fun ξ : ℝ≥0 => v.v885041 (ξ • y)) (w225675 y.w219048) ∧ v.v885041 ((0 : ℝ≥0) • y) = v887503.o ∧
    ∀ n n', v.w907786 n = 0 → v.w907786 n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.w219048 y'.w219048 * dist n n' := by
  refine ⟨v.v576431 _ _, (v.w023221 _).trans (w560912.w432460 v.w136977 _), v.w993595 y, v.w452192 y,
    fun n n' _ _ => (v.w993595 y).w755497 (v.w993595 y') (fun t => ?_) n n'⟩
  rw [v.w504797, v.w504797, mul_comm, ← w903466.w889043]
  exact v.v576431 _ _

theorem w206923 (y : w560912 𝔏) : v.b y v887503.o = 0 := by
  rw [b, ← v.w452192 y]
  exact w760464 _

theorem w110835 (ξ : ℝ≥0) (c : ℝ) (y : w560912 𝔏) (n) : v.b ((ξ • y).v933416 c) n = ξ * v.b y n := by
  rw [v.w461905, v.w461905, w560912.w859308 v.w136977, w560912.w500733,
    ← w375085.w555911 (v.w077750 y.w219048) ξ n]
  simp only [mul_smul]

theorem w144505 (y : w560912 𝔏) : w496661 (v.b y) := by
  unfold b
  exact w561878 (v.w993595 y)

theorem w459121 (y : w560912 𝔏) (n) : |v.b y n| ≤ w225675 y.w219048 * dist n v887503.o := by
  simpa only [← b.eq_1, w206923, sub_zero] using (v.w993595 y).w520789 n v887503.o

theorem w128974 (y : w560912 𝔏) : dist (v.v885041 y) v887503.o = w225675 y.w219048 := v.w206075 y.w219048

theorem w456682 : w248633 {n ∈ v.B | v.w907786 n = 0} :=
  v.w014900.v003453 (v887503.w456682 ⟨v887503.o, v.w464316⟩)
    ⟨v887503.o, v.w016002 ▸ v.w870149 0, v.w464316⟩

private theorem w347162 (u w : w560912 𝔏) : w530770 u w ≤ w427330 (fun ξ : ℝ≥0 => v.w893878 (ξ • u)) (v.w893878 w) := by
  have w617739 := v.w077750 u
  have lim := (w796493 (w225675 w ^ 2)).const_sub (w530770 u w)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim (w617739.w071807 _) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have sq := pow_le_pow_left₀ dist_nonneg (v.v576431 w (t • u)) 2
  rw [w903466.v758105 w, w903466.w889675, w903466.w659468, w903466.w044525 w u] at sq
  rw [w333742, w375085.w697668 w617739, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  nlinarith

theorem w429547 (y z : w560912 𝔏) : w530770 y.w219048 z.w219048 ≤ v.b y (v.v885041 z) ∧ ∀ n, v.w907786 n = 0 →
    dist n (v.v885041 y) ^ 2 ≤ dist n v887503.o ^ 2 + w225675 y.w219048 ^ 2 - 2 * v.b y n :=
  ⟨v.w461905 y _ ▸ v.w347162 _ _, fun n _ => by
    simpa only [one_smul, v.w452192, ← b.eq_1] using (v.w993595 y).w402216 n⟩

theorem w635701 (g : v.T.tow738040.X → v.T.tow738040.X) (hg : Isometry g) (γ : w560912 𝔏 → w560912 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.w219048 = (γ y).w219048)
    (h : ∀ y, (Set.range y.step).Finite → v.w893878 (γ y) = g (v.w893878 y)) (y : w560912 𝔏) (n) :
    v.v885041 (γ y) = g (v.v885041 y) ∧ v.b (γ y) (g n) = v.b y n := by
  have hu : ∀ w, v.v885041 (γ w) = g (v.v885041 w) := fun w => (congrArg v.w893878 (hc w)).symm.trans
    (w642352 (v.w197083.comp hγ) (hg.continuous.comp v.w197083) h _)
  refine ⟨hu y, ?_⟩
  simp only [b, ← hs, hu]
  exact w011339 hg _ n
end w877358

end w357961
