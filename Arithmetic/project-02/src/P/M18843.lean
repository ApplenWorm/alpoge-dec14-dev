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

theorem w557385 : v.w199037 ⊤ = v.T.o := v.pre.w557385
theorem w422231 : v.w199037 ⊥ = ⊥ := v.pre.w422231
theorem w905990 : LipschitzWith 1 v.w893878 := by
  refine LipschitzWith.mk_one fun y y' => ?_
  have closed : IsClosed {p : w560912 𝔏 × w560912 𝔏 | dist (v.w893878 p.1) (v.w893878 p.2) ≤ dist p.1 p.2} :=
    isClosed_le ((v.w197083.comp continuous_fst).dist (v.w197083.comp continuous_snd)) continuous_dist
  refine closure_minimal (fun p hp => ?_) closed (w560912.w524577.prod w560912.w524577 (y, y'))
  exact (v.w010413 hp.1).v591684 (v.w010413 hp.2) (w560912.w408578 hp.1) (w560912.w408578 hp.2)
theorem w023221 (y : w560912 𝔏) : v.w907786 (v.w893878 y) = y.v463997 :=
  w642352 (v887503.w383946.comp v.w197083) w560912.w395044 (fun _ hz =>
    ((v.w010413 hz).w907786 (w560912.w408578 hz)).trans (w560912.w408578 hz).w499633.symm) y
theorem w495249 (y : w560912 𝔏) (c : ℝ) : (v.w893878 (y.v933416 c)).pt.1 = v.T.w857491 (-c) (v.w893878 y).pt.1 := by
  have iso : Isometry (v887503.shift c : v.T.tow738040.X → _) := Isometry.of_dist_eq (v887503.w071193 c)
  have e : v.w893878 (y.v933416 c) = (v.w893878 y).shift c := by
    refine w642352 (v.w197083.comp (w560912.w842354 c).continuous) (iso.continuous.comp v.w197083)
      (fun z hz => w995036 ?_) y
    exact ((v.w010413 (w560912.w083121 hz c)).unique ((v.w010413 hz).w857491 (w560912.w408578 hz) c)).trans
      (w380054 c _).symm
  rw [e, v887503.w488223, w380054]
theorem w261241 (y : w560912 𝔏) : (v.v885041 y).pt.1 = v.T.w857491 y.v463997 (v.w893878 y).pt.1 := by
  rw [v885041, w560912.w219048, w495249, neg_neg]
private theorem w019107 : v.w893878 0 = v887503.o :=
  w995036 (((v.w010413 w560912.v926655).unique w326057).trans w848476.symm)
theorem w016002 : v.v885041 0 = v887503.o := by rw [v885041, w560912.w598705, w019107]
theorem w870149 (y : w560912 𝔏) : v.v885041 y ∈ v.B := v.w662393 _
theorem w464316 : v.w907786 v887503.o = 0 := v.T.tow738040.w464316 Unit

private theorem w206075 (y : w560912 𝔏) : dist (v.w893878 y) v887503.o = w225675 y :=
  w642352 (v.w197083.dist continuous_const) (continuous_id.dist continuous_const)
    (fun _ hz => (v.w010413 hz).w904648 (w560912.w408578 hz)) y
private theorem w077750 (y : w560912 𝔏) : w375085 (fun ξ : ℝ≥0 => v.w893878 (ξ • y)) (w225675 y) := fun s t => by
  refine le_antisymm ((v.w905990.dist_le_mul _ _).trans_eq ?_) ?_
  · rw [NNReal.coe_one, one_mul, w520121 y s t]
  · have := abs_dist_sub_le (v.w893878 (s • y)) (v.w893878 (t • y)) v887503.o
    rwa [w206075, w206075, w889675, w889675, ← sub_mul, abs_mul, abs_of_nonneg (w603083 y),
      mul_comm] at this
private theorem w504797 (ξ : ℝ≥0) (y : w560912 𝔏) : v.v885041 (ξ • y) = v.w893878 (ξ • y.w219048) := by rw [v885041, w560912.w500733]
private theorem w993595 (y : w560912 𝔏) : w375085 (fun ξ : ℝ≥0 => v.v885041 (ξ • y)) (w225675 y.w219048) := by
  simp only [w504797]
  exact v.w077750 y.w219048
private theorem w452192 (y : w560912 𝔏) : v.v885041 ((0 : ℝ≥0) • y) = v887503.o := by rw [w903466.v720974, w016002]

theorem w832949 (y : w560912 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.w907786 n = 0) :
    v.b y n = ∫ β, v.T.w605439 (v.w199037 (y.step β)) n.pt.1 := by
  have hy' : (Set.range y.w219048.step).Finite := w560912.w083121 hy _
  rw [b, w725332 (P := v.pre) hy' (fun ξ => ?_) (v.w993595 y) (v.w452192 y),
    ← integral_sub_right_eq_self (fun β => v.T.w605439 (v.w199037 (y.step β)) n.pt.1) (-y.v463997)]
  · refine integral_congr_ae (.of_forall fun β => ?_)
    rw [w941489, show v.T.tow738040.w907786 n.pt.1 = 0 from h0, ite_self, sub_zero]
    rfl
  · rw [w504797]
    exact v.w010413 (w560912.w534226 hy' ξ)
theorem w453492 (y y' : w560912 𝔏) : dist (v.v885041 y) (v.v885041 y') ≤ dist y.w219048 y'.w219048 ∧ v.w907786 (v.v885041 y) = 0 ∧
    w375085 (fun ξ : ℝ≥0 => v.v885041 (ξ • y)) (w225675 y.w219048) ∧ v.v885041 ((0 : ℝ≥0) • y) = v887503.o ∧
    ∀ n n', v.w907786 n = 0 → v.w907786 n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.w219048 y'.w219048 * dist n n' := by
  refine ⟨by simpa [v885041] using v.w905990.dist_le_mul y.w219048 y'.w219048, by rw [v885041, w023221, w560912.w432460 v.w136977],
    v.w993595 y, v.w452192 y, fun n n' _ _ => ?_⟩
  refine (v.w993595 y).w755497 (v.w993595 y') (fun t => ?_) n n'
  refine (v.w905990.dist_le_mul _ _).trans_eq ?_
  rw [w560912.w500733, w560912.w500733, w903466.v039638, NNReal.coe_one, one_mul, mul_comm]
theorem w206923 (y : w560912 𝔏) : v.b y v887503.o = 0 := by
  rw [← v.w452192 y]
  exact w760464 fun ξ : ℝ≥0 => v.v885041 (ξ • y)
theorem w110835 (ξ : ℝ≥0) (c : ℝ) (y : w560912 𝔏) (n) : v.b ((ξ • y).v933416 c) n = ξ * v.b y n := by
  have e : (fun t : ℝ≥0 => v.v885041 (t • (ξ • y).v933416 c)) = fun t : ℝ≥0 => v.v885041 ((t * ξ) • y) := funext fun t => by
    rw [v.w504797 t, v.w504797 (t * ξ), w560912.w859308 v.w136977, w560912.w500733 ξ, mul_smul t ξ]
  rw [b, e]
  exact (v.w993595 y).w555911 ξ n
theorem w144505 (y : w560912 𝔏) : w496661 (v.b y) := fun n n' t ht => by
  simp only [b]
  exact w561878 (v.w993595 y) n n' t ht
theorem w459121 (y : w560912 𝔏) (n) : |v.b y n| ≤ w225675 y.w219048 * dist n v887503.o := by
  have := (v.w993595 y).w520789 n v887503.o
  rwa [show w427330 (fun ξ : ℝ≥0 => v.v885041 (ξ • y)) v887503.o = 0 from v.w206923 y, sub_zero] at this
theorem w128974 (y : w560912 𝔏) : dist (v.v885041 y) v887503.o = w225675 y.w219048 := v.w206075 y.w219048
theorem w456682 : w248633 {n ∈ v.B | v.w907786 n = 0} :=
  v.w014900.v003453 (v887503.w456682 ⟨v887503.o, v.w464316⟩) ⟨v.v885041 0, v.w870149 0, v.w016002 ▸ v.w464316⟩
theorem w429547 (y z : w560912 𝔏) : w530770 y.w219048 z.w219048 ≤ v.b y (v.v885041 z) ∧ ∀ n, v.w907786 n = 0 →
    dist n (v.v885041 y) ^ 2 ≤ dist n v887503.o ^ 2 + w225675 y.w219048 ^ 2 - 2 * v.b y n := by
  constructor
  · rw [← w853980]
    refine le_of_tendsto_of_tendsto' ((w520121 y.w219048).w071807 z.w219048) ((v.w993595 y).w071807 (v.v885041 z))
      fun t => ?_
    have short : dist (v.v885041 z) (v.v885041 (t • y)) ≤ dist z.w219048 (t • y.w219048) := w560912.w500733 t y ▸ (v.w453492 z (t • y)).1
    rw [w333742, w333742, (w520121 y.w219048).w697668, (v.w993595 y).w697668]
    gcongr
  · intro n _
    have := (v.w993595 y).w402216 n
    rwa [one_smul, w452192] at this
theorem w635701 (g : v.T.tow738040.X → v.T.tow738040.X) (hg : Isometry g) (γ : w560912 𝔏 → w560912 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.w219048 = (γ y).w219048)
    (h : ∀ y, (Set.range y.step).Finite → v.w893878 (γ y) = g (v.w893878 y)) (y : w560912 𝔏) (n) :
    v.v885041 (γ y) = g (v.v885041 y) ∧ v.b (γ y) (g n) = v.b y n := by
  have w355381 : ∀ z, v.v885041 (γ z) = g (v.v885041 z) := fun z => by
    rw [v885041, ← hc]
    exact w642352 (v.w197083.comp hγ) (hg.continuous.comp v.w197083) h z.w219048
  refine ⟨w355381 y, ?_⟩
  simp only [b, ← hs, w355381]
  exact w011339 hg _ n
end w877358

end w357961
