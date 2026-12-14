module
public import P.M90161
import P.M83406
import P.M68759
import P.M36691
import P.M26432
import P.M46035
import P.M19234
import P.M93060
import P.M56492
import P.M38890
import P.M61067

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.w982185
open w357961 w903466 v767560 w080701

namespace w547940

def w271584 {K : Type} [Field K] (W : w058570 K) (y : W.M.F) : Prop := ∀ c, y.step c ∈ W.v160903

theorem w078467 {K : Type} [Field K] {W : w058570 K} {x : w142571 v642603} (hx : x.v818032) : w271584 W (W.F x) :=
  fun c => ⟨x, c, hx, rfl⟩

theorem w271584.v189190 {K : Type} [Field K] {W : w058570 K} {y : W.M.F} (h : w271584 W y) (δ θ : ℝ)
    (hδ : 0 < δ) : w271584 W (y.v189190 δ θ hδ) :=
  fun a => h _

theorem w271584.v311397 {K : Type} [Field K] {W : w058570 K} {y : W.M.F} (h : w271584 W y) (R : ℝ≥0) :
    w271584 W (y.v311397 R) := by
  intro a
  show (if a ≤ -(R : ℝ) then ⊤ else if a ≤ (R : ℝ) then y.step a else ⊥) ∈ W.v160903
  split_ifs
  · exact W.w558743
  · exact h a
  · exact W.w440099

theorem w020530 {K : Type} [Field K] {W : w058570 K} (hm : v296260 (W.M.Sub Unit) = 1) {y : W.M.F}
    (h : w271584 W y) {ε : ℝ} (hε : 0 < ε) :
    ∃ y' : W.M.F, (Set.range y'.step).Finite ∧ w271584 W y' ∧ dist y y' < ε := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (w560912.w829514 (y.v189190 (ε / 2) 0 hδ))).2 (ε / 2) hδ).exists
  refine ⟨(y.v189190 (ε / 2) 0 hδ).v311397 n, w560912.w884666 y 0 hδ n, (h.v189190 _ _ _).v311397 _, ?_⟩
  have h1 : dist y (y.v189190 (ε / 2) 0 hδ) ≤ ε / 2 := by
    simpa [hm] using w560912.w756577 (θ := 0) hδ y
  calc dist y ((y.v189190 (ε / 2) 0 hδ).v311397 n)
      ≤ dist y (y.v189190 (ε / 2) 0 hδ) + dist (y.v189190 (ε / 2) 0 hδ) ((y.v189190 (ε / 2) 0 hδ).v311397 n) :=
        dist_triangle _ _ _
    _ < ε := by linarith

end w547940

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L) (p : v921748 L) {y z : h.W.M.F}

theorem w305464 (g : w354531 v642603) (y : h.W.M.F) (hy : (Set.range y.step).Finite) :
    (h.v485645 p).w893878 (h.W.v481252 g y) = (h.w167406 p).w640331 g ((h.v485645 p).w893878 y) := by
  have w495259 : (Set.range (h.W.v481252 g y).step).Finite := by
    have e : Set.range (h.W.v481252 g y).step = (fun S => (h.W.act.hom g).app Unit S) '' Set.range y.step := by
      ext U; simp [h.W.w372066]
    rw [e]; exact hy.image _
  have hu := (h.v485645 p).w255624 y hy
  have hw := (h.v485645 p).w255624 _ w495259
  have w420738 : ∀ (S : h.W.M.Sub Unit) (β : ℝ), (h.w683382 p).T.w857491 β ((h.w683382 p).w199037 S) ∈ (h.w683382 p).T.C Unit :=
    fun S β => (h.w683382 p).T.w647272 β _ ((h.w683382 p).w087250 S).1.1
  have key : ∀ β : ℝ, (h.w683382 p).T.w857491 (-β) ((h.w683382 p).w199037 ((h.W.v481252 g y).step β)) =
      (h.w167406 p).app g ((h.w683382 p).T.w857491 (-β) ((h.w683382 p).w199037 (y.step β))) := by
    intro β
    rw [h.W.w372066, ← h.w774904 p g]
    exact ((h.w167406 p).w857491 g (-β) _ ((h.w683382 p).w087250 _).1.1).symm
  set u := ((h.v485645 p).w893878 y).pt.1 with w428303
  set w := ((h.v485645 p).w893878 (h.W.v481252 g y)).pt.1 with w032782
  have w259060 : u ∈ (h.w683382 p).T.C Unit := (h.w683382 p).T.w455080 Unit ((h.v485645 p).w893878 y).pt.2
  have w901389 : w ∈ (h.w683382 p).T.C Unit := (h.w683382 p).T.w455080 Unit ((h.v485645 p).w893878 (h.W.v481252 g y)).pt.2
  have w399561 : w ≤ (h.w167406 p).app g u := by
    refine hw.2 ?_
    rintro _ ⟨β, rfl⟩
    show (h.w683382 p).T.w857491 (-β) ((h.w683382 p).w199037 ((h.W.v481252 g y).step β)) ≤ _
    rw [key, (h.w167406 p).v171196 g (w420738 _ _) w259060]
    exact hu.1 ⟨β, rfl⟩
  have w879885 : (h.w167406 p).app g⁻¹ w ∈ (h.w683382 p).T.C Unit := (h.w167406 p).mem g⁻¹ _ w901389
  have w400025 : (h.w167406 p).app g u ≤ w := by
    have e := (h.w167406 p).v886177 g w901389
    have : u ≤ (h.w167406 p).app g⁻¹ w := by
      refine hu.2 ?_
      rintro _ ⟨β, rfl⟩
      show (h.w683382 p).T.w857491 (-β) ((h.w683382 p).w199037 (y.step β)) ≤ _
      rw [← (h.w167406 p).v171196 g (w420738 _ _) w879885, e, ← key]
      exact hw.1 ⟨β, rfl⟩
    rw [← e]
    exact ((h.w167406 p).v171196 g w259060 w879885).2 this
  have heq : w = (h.w167406 p).app g u := le_antisymm w399561 w400025
  exact v887503.ext (Subtype.ext heq)

theorem w330228 (g : w354531 v642603) (y : h.W.M.F) (n : (h.v485645 p).T.tow738040.X) :
    (h.v485645 p).v885041 (h.W.v481252 g y) = (h.w167406 p).w640331 g ((h.v485645 p).v885041 y) ∧
      (h.v485645 p).b (h.W.v481252 g y) ((h.w167406 p).w640331 g n) = (h.v485645 p).b y n := by
  refine (h.v485645 p).w635701 ((h.w167406 p).w640331 g) ((h.w167406 p).w733720 g) (h.W.v481252 g)
    (h.W.w342734 g).continuous (fun ξ y => h.W.w527087 g ξ y) (fun y => ?_)
    (fun y hy => w305464 h p g y hy) y n
  show h.W.v481252 g (y.v933416 (-y.v463997)) = (h.W.v481252 g y).v933416 (-(h.W.v481252 g y).v463997)
  rw [h.W.w136304, h.W.w882102]

theorem w275783 (g : w354531 v642603) (y : h.W.M.F) :
    (h.v485645 p).v885041 (h.W.v481252 g y) = (h.w167406 p).w640331 g ((h.v485645 p).v885041 y) :=
  (w330228 h p g y v887503.o).1

theorem w115964 (g : w354531 v642603) (z : h.W.M.F) (n : (h.v485645 p).T.tow738040.X) :
    (h.v485645 p).b (h.W.v481252 g z) ((h.w167406 p).w640331 g n) = (h.v485645 p).b z n :=
  (w330228 h p g z n).2

theorem w153343 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) :
    dist ((h.v485645 p).v885041 (h.W.F x)) ((h.v485645 p).v885041 (h.W.F x')) = dist (h.W.F x).w219048 (h.W.F x').w219048 := by
  set v := h.v485645 p with w573381
  have hex : ∀ {a b : h.W.M.F}, w547940.w271584 h.W a → w547940.w271584 h.W b → ∀ c c',
      v.w199037 (a.step c ⊔ b.step c') = v.w199037 (a.step c) ⊔ v.w199037 (b.step c') := by
    intro a b ha hb c c'
    exact h.w824971 p _ (ha c) _ (hb c')
  have ha : w547940.w271584 h.W (h.W.F x).w219048 := fun c => w547940.w078467 hx _
  have hb : w547940.w271584 h.W (h.W.F x').w219048 := fun c => w547940.w078467 hx' _
  show dist (v.w893878 (h.W.F x).w219048) (v.w893878 (h.W.F x').w219048) = _
  have w994276 : ∀ y z : h.W.M.F, dist (v.w893878 y) (v.w893878 z) ≤ dist y z := fun y z => by
    simpa using v.w905990.dist_le_mul y z
  refine le_antisymm (w994276 _ _) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨a', fa, pa, w015032⟩ := w547940.w020530 v.w136977 ha (ε := ε / 4) (by positivity)
  obtain ⟨b', fb, pb, w271599⟩ := w547940.w020530 v.w136977 hb (ε := ε / 4) (by positivity)
  have e := w454377.w988983 v fa fb (hex pa pb)
  have l1 := w994276 (h.W.F x).w219048 a'
  have w079641 := w994276 (h.W.F x').w219048 b'
  have t1 := dist_triangle4 (h.W.F x).w219048 a' b' (h.W.F x').w219048
  have t2 := dist_triangle4 (v.w893878 a') (v.w893878 (h.W.F x).w219048) (v.w893878 (h.W.F x').w219048) (v.w893878 b')
  have c1 := dist_comm (v.w893878 a') (v.w893878 (h.W.F x).w219048)
  have c2 := dist_comm b' (h.W.F x').w219048
  linarith

theorem w099375 (y z : h.W.M.F) : w530770 y.w219048 z.w219048 ≤ (h.v485645 p).b y ((h.v485645 p).v885041 z) :=
  ((h.v485645 p).w429547 y z).1

theorem w934199 (y z : h.W.M.F) : w530770 y.w219048 z.w219048 ≤ w530770 (h.w420401 p y).w219048 (h.w420401 p z).w219048 := by
  have e := w507421.w191662 (h.res p) y.w219048 z.w219048
  rw [w507421.w767305, w507421.w767305] at e
  exact e

end w883580.Field.w982185
