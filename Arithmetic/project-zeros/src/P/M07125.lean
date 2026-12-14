module
public import P.M37070
import P.M05757
import P.M33384
import P.M65838
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w771964
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N P : w322504.{0} K}
variable {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N} {c : w696799 (w921064 p) P}
structure w515450 (a : w696799 (w921064 p) M) (F : v954643 p → M.F) (H : w042895 p → M.F) : Prop where
  w062493 : ∀ (g : w921064 p) d, d ≠ 0 → a.w392085 g (F d) = F (g.1 d)
  w985462 : ∀ (g : w921064 p) φ, w736061 p φ → a.w392085 g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  w306921 : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  w524043 : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).v463997 = 0
  w224517 : w560912.w880964 (F (e p 0)) (H (w864331 p 0))
  w365569 : w530770 (F (e p 0)) (F (e p 1)) = 0
  w748445 : w530770 (F (e p 0)) (H (w864331 p 1)) = 0
  w332361 : w530770 (H (w864331 p 0)) (H (w864331 p 1)) = 0
  w357752 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  w958428 : H (w864331 p 0 + w864331 p 1) ⊞₂ H (w864331 p 1) = H (w864331 p 0) ⊞₂ H (w864331 p 1)
def w515450.w688782 {F H} (h : w515450 a F H) : v287062 a := { h with F := F, H := H }
def w202324.w746031 (d : w202324 a b) (X : v287062 a) : Prop := w560912.w880964 (d.w392085 (X.f 0)) (d.w392085 (X.h 0))
def w202324.w891620 (d : w202324 a b) (X : v287062 a) (Y : v287062 b) : Prop :=
  Y.f 0 = d.w392085 (X.f 0) ∧ Y.h 0 = d.w392085 (X.h 0)
namespace v287062
variable {X Y Z : v287062 a}
private theorem w676563 (hF : ∀ d, X.F d = Y.F d) (hH : ∀ φ, X.H φ = Y.H φ) : X = Y := by
  cases X; cases Y; simp only [v287062.mk.injEq]; exact ⟨funext hF, funext hH⟩
theorem w761470 (t : ℝ≥0) (X : v287062 a) : w515450 a (fun d => t • X.F d) fun φ => t • X.H φ
    where
  w062493 g d hd := by rw [w547964, X.w062493 g d hd]
  w985462 g φ hφ := by rw [w547964, X.w985462 g φ hφ]
  w306921 c d hc := by rw [X.w306921 c d hc]
  w524043 c φ hc := by rw [X.w524043 c φ hc]
  mean := by rw [w560912.w064075, X.mean, mul_zero]
  w224517 := X.w224517.smul t
  w365569 := by rw [w335579, X.w365569, mul_zero]
  w748445 := by rw [w335579, X.w748445, mul_zero]
  w332361 := by rw [w335579, X.w332361, mul_zero]
  w357752 := by rw [← w658576, ← w658576, X.w357752]
  w958428 := by rw [← w658576, ← w658576, X.w958428]
def smul (t : ℝ≥0) (X : v287062 a) : v287062 a := (w761470 t X).w688782
instance : SMul ℝ≥0 (v287062 a) := ⟨smul⟩
@[simp] theorem w532822 (t : ℝ≥0) (X : v287062 a) (d) : (t • X).F d = t • X.F d := rfl
@[simp] theorem w093968 (t : ℝ≥0) (X : v287062 a) (φ) : (t • X).H φ = t • X.H φ := rfl
theorem w836856 (h : v874542 X Y) : w515450 a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H
    φ where
  w062493 g d hd := by rw [w939713, X.w062493 g d hd, Y.w062493 g d hd]
  w985462 g φ hφ := by rw [w939713, X.w985462 g φ hφ, Y.w985462 g φ hφ]
  w306921 c d hc := by rw [X.w306921 c d hc, Y.w306921 c d hc]
  w524043 c φ hc := by rw [X.w524043 c φ hc, Y.w524043 c φ hc]
  mean := by rw [w560912.w115079, X.mean, Y.mean, add_zero]
  w224517 := Y.w224517.box X.w224517 h.1 h.2.1
  w365569 := w156306 X.w224517 Y.w224517 h.1 (w053063 X.w863753 0 1) (w053063 h.symm 0 1)
    (w053063 h 0 1) (w053063 Y.w863753 0 1) X.w365569 (w167991 h zero_ne_one) (w167991 h.symm
        zero_ne_one) Y.w365569
  w748445 := w156306 X.w224517 Y.w224517 h.1 (w285221 X.w863753 0 1) (w285221 h.symm 0 1)
    (w285221 h 0 1) (w285221 Y.w863753 0 1) X.w748445 (w405275 h zero_ne_one) (w405275 h.symm
        zero_ne_one) Y.w748445
  w332361 := w156306 X.w224517.symm Y.w224517.symm h.2.1.symm (w285221 X.w863753 0 1).symm
    (w285221 h.symm 0 1).symm (w285221 h 0 1).symm (w285221 Y.w863753 0 1).symm X.w332361
    (w708799 h zero_ne_one) (w708799 h.symm zero_ne_one) Y.w332361
  w357752 := by
    rw [w087571 h (w689043 0) (u := e p 0 + e p 1) (by simp) (v107074 1) (by simp),
        X.w357752,
      Y.w357752, ← w087571 h (w689043 0) (w551227 0) (v107074 1) (by simp)]
  w958428 := by
    rw [w318015 h w296495 (u := e p 0) (by simp) (w689043 1) (by simp),
        X.w958428,
      Y.w958428, ← w318015 h (w689043 0) (w551227 0) (w689043 1) (by simp)]
def box (X Y : v287062 a) (h : v874542 X Y) : v287062 a := (w836856 h).w688782
@[simp] theorem w265390 (h : v874542 X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem w527520 (h : v874542 X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def w499469 (X Y Z : v287062 a) : Prop := v874542 X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : v287062 a) : Prop := ∃ Y, w499469 X Y Z
theorem w467018 (h : v874542 X Y) : w499469 X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem w833960 (X : v287062 a) :
    w515450 (a.comp (v918804 p)) (fun d => X.H (w814820 d))
      fun φ => open Classical in if w736061 p φ then X.F (w603502 φ) else 0 where
  w062493 g d hd := by
    rw [w696799.w936682, X.w985462 _ _ (w883922 hd)]; exact congrArg X.H (w272574 g d)
  w985462 g φ hφ := by
    rw [if_pos hφ, if_pos (hφ.w246182 g), w696799.w936682, X.w062493 _ _ (w420937 hφ), w610687 g hφ]
  w306921 c d hc := by rw [w806892, X.w524043 c _ hc]
  w524043 c φ hc := by
    by_cases hφ : w736061 p φ
    · rw [if_pos (hφ.smul hc), if_pos hφ, w320261 hc hφ, X.w306921 c _ hc]
    · rw [if_neg (mt (w148590 hc).1 hφ), if_neg hφ]
  mean := by rw [w836425]; exact X.w564652 (w689043 0)
  w224517 := by rw [w836425, if_pos (w689043 0), w601462]; exact X.w224517.symm
  w365569 := by rw [w836425, w836425]; exact X.w332361
  w748445 := by rw [w836425, if_pos (w689043 1), w601462,
      w044525];  exact w405275 X.w863753 one_ne_zero
  w332361 := by rw [if_pos (w689043 0), if_pos (w689043 1), w601462,
      w601462];  exact X.w365569
  w357752 := by rw [w621666, w836425, w836425]; exact X.w958428
  w958428 := by
    rw [if_pos w296495, if_pos (w689043 1), if_pos (w689043 0),
        w014750, w601462,
      w601462]
    exact X.w357752
def v757872 (X : v287062 a) : v287062 (a.comp (v918804 p)) := (w833960 X).w688782
theorem w844366 (X : v287062 a) (d) : X.v757872.F d = X.H (w814820 d) := rfl
theorem w773050 (X : v287062 a) {φ} (h : w736061 p φ) : X.v757872.H φ = X.F (w603502 φ) := if_pos h
private theorem w252772 (X : v287062 a) {φ} (h : ¬w736061 p φ) : X.v757872.H φ = 0 := if_neg h
@[simp] theorem w150260 (X : v287062 a) (i) : X.v757872.f i = X.h i := congrArg X.H (w836425 i)
@[simp] theorem w810725 (X : v287062 a) (i) : X.v757872.h i = X.f i :=
  (w773050 X (w689043 i)).trans (congrArg X.F (w601462 i))
theorem w759493 (X : v287062 a) (ι : ℕ ↪ ℕ) :
    w515450 (a.comp (w121142 p ι)) (fun d => X.F (w166090 ι d)) fun φ => X.H (w946462 ι φ) := by
  obtain ⟨g, w573381, hφ⟩ := w126647 (p := p) ι
  exact
  { w062493 := fun g d hd => by
      rw [w696799.w936682, X.w062493 _ _ ((map_ne_zero_iff _ (w581928 ι)).2 hd), w364255]
    w985462 := fun g φ hφ => by rw [w696799.w936682,
            X.w985462 _ _ (hφ.w946462 ι)]; exact congrArg X.H (w111311 ι g φ)
    w306921 := fun c d hc => by rw [map_smul, X.w306921 c _ hc]
    w524043 := fun c φ hc => by rw [w665568, X.w524043 c _ hc]
    mean := by rw [w331788]; exact X.w292090 (v107074 _)
    w224517 := by rw [w331788, w404810]; exact w646004 X _
    w365569 := by rw [w331788, w331788]; exact w167991 X.w863753 (ι.injective.ne zero_ne_one)
    w748445 := by rw [w331788, w404810]; exact w405275 X.w863753 (ι.injective.ne zero_ne_one)
    w332361 := by rw [w404810, w404810]; exact w708799 X.w863753 (ι.injective.ne zero_ne_one)
    w357752 := by
      rw [← w573381 _ (by simp), ← w573381 (e p 1) (by simp), ← w573381 (e p 0) (by simp),
          ← X.w062493 g _ w373969,
        ← X.w062493 g _ (v107074 1), ← X.w062493 g _ (v107074 0), ← w939713, ← w939713, X.w357752]
    w958428 := by
      rw [← hφ _ (by simp), ← hφ (w864331 p 1) (by simp), ← hφ (w864331 p 0) (by simp),
        ← X.w985462 g _ w296495, ← X.w985462 g _ (w689043 1),
            ← X.w985462 g _ (w689043 0), ← w939713,
        ← w939713, X.w958428] }
def v163401 (X : v287062 a) (ι : ℕ ↪ ℕ) : v287062 (a.comp (w121142 p ι)) := (w759493 X ι).w688782
@[simp] theorem w832055 (X : v287062 a) (ι i) : (X.v163401 ι).f i = X.f (ι i) := congrArg X.F (w331788 ι i)
@[simp] theorem w121323 (X : v287062 a) (ι i) : (X.v163401 ι).h i = X.h (ι i)
    := congrArg X.H (w404810 ι i)
theorem w776580 (d : w202324 a b) (h : d.w746031 X) :
    w515450 b (fun v => d.w392085 (X.F v)) fun φ => d.w392085 (X.H φ) := by
  have k := fun {z} (hz : X.w628572 0 z) => w033369 d.tow976979 h hz
  exact
  { w062493 := fun g v w573381 => by rw [← d.w861383, X.w062493 g v w573381]
    w985462 := fun g φ hφ => by rw    [← d.w861383, X.w985462 g φ hφ]
    w306921 := fun c v hc => by       rw [X.w306921 c v hc]
    w524043 := fun c φ hc => by       rw [X.w524043 c φ hc]
    mean := (w321507 d.tow976979      _).trans X.mean
    w224517 := h
    w365569 := (w044525 _ _).trans    ((k (w053063 X.w863753 0 1)).2.1.trans ((w044525 _ _).trans
        X.w365569))
    w748445 := (w044525 _ _).trans    ((k (w285221 X.w863753 0 1)).2.1.trans ((w044525 _ _).trans
        X.w748445))
    w332361 := (w044525 _ _).trans    ((k (w285221 X.w863753 0 1)).2.2.trans ((w044525 _ _).trans
        X.w332361))
    w357752 := by
      rw [w661912, ← w814937          d h (w689043 0) (v := e p 0 + e p 1) (by simp)
        (X.w863753.w381038            (w689043 0) (by simp) (v107074 1) (.inl (by simp))),
            w661912 (d.w392085 _),
        ← w814937 d h (w689043        0) (w551227 0) (w053063 X.w863753 0 1),
            w661912 _ (X.F _),
        X.w357752, w661912]
    w958428 := by
      rw [w661912, ← w898253          d h w296495 (v := e p 0) (by simp)
        (X.w863753.w569088            w296495 (by simp) (w689043 1) (.inl (by simp))),
        w661912 (d.w392085 _),
            ← w898253 d h             (w689043 0) (w551227 0) (w285221 X.w863753 0 1),
        w661912 _ (X.H _), X.w958428, w661912] }
def map (X : v287062 a) (d : w202324 a b) (h : d.w746031 X) : v287062 b := (w776580 d h).w688782
theorem w217315 (i : w024512 a b) (X : v287062 a) : i.w954380.w746031 X :=
  (w253856 i.hom (i.w553964 Unit)).2 X.w224517
def w386463 (X : v287062 a) (i : w024512 a b) : v287062 b := X.map i.w954380 (w217315 i X)
@[simp] theorem w980612 (X : v287062 a) (i : w024512 a b) (v) : (X.w386463 i).F v = i.w392085 (X.F v) := rfl
@[simp] theorem w779975 (X : v287062 a) (i : w024512 a b) (φ) : (X.w386463 i).H φ = i.w392085 (X.H φ) := rfl
theorem w753386 (d : w202324 a b) (h : d.w746031 X) : d.w891620 X (X.map d h) := ⟨rfl, rfl⟩
theorem w029802 (i : w024512 a b) (X : v287062 a) : i.w954380.w891620 X (X.w386463 i) := ⟨rfl, rfl⟩
theorem w946453 (i : w024512 a b) (t : ℝ≥0) (X : v287062 a) : (t • X).w386463 i = t • X.w386463 i :=
  w676563 (fun _ => w919229 i.hom (i.w553964 Unit) t _) fun _ => w919229 i.hom (i.w553964 Unit) t _
theorem w522376 (i : w024512 a b) (X : v287062 a) : X.v757872.w386463 (i.v163401 (v918804 p)) = (X.w386463 i).v757872
    := by
  refine w676563 (fun _ => rfl) fun φ => ?_
  by_cases hφ : w736061 p φ
  · rw [w779975, w773050 _ hφ, w773050 _ hφ, w980612]; rfl
  · rw [w779975, w252772 _ hφ, w252772 _ hφ]; exact w608777 _ _
theorem w539265 (t : ℝ≥0) (X : v287062 a) : (t • X).v757872 = t • X.v757872 := by
  refine w676563 (fun _ => rfl) fun φ => ?_
  by_cases hφ : w736061 p φ
  · rw [w093968, w773050 _ hφ, w773050 _ hφ]; rfl
  · rw [w093968, w252772 _ hφ, w252772 _ hφ, w903466.v171606]
theorem w041521 (t : ℝ≥0) (X : v287062 a) (ι) : (t • X).v163401 ι = t • X.v163401 ι := rfl
theorem v874542.smul (h : v874542 X Y) (s t : ℝ≥0) : v874542 (s • X) (t • Y) :=
  have k := fun {z} (hz : Y.w628572 0 z) => Y.w224517.w305559 (Y.w224517.w426290 hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem w499469.v048702 (h : w499469 X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem w499469.v370822 (h : w499469 X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.v048702.F (v107074 i)
private theorem w499469.v099017 (h : w499469 X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i
    := h.v048702.H (w689043 i)
private theorem w499469.w232478 (h : w499469 X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f
    i :=
  ⟨by rw [h.v370822, w661912 (X.f i), (w646004 X i).w527326 (w053063 h.1.symm i i)],
    by rw [h.v099017, w661912 (X.h i), (w646004 X i).symm.w527326 (w285221 h.1.symm i i).symm]⟩
theorem w499469.v670676 {W} (h : w499469 X Y Z) (hX : v874542 X W) (hY : v874542 Y W) : v874542 Z W := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.v370822]; exact W.w224517.w867545 hX.1 hY.1
  · rw [h.v099017]; exact W.w224517.w867545 hX.2.1 hY.2.1
  · rw [h.v370822]; exact W.w224517.w867545 hX.2.2.1 hY.2.2.1
  · rw [h.v099017]; exact W.w224517.w867545 hX.2.2.2 hY.2.2.2
theorem w499469.w748853 {W} (h : w499469 X Y Z) (hX : v874542 X W) (w512847 : v874542 Z W) : v874542 Y W
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(h.w232478 0).1]; exact W.w224517.w867545 w512847.1 hX.2.1
  · rw [(h.w232478 0).2]; exact W.w224517.w867545 w512847.2.1 hX.1
  · rw [(h.w232478 1).1]; exact W.w224517.w867545 w512847.2.2.1 hX.2.2.2
  · rw [(h.w232478 1).2]; exact W.w224517.w867545 w512847.2.2.2 hX.2.2.1
theorem w499469.symm (h : w499469 X Y Z) : w499469 Y X Z := ⟨h.1.symm, by rw [h.2.1, w661912],
    by rw [h.2.2, w661912]⟩
theorem w499469.F (h : w499469 X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.v048702.F hd
theorem w499469.H (h : w499469 X Y Z) {φ} (hφ : w736061 p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.v048702.H hφ
theorem w499469.w803705 (h : w499469 X Y Z) (s) : Z.w803705 s = X.w803705 s ⊞₂ Y.w803705 s := by
  rw [v287062.w803705, v287062.w803705, v287062.w803705, h.F (w888454 s), h.H (w155416 s),
    w526589 h.1 (w888454 s) (w155416 s) (w559240.2 rfl), w658576]
theorem w499469.w087324 {W} (h : w499469 X Y Z) (hX : v874542 X W) (hY : v874542 Y W) :
    w087324 Z W = w087324 X W + w087324 Y W := by
  show w530770 (Z.f 0) (W.f 0) = w530770 (X.f 0) (W.f 0) + w530770 (Y.f 0) (W.f 0)
  rw [h.2.1, w044525, W.w224517.w772878 hX.1 hY.1, w044525, w044525 (W.f 0)]
theorem w499469.v029875 (h : w499469 X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0
    := h.w232478 0
theorem w499469.smul (h : w499469 X Y Z) (t : ℝ≥0) : w499469 (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, by show t • Z.f 0 = _; rw [h.2.1, w658576]; rfl,
    by show t • Z.h 0 = _; rw [h.2.2, w658576]; rfl⟩
theorem w066093 (X : v287062 a) (s t : ℝ≥0) : w499469 (s • X) (t • X) ((s + t) • X) :=
  ⟨X.w863753.smul s t, (w224828 s t _).symm, (w224828 s t _).symm⟩
theorem w789660 (t : ℝ≥0) (X : v287062 a) (s) : (t • X).w803705 s = t • X.w803705 s := by
  unfold v287062.w803705
  rw [w532822, w093968, ← w658576, _root_.smul_smul, _root_.smul_smul, mul_comm]
theorem v464683 (s t : ℝ≥0) (X : v287062 a) : s • t • X = (s * t) • X :=
  w676563 (fun _ => _root_.smul_smul _ _ _) fun _ => _root_.smul_smul _ _ _
theorem v660773 (X : v287062 a) : (1 : ℝ≥0) • X = X :=
  w676563 (fun _ => _root_.one_smul _ _) fun _ => _root_.one_smul _ _
theorem Le.v670676 (h : Le X Y) : v874542 X Y :=
  h.elim fun _ hW => (hW.v670676 X.w863753 hW.1.symm).symm
theorem Le.v419109 (X : v287062 a) : Le X X := by
  have := w066093 X 1 0
  rw [add_zero, v287062.v660773] at this
  exact ⟨_, this⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : v874542 X Z) : Le X Z := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  have hBX : v874542 B X := hB.w748853 (hA.v670676 X.w863753 hA.1.symm) hc.symm
  have hAB : v874542 A B := hA.w748853 hBX.symm hB.1
  refine ⟨A.box B hAB, ((w467018 hAB).v670676 hA.1.symm hBX).symm, ?_, ?_⟩
  · show Z.f 0 = X.f 0 ⊞₂ (A.f 0 ⊞₂ B.f 0)
    rw [hB.2.1, hA.2.1, B.w224517.w184614 hBX.symm.1 hAB.1]
  · show Z.h 0 = X.h 0 ⊞₂ (A.h 0 ⊞₂ B.h 0)
    rw [hB.2.2, hA.2.2, B.w224517.symm.w184614 hBX.symm.2.1.symm hAB.2.1.symm]
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) :=
  h.elim fun W hW => ⟨t • W, hW.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hW => ⟨hW.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, hW.2.1, hX.1], by rw [← hY.2, hW.2.2,
    hX.2]⟩
theorem w196144 (X : v287062 a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) := by
  have := w066093 X s (t - s)
  rw [add_tsub_cancel_of_le h] at this
  exact ⟨_, this⟩
theorem v874542.v757872 (h : v874542 X Y) : v874542 X.v757872 Y.v757872 := by
  rw [v874542, w628572, w628572, w628572, w628572]
  simp only [w150260, w810725]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem v874542.v163401 (h : v874542 X Y) (ι) : v874542 (X.v163401 ι) (Y.v163401 ι) := by
  rw [v874542, w628572, w628572, w628572, w628572]
  simp only [w832055, w121323]
  exact ⟨w053063 h _ _, w285221 h _ _, w053063 h _ _, w285221 h _ _⟩
theorem Le.v757872 (h : Le X Y) : Le X.v757872 Y.v757872 :=
  h.elim fun W hW => ⟨W.v757872, hW.1.v757872, by rw [w150260, w150260, w150260]; exact hW.2.2,
    by rw [w810725, w810725, w810725]; exact hW.2.1⟩
private theorem w981228 (i : w024512 a b) : v874542 (X.w386463 i) (Y.w386463 i) ↔ v874542 X Y := by
  simp only [v874542, w628572, f, h, w980612, w779975, w024512.w392085, w391645]
theorem Le.w386463 (h : Le X Y) (i : w024512 a b) : Le (X.w386463 i) (Y.w386463 i) := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W.w386463 i, (w981228 i).2 hW.1,
      by show i.w392085 (Y.f 0) = i.w392085 (X.f 0) ⊞₂ i.w392085 (W.f 0); rw [hW.2.1]; exact w127528 _ _ _ _,
    by show i.w392085 (Y.h 0) = i.w392085 (X.h 0) ⊞₂ i.w392085 (W.h 0); rw [hW.2.2]; exact w127528 _ _ _ _⟩
theorem w592739 (i : w024512 a b) : v874542 (X.w386463 i) (Y.w386463 i) ↔ v874542 X Y := w981228 i
theorem w576645 (i : w024512 a b) (X : v287062 a) (s) : (X.w386463 i).w803705 s = i.w392085 (X.w803705 s) := by
  unfold v287062.w803705
  simp only [w980612, w779975, w024512.w392085, w919229, w127528]
private def w948376 : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by simp [Matrix.det_fin_two])
private theorem w260620 (s : OnePoint (ZMod p)) :
    ∃ c : ZMod p, c ≠ 0 ∧ w814820 (w924615 s) = c • w953457 (w948376 (p := p) • s) := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨-1, neg_ne_zero.2 one_ne_zero, ?_⟩
    rw [OnePoint.smul_infty_eq_ite]
    simp [w948376, Matrix.GeneralLinearGroup.mkOfDetNeZero, w924615, w953457, w836425]
  | coe t =>
    by_cases ht : t = 0
    · subst ht
      refine ⟨1, one_ne_zero, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp [w948376, Matrix.GeneralLinearGroup.mkOfDetNeZero, w924615, w953457, w836425]
    · refine ⟨-t, neg_ne_zero.2 ht, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp only [w948376, Matrix.GeneralLinearGroup.mkOfDetNeZero, w924615, w953457]
      simp [ht, w310011, w806892, w836425, smul_sub, _root_.smul_smul, div_eq_mul_inv]
private theorem w041610 (s : OnePoint (ZMod p)) : w948376 (p := p) • w948376 (p := p) • s = s
    := by
  rw [_root_.smul_smul]
  induction s using OnePoint.rec <;>
    simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite, w948376,
        Matrix.GeneralLinearGroup.mkOfDetNeZero]
private theorem w196570 (s : OnePoint (ZMod p)) :
    ∃ c : ZMod p, c ≠ 0 ∧ w603502 (w953457 s) = c • w924615 (w948376 (p := p) • s) := by
  obtain ⟨c, hc, h⟩ := w260620 (w948376 (p := p) • s)
  rw [w041610] at h
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [← w404512 (w888454 (w948376 • s)), h, w320261 hc (w155416 s),
      inv_smul_smul₀ hc]
theorem w687337 : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : w322504.{0} K} {a : w696799 (w921064 p) M} (X : v287062 a) s, X.v757872.w803705 s = X.w803705 (γ • s) := by
  refine ⟨w948376, fun X s => ?_⟩
  obtain ⟨c, hc, hF⟩ := w260620 (p := p) s
  obtain ⟨c', hc', hH⟩ := w196570 (p := p) s
  unfold v287062.w803705
  rw [w844366, w773050 X (w155416 s), hF, hH, X.w524043 c _ hc, X.w306921 c' _ hc', w661912]
private theorem w708677 (X : ℕ → v287062 a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0)
    atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    w515450 a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X
        n).H φ := by
  have w001921 := fun {v : v954643 p} (w573381 : v ≠ 0) =>
    tendsto_nhds_limUnder ⟨_, (w521667 hx w573381).choose_spec.1⟩
  have w040587 := fun {φ : w042895 p} (hφ : w736061 p φ) =>
    tendsto_nhds_limUnder ⟨_, (w648823 hx' hφ).choose_spec.1⟩
  exact
  { w062493 := fun g d hd => tendsto_nhds_unique (((w499045 a g).tendsto _).comp (w001921 hd))
      ((w001921 (by simpa using hd)).congr fun n => ((X n).w062493 g d hd).symm)
    w985462 := fun g φ hφ => tendsto_nhds_unique (((w499045 a g).tendsto _).comp (w040587 hφ))
      ((w040587 (hφ.w246182 g)).congr fun n => ((X n).w985462 g φ hφ).symm)
    w306921 := fun c d hc => congrArg (limUnder atTop) (funext fun n => (X n).w306921 c d hc)
    w524043 := fun c φ hc => congrArg (limUnder atTop) (funext fun n => (X n).w524043 c φ hc)
    mean := by
      rw [← w560912.w259590]
      exact w588220 tendsto_const_nhds (w001921 (v107074 0)) fun n => (w560912.w259590 _).trans
          (X n).mean
    w224517 := tendsto_nhds_unique (w369078 (w001921 (v107074 0)) (w040587 (w689043 0)))
      (tendsto_const_nhds.congr fun n => Eq.symm (X n).w224517)
    w365569 := w588220 (w001921 (v107074 0)) (w001921 (v107074 1)) fun n => (X n).w365569
    w748445 := w588220 (w001921 (v107074 0)) (w040587 (w689043 1)) fun n => (X n).w748445
    w332361 := w588220 (w040587 (w689043 0)) (w040587 (w689043 1)) fun n => (X n).w332361
    w357752 := tendsto_nhds_unique (w369078 (w001921 w373969) (w001921 (v107074 1)))
      ((w369078 (w001921 (v107074 0)) (w001921 (v107074 1))).congr fun n => (X n).w357752.symm)
    w958428 := tendsto_nhds_unique (w369078 (w040587 w296495) (w040587 (w689043 1)))
      ((w369078 (w040587 (w689043 0)) (w040587 (w689043 1))).congr fun n => (X n).w958428.symm)
          }
theorem w645728 (X : ℕ → v287062 a) (hc : ∀ m n,
    v874542 (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : v287062 a,
        Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝
        (Y.h 0)) ∧
      ∀ W, (∀ n, v874542 (X n) W) → v874542 Y W := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h
  obtain ⟨x', hx'⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1 h ε hε).imp fun N hN m hm n hn => by
      rw [w991341 (hc m n)]; exact hN m hm n hn)
  have hf := tendsto_nhds_limUnder ⟨x, hx⟩
  have hh := tendsto_nhds_limUnder ⟨x', hx'⟩
  exact ⟨(w708677 X hx hx').w688782, hf, hh, fun W hW => w225872 hf hh hW⟩
theorem Le.w878232 {X Y : ℕ → v287062 a} {X' Y' : v287062 a} (h : ∀ n, Le (X n) (Y n))
    (w477127 : ∀ m n, v874542 (X m) (X n)) (hXY : ∀ m n, v874542 (X m) (Y n)) (w294601 : ∀ m n,
        v874542 (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝
        (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝
        (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have w589363 := (w369078 hY.1 hX.2).congr fun n => ((hD n).v029875.1).symm
  have w456816 := (w369078 hY.2 hX.1).congr fun n => ((hD n).v029875.2).symm
  set L := (w708677 D w589363 w456816).w688782
  have w925012 : L.f 0 = Y'.f 0 ⊞₂ X'.h 0 := w589363.limUnder_eq
  have w024037 : L.h 0 = Y'.h 0 ⊞₂ X'.f 0 := w456816.limUnder_eq
  have hYX : v874542 Y' X' :=
    w225872 hY.1 hY.2 fun n => (w225872 hX.1 hX.2 fun m => hXY m n).symm
  refine ⟨L, w225872 hX.1 hX.2 fun n => (w225872 (w925012 ▸ w589363) (w024037 ▸ w456816) fun m =>
    (hD m).w748853 (w477127 m n) (hXY n m).symm).symm, ?_, ?_⟩
  · rw [w925012, w661912, X'.w224517.symm.w527326 hYX.1.symm]
  · rw [w024037, w661912, X'.w224517.w527326 hYX.2.1]
theorem w514763 (Q : w960669 a) (Q' : w960669 (a.comp (v918804 p))) (h : w560912.w880964 (Q.F (e p 0)) (Q'.F
    (e p 0)))
    (h' : w530770 (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : v287062 a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, w736061 p φ → X.H φ = Q'.F (w603502 φ) := by
  classical
  have m : w515450 a Q.F fun φ => if w736061 p φ then Q'.F (w603502 φ) else 0 :=
  { w062493 := Q.w062493, w306921 := Q.w306921, mean := Q.mean, w365569 := Q.w365569, w357752 := Q.w357752
    w985462 := fun g φ hφ => by
      rw [if_pos hφ, if_pos (hφ.w246182 g), ← w610687 g hφ, ← Q'.w062493 _ _ (w420937 hφ),
          w696799.w936682,
        w867115]
    w524043 := fun c φ hc => by
      by_cases hφ : w736061 p φ
      · rw [if_pos (hφ.smul hc), if_pos hφ, w320261 hc hφ, Q'.w306921 c _ hc]
      · rw [if_neg (mt (w148590 hc).1 hφ), if_neg hφ]
    w224517 := by rw [if_pos (w689043 0), w601462]; exact h
    w748445 := by rw [if_pos (w689043 1), w601462]; exact h'
    w332361 := by rw [if_pos (w689043 0), if_pos (w689043 1), w601462,
        w601462];  exact Q'.w365569
    w958428 := by
      rw [if_pos w296495, if_pos (w689043 1), if_pos (w689043 0),
          w014750,
        w601462, w601462]
      exact Q'.w357752 }
  exact ⟨m.w688782, fun _ => rfl, fun φ hφ => if_pos hφ⟩
end v287062
namespace w202324.w891620
open v287062
variable {d : w202324 a b} {X Y Z : v287062 a} {X' Y' Z' : v287062 b}
theorem w990904 (h : d.w891620 X X') : d.w746031 X := by
  unfold w202324.w746031; rw [← h.1, ← h.2]; exact X'.w224517
theorem F (h : d.w891620 X X') {v} (w573381 : v ≠ 0) : X'.F v = d.w392085 (X.F v) :=
  (show Eqv X' (X.map d h.w990904) from h).F w573381
theorem H (h : d.w891620 X X') {φ} (hφ : w736061 p φ) : X'.H φ = d.w392085 (X.H φ) :=
  (show Eqv X' (X.map d h.w990904) from h).H hφ
theorem w803705 (h : d.w891620 X X') (s) : X'.w803705 s = d.w392085 (X.w803705 s) := by
  have z : ∀ {N : w322504.{0} K} {b : w696799 (w921064 p) N} (W : v287062 b),
      w530770 (W.F (w924615 s)) (W.H (w953457 s)) = 0 :=
    fun W => by rw [W.w863753.w959880 (w155416 s) (w888454 s),
        if_pos (w559240.2 rfl)]
  have e : w530770 (d.w392085 (X.F (w924615 s))) (d.w392085 (X.H (w953457 s))) ≤ w530770 (X.F (w924615 s)) (X.H (w953457
      s)) := by
    rw [← h.F (w888454 s), ← h.H (w155416 s), z, z]
  unfold v287062.w803705
  rw [h.F (w888454 s), h.H (w155416 s)]
  exact (congrArg ((1 / 2 : ℝ≥0) • ·) (w739792 d.tow976979 e)).symm.trans (w823820 d.tow976979 _
      _).symm
theorem trans {d' : w202324 b c} {X'' : v287062 c} (h : d.w891620 X X') (h' : d'.w891620 X' X'') :
    (d.trans d').w891620 X X'' :=
  ⟨by rw [w202324.w719878, ← h.1, ← h'.1], by rw [w202324.w719878, ← h.2, ← h'.2]⟩
theorem congr (h : d.w891620 X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.w891620 Y Y' :=
  ⟨by rw [← hY.1, ← hX.1]; exact h.1, by rw [← hY.2, ← hX.2]; exact h.2⟩
theorem v670676 (h : d.w891620 X X') (h' : d.w891620 Y Y') (hc : v874542 X Y) :
    v874542 X' Y' ∧ w087324 X' Y' = w087324 X Y := by
  have k := fun {z} (hz : Y.w628572 0 z) => w033369 d.tow976979 h'.w990904 hz
  have f₁ : X'.f 1 = d.w392085 (X.f 1) := h.F (v107074 1)
  have h₁ : X'.h 1 = d.w392085 (X.h 1) := h.H (w689043 1)
  rw [v874542, w628572, w628572, w628572, w628572, w087324, w087324, h'.1, h'.2, h.1, h.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.w891620 X X') (t : ℝ≥0) : d.w891620 (t • X) (t • X') :=
  ⟨by show t • X'.f 0 = d.w392085 (t • X.f 0); rw [h.1]; exact (w823820 d.tow976979 t _).symm,
    by show t • X'.h 0 = d.w392085 (t • X.h 0); rw [h.2]; exact (w823820 d.tow976979 t _).symm⟩
theorem v078602 (h : d.w891620 X X') (h' : d.w891620 Y Y') (hs : w499469 X Y Z) (hs' : w499469 X' Y' Z') :
    d.w891620 Z Z' := by
  have k := fun {z} (hz : Y.w628572 0 z) => w033369 d.tow976979 h'.w990904 hz
  exact ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1]; exact (w739792 d.tow976979 (k hs.1.1).2.1.le).symm,
    by rw [hs'.2.2, hs.2.2, h.2, h'.2]; exact (w739792 d.tow976979 (k hs.1.2.1).2.2.le).symm⟩
theorem v029875 (h : d.w891620 X X') (h' : d.w891620 Z Z') (hs : w499469 X Y Z) (hs' : w499469 X' Y' Z') :
    d.w891620 Y Y' := by
  have kf : X.w628572 0 (Z.f 0)
      := by rw [hs.2.1]; exact X.w224517.w867545 X.w224517.w472739 hs.1.symm.1
  have w202795 : X.w628572 0 (Z.h 0)
      := by rw [hs.2.2]; exact X.w224517.w867545 X.w224517.w190929 hs.1.symm.2.1
  exact ⟨by rw [hs'.v029875.1, hs.v029875.1, h.2, h'.1,
      w898253 d h.w990904 (w689043 0) (w551227 0) kf],
    by rw [hs'.v029875.2, hs.v029875.2, h.1, h'.2,
        w814937 d h.w990904 (w689043 0) (w551227 0) w202795]⟩
theorem v757872 (h : d.w891620 X X') : (d.v163401 (v918804 p)).w891620 X.v757872 X'.v757872 := by
  unfold w202324.w891620
  rw [w150260, w150260, w810725, w810725, w202324.w102110, w202324.w102110]
  exact ⟨h.2, h.1⟩
theorem v163401 (h : d.w891620 X X') (ι) : (d.v163401 (w121142 p ι)).w891620 (X.v163401 ι) (X'.v163401 ι) :=
  ⟨by rw [w832055, w832055, w202324.w102110]; exact h.F (v107074 _),
    by rw [w121323, w121323, w202324.w102110]; exact h.H (w689043 _)⟩
end w202324.w891620
def w960669.w743117 (Q : w960669 a) (G : v287062 a) : Prop
    := G.w628572 0 (Q.F (e p 0)) ∧ G.w628572 0 (Q.F (e p 1))
def w960669.w518530 (Q : w960669 a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.w392085 (w825630 p 0 n) ξ = ξ) → w530770 (Q.F (e p 0)) ξ ≤ 0
theorem v287062.w994068 {X G : v287062 a} {Q : w960669 a} {Q' : w960669 (a.comp (v918804 p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i,
        X.h i = Q'.F (e p i)) (hQ : Q.w743117 G) (hQ' : Q'.w743117 G.v757872) :
    X.v874542 G :=
  ⟨by rw [h 0]; exact hQ.1, by rw [h' 0]; simpa using hQ'.1.symm, by rw [h 1]; exact hQ.2,
    by rw [h' 1]; simpa using hQ'.2.symm⟩
end w357961.w080701
