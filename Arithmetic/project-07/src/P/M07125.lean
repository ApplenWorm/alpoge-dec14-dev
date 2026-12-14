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
  cases X
  cases Y
  congr 1
  exacts [funext hF, funext hH]
theorem w761470 (t : ℝ≥0) (X : v287062 a) : w515450 a (fun d => t • X.F d) fun φ => t • X.H φ where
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
theorem w836856 (h : v874542 X Y) : w515450 a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H φ where
  w062493 g d hd := by rw [w939713, X.w062493 g d hd, Y.w062493 g d hd]
  w985462 g φ hφ := by rw [w939713, X.w985462 g φ hφ, Y.w985462 g φ hφ]
  w306921 c d hc := by rw [X.w306921 c d hc, Y.w306921 c d hc]
  w524043 c φ hc := by rw [X.w524043 c φ hc, Y.w524043 c φ hc]
  mean := by rw [w560912.w115079, X.mean, Y.mean, add_zero]
  w224517 := Y.w224517.box X.w224517 h.1 h.2.1
  w365569 := w156306 X.w224517 Y.w224517 h.1 (w053063 X.w863753 0 1) (w053063 h.symm 0 1) (w053063 h 0 1)
    (w053063 Y.w863753 0 1) X.w365569 (w167991 h zero_ne_one) (w167991 h.symm zero_ne_one) Y.w365569
  w748445 := w156306 X.w224517 Y.w224517 h.1 (w285221 X.w863753 0 1) (w285221 h.symm 0 1) (w285221 h 0 1)
    (w285221 Y.w863753 0 1) X.w748445 (w405275 h zero_ne_one) (w405275 h.symm zero_ne_one) Y.w748445
  w332361 := w156306 X.w224517.symm Y.w224517.symm h.2.1.symm (w285221 X.w863753 0 1).symm
    (w285221 h.symm 0 1).symm (w285221 h 0 1).symm (w285221 Y.w863753 0 1).symm X.w332361
    (w708799 h zero_ne_one) (w708799 h.symm zero_ne_one) Y.w332361
  w357752 := by
    rw [w087571 h (w689043 0) (by simp) (v107074 1) (by simp),
      w087571 h (w689043 0) (by simp) (v107074 1) (by simp), X.w357752, Y.w357752]
  w958428 := by
    rw [w318015 h (u := e p 0) w296495 (by simp) (w689043 1) (by simp),
      w318015 h (u := e p 0) (w689043 0) (by simp) (w689043 1) (by simp), X.w958428, Y.w958428]
def box (X Y : v287062 a) (h : v874542 X Y) : v287062 a := (w836856 h).w688782
@[simp] theorem w265390 (h : v874542 X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem w527520 (h : v874542 X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def w499469 (X Y Z : v287062 a) : Prop := v874542 X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : v287062 a) : Prop := ∃ Y, w499469 X Y Z
theorem w467018 (h : v874542 X Y) : w499469 X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem w833960 (X : v287062 a) :
    w515450 (a.comp (v918804 p)) (fun d => X.H (w814820 d))
      fun φ => open Classical in if w736061 p φ then X.F (w603502 φ) else 0 where
  w062493 g d hd := by rw [w696799.w936682, X.w985462 _ _ (w883922 hd), ← w272574]
  w985462 g φ hφ := by
    rw [ite_eq_left hφ, ite_eq_left (hφ.w246182 g), w696799.w936682, X.w062493 _ _ (w420937 hφ), w610687 g hφ]
  w306921 c d hc := by rw [w806892, X.w524043 c _ hc]
  w524043 c φ hc := by
    by_cases hφ : w736061 p φ
    · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), w320261 hc hφ, X.w306921 c _ hc]
    · rw [ite_eq_right hφ, ite_eq_right (mt (w148590 hc).1 hφ)]
  mean := by rw [w836425, X.w564652 (w689043 0)]
  w224517 := by simpa only [w836425, ite_eq_left (w689043 _), w601462] using X.w224517.symm
  w365569 := by simpa only [w836425] using X.w332361
  w748445 := by
    simpa only [w836425, ite_eq_left (w689043 _), w601462] using w526027 X.w863753 zero_ne_one
  w332361 := by simpa only [ite_eq_left (w689043 _), w601462] using X.w365569
  w357752 := by simpa only [w621666, w836425] using X.w958428
  w958428 := by
    simpa only [ite_eq_left (w689043 _), ite_eq_left w296495, w601462, w014750] using X.w357752
def v757872 (X : v287062 a) : v287062 (a.comp (v918804 p)) := (w833960 X).w688782
theorem w844366 (X : v287062 a) (d) : X.v757872.F d = X.H (w814820 d) := rfl
theorem w773050 (X : v287062 a) {φ} (h : w736061 p φ) : X.v757872.H φ = X.F (w603502 φ) := ite_eq_left h
@[simp] theorem w150260 (X : v287062 a) (i) : X.v757872.f i = X.h i := by
  rw [f, w844366 X, w836425]
@[simp] theorem w810725 (X : v287062 a) (i) : X.v757872.h i = X.f i := by
  rw [h, w773050 X (w689043 i), w601462]
theorem w759493 (X : v287062 a) (ι : ℕ ↪ ℕ) :
    w515450 (a.comp (w121142 p ι)) (fun d => X.F (w166090 ι d)) fun φ => X.H (w946462 ι φ) := by
  obtain ⟨g, w573381, hφ⟩ := w126647 (p := p) ι
  have f₀ : X.F (w166090 ι (e p 0)) = a.w392085 g (X.f 0) := by rw [X.w062493 g _ (v107074 0), w573381 _ (by simp)]
  have f₁ : X.F (w166090 ι (e p 1)) = a.w392085 g (X.f 1) := by rw [X.w062493 g _ (v107074 1), w573381 _ (by simp)]
  have f₂ : X.F (w166090 ι (e p 0 + e p 1)) = a.w392085 g (X.F (e p 0 + e p 1)) := by
    rw [X.w062493 g _ w373969, w573381 _ (by simp)]
  have h₀ : X.H (w946462 ι (w864331 p 0)) = a.w392085 g (X.h 0) := by rw [X.w985462 g _ (w689043 0), ← hφ _ (by simp)]
  have h₁ : X.H (w946462 ι (w864331 p 1)) = a.w392085 g (X.h 1) := by rw [X.w985462 g _ (w689043 1), ← hφ _ (by simp)]
  have h₂ : X.H (w946462 ι (w864331 p 0 + w864331 p 1)) = a.w392085 g (X.H (w864331 p 0 + w864331 p 1)) := by
    rw [X.w985462 g _ w296495, ← hφ _ (by simp)]
  exact {
    w062493 g d hd := by
      rw [w696799.w936682, X.w062493 _ _ ((map_ne_zero_iff _ (w581928 ι)).2 hd), w364255]
    w985462 g φ hφ := by rw [w696799.w936682, X.w985462 _ _ (hφ.w946462 ι), ← w111311]
    w306921 c d hc := by rw [LinearMap.map_smul, X.w306921 c _ hc]
    w524043 c φ hc := by rw [w665568, X.w524043 c _ hc]
    mean := by rw [w331788, X.w292090 (v107074 _)]
    w224517 := by rw [f₀, h₀]; exact (w253856 _ _).2 X.w224517
    w365569 := by rw [f₀, f₁]; exact (w314965 _ _ _ _).trans X.w365569
    w748445 := by rw [f₀, h₁]; exact (w314965 _ _ _ _).trans X.w748445
    w332361 := by rw [h₀, h₁]; exact (w314965 _ _ _ _).trans X.w332361
    w357752 := by rw [f₀, f₁, f₂, ← w939713, ← w939713, X.w357752]
    w958428 := by rw [h₀, h₁, h₂, ← w939713, ← w939713, X.w958428] }
def v163401 (X : v287062 a) (ι : ℕ ↪ ℕ) : v287062 (a.comp (w121142 p ι)) := (w759493 X ι).w688782
@[simp] theorem w832055 (X : v287062 a) (ι i) : (X.v163401 ι).f i = X.f (ι i) := congrArg X.F (w331788 ι i)
@[simp] theorem w121323 (X : v287062 a) (ι i) : (X.v163401 ι).h i = X.h (ι i) := congrArg X.H (w404810 ι i)
theorem w776580 (d : w202324 a b) (h : d.w746031 X) :
    w515450 b (fun v => d.w392085 (X.F v)) fun φ => d.w392085 (X.H φ) := by
  have kf := w053063 X.w863753 0 1
  have w202795 := w285221 X.w863753 0 1
  have s₀ := w689043 (p := p) 0
  have s₁ := w689043 (p := p) 1
  have s₂ := w296495 (p := p)
  exact {
    w062493 g v w573381 := by rw [← d.w861383, X.w062493 g v w573381]
    w985462 g φ hφ := by rw [← d.w861383, X.w985462 g φ hφ]
    w306921 c v hc := by rw [X.w306921 c v hc]
    w524043 c φ hc := by rw [X.w524043 c φ hc]
    mean := (w321507 _ _).trans X.mean
    w224517 := h
    w365569 := (w044525 _ _).trans ((w033369 _ h kf).2.1.trans ((w044525 _ _).trans X.w365569))
    w748445 := (w044525 _ _).trans ((w033369 _ h w202795).2.1.trans ((w044525 _ _).trans X.w748445))
    w332361 := (w044525 _ _).trans ((w033369 _ h w202795).2.2.trans ((w044525 _ _).trans X.w332361))
    w357752 := by
      have k : w560912.w746031 (X.F (e p 0 + e p 1)) (X.h 0) (X.f 1) :=
        X.w863753.w381038 s₀ (by simp) (v107074 1) (.inl (by simp))
      rw [w661912, ← w814937 d h s₀ (by simp) k, w661912, X.w357752, w661912,
        w814937 d h s₀ (by simp) kf, w661912]
    w958428 := by
      have k : w560912.w746031 (X.f 0) (X.H (w864331 p 0 + w864331 p 1)) (X.h 1) :=
        X.w863753.w569088 s₂ (by simp) s₁ (.inl (by simp))
      rw [w661912, ← w898253 d h s₂ (by simp) k, w661912, X.w958428, w661912,
        w898253 d h s₀ (by simp) w202795, w661912] }
def map (X : v287062 a) (d : w202324 a b) (h : d.w746031 X) : v287062 b := (w776580 d h).w688782
theorem w217315 (i : w024512 a b) (X : v287062 a) : i.w954380.w746031 X := (w253856 _ _).2 X.w224517
def w386463 (X : v287062 a) (i : w024512 a b) : v287062 b := X.map i.w954380 (w217315 i X)
@[simp] theorem w980612 (X : v287062 a) (i : w024512 a b) (v) : (X.w386463 i).F v = i.w392085 (X.F v) := rfl
@[simp] theorem w779975 (X : v287062 a) (i : w024512 a b) (φ) : (X.w386463 i).H φ = i.w392085 (X.H φ) := rfl
theorem w753386 (d : w202324 a b) (h : d.w746031 X) : d.w891620 X (X.map d h) := ⟨rfl, rfl⟩
theorem w029802 (i : w024512 a b) (X : v287062 a) : i.w954380.w891620 X (X.w386463 i) := ⟨rfl, rfl⟩
theorem w946453 (i : w024512 a b) (t : ℝ≥0) (X : v287062 a) : (t • X).w386463 i = t • X.w386463 i :=
  w676563 (fun _ => w919229 i.hom (i.w553964 Unit) t _) fun _ => w919229 i.hom (i.w553964 Unit) t _
theorem w522376 (i : w024512 a b) (X : v287062 a) : X.v757872.w386463 (i.v163401 (v918804 p)) = (X.w386463 i).v757872 :=
  w676563 (fun _ => rfl) fun φ => by
    classical
    exact (apply_ite i.w392085 (w736061 p φ) _ _).trans (if_congr Iff.rfl rfl (w608777 i.hom (i.w553964 Unit)))
theorem w539265 (t : ℝ≥0) (X : v287062 a) : (t • X).v757872 = t • X.v757872 :=
  w676563 (fun _ => rfl) fun φ => by
    classical
    exact ((apply_ite (t • · : M.F → M.F) (w736061 p φ) _ _).trans (if_congr Iff.rfl rfl (w903466.v171606 t))).symm
theorem w041521 (t : ℝ≥0) (X : v287062 a) (ι) : (t • X).v163401 ι = t • X.v163401 ι := rfl

theorem v874542.smul (h : v874542 X Y) (s t : ℝ≥0) : v874542 (s • X) (t • Y) :=
  have k : ∀ {z}, Y.w628572 0 z → (t • Y).w628572 0 (s • z) := fun hz => Y.w224517.w305559 (Y.w224517.w426290 hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem w499469.v048702 (h : w499469 X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem w499469.v370822 (h : w499469 X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.v048702.F (v107074 i)
private theorem w499469.v099017 (h : w499469 X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i := h.v048702.H (w689043 i)
private theorem w499469.w232478 (h : w499469 X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f i := by
  rw [h.v370822, h.v099017, w661912 (X.f i), w661912 (X.h i), (w646004 X i).w527326 (w053063 h.1.symm i i),
    (w646004 X i).symm.w527326 (w285221 h.1.symm i i).symm]
  exact ⟨rfl, rfl⟩
theorem w499469.v670676 {W} (h : w499469 X Y Z) (hX : v874542 X W) (hY : v874542 Y W) : v874542 Z W := by
  rw [v874542, h.v370822, h.v099017, h.v370822, h.v099017]
  exact ⟨W.w224517.w867545 hX.1 hY.1, W.w224517.w867545 hX.2.1 hY.2.1, W.w224517.w867545 hX.2.2.1 hY.2.2.1,
    W.w224517.w867545 hX.2.2.2 hY.2.2.2⟩
theorem w499469.w748853 {W} (h : w499469 X Y Z) (hX : v874542 X W) (w512847 : v874542 Z W) : v874542 Y W := by
  rw [v874542, (h.w232478 0).1, (h.w232478 0).2, (h.w232478 1).1, (h.w232478 1).2]
  exact ⟨W.w224517.w867545 w512847.1 hX.2.1, W.w224517.w867545 w512847.2.1 hX.1, W.w224517.w867545 w512847.2.2.1 hX.2.2.2,
    W.w224517.w867545 w512847.2.2.2 hX.2.2.1⟩
theorem w499469.symm (h : w499469 X Y Z) : w499469 Y X Z :=
  ⟨h.1.symm, h.2.1.trans (w661912 _ _), h.2.2.trans (w661912 _ _)⟩
theorem w499469.F (h : w499469 X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.v048702.F hd
theorem w499469.H (h : w499469 X Y Z) {φ} (hφ : w736061 p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.v048702.H hφ
theorem w499469.w803705 (h : w499469 X Y Z) (s) : Z.w803705 s = X.w803705 s ⊞₂ Y.w803705 s := by
  rw [v287062.w803705, h.F (w888454 s), h.H (w155416 s),
    w526589 h.1 (w888454 s) (w155416 s) (w559240.2 rfl), w658576]
  rfl
theorem w499469.w087324 {W} (h : w499469 X Y Z) (hX : v874542 X W) (hY : v874542 Y W) :
    w087324 Z W = w087324 X W + w087324 Y W := by
  rw [v287062.w087324, h.2.1, w044525, W.w224517.w772878 hX.1 hY.1, w044525 (W.f 0), w044525 (W.f 0)]
theorem w499469.v029875 (h : w499469 X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0 := h.w232478 0
theorem w499469.smul (h : w499469 X Y Z) (t : ℝ≥0) : w499469 (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, (congrArg (t • ·) h.2.1).trans (w658576 _ _ _), (congrArg (t • ·) h.2.2).trans (w658576 _ _ _)⟩
theorem w066093 (X : v287062 a) (s t : ℝ≥0) : w499469 (s • X) (t • X) ((s + t) • X) :=
  ⟨X.w863753.smul s t, (w224828 _ _ _).symm, (w224828 _ _ _).symm⟩
theorem w789660 (t : ℝ≥0) (X : v287062 a) (s) : (t • X).w803705 s = t • X.w803705 s := by
  rw [w803705, w803705, w532822, w093968, ← w658576, ← mul_smul, ← mul_smul, mul_comm]
theorem v464683 (s t : ℝ≥0) (X : v287062 a) : s • t • X = (s * t) • X :=
  w676563 (fun _ => (mul_smul s t _).symm) fun _ => (mul_smul s t _).symm
theorem v660773 (X : v287062 a) : (1 : ℝ≥0) • X = X :=
  w676563 (fun _ => _root_.one_smul ℝ≥0 _) fun _ => _root_.one_smul ℝ≥0 _
theorem Le.v670676 (h : Le X Y) : v874542 X Y :=
  have ⟨_, hs⟩ := h
  (hs.v670676 X.w863753 hs.1.symm).symm
theorem Le.v419109 (X : v287062 a) : Le X X :=
  ⟨(0 : ℝ≥0) • X, by simpa only [add_zero, v660773] using w066093 X 1 0⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : v874542 X Z) : Le X Z := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨E, hE⟩ := h'
  have hXE : v874542 X E := (hE.w748853 (Le.v670676 ⟨D, hD⟩).symm hc.symm).symm
  have hDE : v874542 D E := hD.w748853 hXE hE.1
  refine ⟨D.box E hDE, ((w467018 hDE).v670676 hD.1.symm hXE.symm).symm, ?_, ?_⟩
  · rw [hE.2.1, hD.2.1, E.w224517.w184614 hXE.1 hDE.1]
    rfl
  · rw [hE.2.2, hD.2.2, E.w224517.symm.w184614 hXE.2.1.symm hDE.2.1.symm]
    rfl
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) := h.elim fun D hD => ⟨t • D, hD.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hD => ⟨hD.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, ← hX.1, hD.2.1], by rw [← hY.2, ← hX.2, hD.2.2]⟩
theorem w196144 (X : v287062 a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) :=
  ⟨(t - s) • X, by simpa only [add_tsub_cancel_of_le h] using w066093 X s (t - s)⟩
theorem v874542.v757872 (h : v874542 X Y) : v874542 X.v757872 Y.v757872 := by
  simp only [v874542, w628572, w150260, w810725]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem v874542.v163401 (h : v874542 X Y) (ι) : v874542 (X.v163401 ι) (Y.v163401 ι) := by
  simp only [v874542, w628572, w832055, w121323]
  exact ⟨w053063 h _ _, w285221 h _ _, w053063 h _ _, w285221 h _ _⟩
theorem Le.v757872 (h : Le X Y) : Le X.v757872 Y.v757872 :=
  h.elim fun D hD => ⟨D.v757872, hD.1.v757872, by simpa only [w150260] using hD.2.2, by simpa only [w810725] using hD.2.1⟩
private theorem w981228 (i : w024512 a b) : v874542 (X.w386463 i) (Y.w386463 i) ↔ v874542 X Y :=
  have k : ∀ {z}, (Y.w386463 i).w628572 0 (i.w392085 z) ↔ Y.w628572 0 z := w391645 i.hom (i.w553964 Unit)
  and_congr k (and_congr k (and_congr k k))
theorem Le.w386463 (h : Le X Y) (i : w024512 a b) : Le (X.w386463 i) (Y.w386463 i) :=
  h.elim fun D hD => ⟨D.w386463 i, (w981228 i).2 hD.1,
    (congrArg i.w392085 hD.2.1).trans (w127528 i.hom (i.w553964 Unit) _ _),
    (congrArg i.w392085 hD.2.2).trans (w127528 i.hom (i.w553964 Unit) _ _)⟩
theorem w592739 (i : w024512 a b) : v874542 (X.w386463 i) (Y.w386463 i) ↔ v874542 X Y := w981228 i
theorem w576645 (i : w024512 a b) (X : v287062 a) (s) : (X.w386463 i).w803705 s = i.w392085 (X.w803705 s) :=
  ((w919229 i.hom (i.w553964 Unit) _ _).trans (congrArg _ (w127528 i.hom (i.w553964 Unit) _ _))).symm
theorem w687337 : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : w322504.{0} K} {a : w696799 (w921064 p) M} (X : v287062 a) s, X.v757872.w803705 s = X.w803705 (γ • s) := by
  refine ⟨w771964.v388146 p, fun X s => ?_⟩
  obtain ⟨⟨c, hc, w382967⟩, c', hc', ec'⟩ := w639001 s
  rw [w803705, w803705, w844366, w773050 X (w155416 s), w382967, ec', w404512 (smul_ne_zero hc' (w888454 _)),
    X.w306921 c' _ hc', X.w524043 c _ hc, w661912]
private theorem w708677 (X : ℕ → v287062 a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0) atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    w515450 a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X n).H φ := by
  have w001921 : ∀ {v}, v ≠ 0 → Tendsto (fun n => (X n).F v) atTop (𝓝 (limUnder atTop fun n => (X n).F v)) :=
    fun w573381 => tendsto_nhds_limUnder ((w521667 hx w573381).imp fun _ h => h.1)
  have w040587 : ∀ {φ}, w736061 p φ → Tendsto (fun n => (X n).H φ) atTop (𝓝 (limUnder atTop fun n => (X n).H φ)) :=
    fun hφ => tendsto_nhds_limUnder ((w648823 hx' hφ).imp fun _ h => h.1)
  have f₀ := w001921 (v107074 0)
  have f₁ := w001921 (v107074 1)
  have h₀ := w040587 (w689043 0)
  have h₁ := w040587 (w689043 1)
  exact {
    w062493 g v w573381 := by
      have := ((w499045 a g).tendsto _).comp (w001921 w573381)
      simp only [Function.comp_def, v287062.w062493 _ g v w573381] at this
      exact this.limUnder_eq.symm
    w985462 g φ hφ := by
      have := ((w499045 a g).tendsto _).comp (w040587 hφ)
      simp only [Function.comp_def, v287062.w985462 _ g φ hφ] at this
      exact this.limUnder_eq.symm
    w306921 c v hc := by simp only [v287062.w306921 _ c v hc]
    w524043 c φ hc := by simp only [v287062.w524043 _ c φ hc]
    mean := by
      rw [← w560912.w259590]
      exact w588220 tendsto_const_nhds f₀ fun n => (w560912.w259590 _).trans (X n).mean
    w224517 := tendsto_nhds_unique (w369078 f₀ h₀) (tendsto_const_nhds.congr fun n => Eq.symm (X n).w224517)
    w365569 := w588220 f₀ f₁ fun n => (X n).w365569
    w748445 := w588220 f₀ h₁ fun n => (X n).w748445
    w332361 := w588220 h₀ h₁ fun n => (X n).w332361
    w357752 := tendsto_nhds_unique (w369078 (w001921 w373969) f₁)
      ((w369078 f₀ f₁).congr fun n => (X n).w357752.symm)
    w958428 := tendsto_nhds_unique (w369078 (w040587 w296495) h₁)
      ((w369078 h₀ h₁).congr fun n => (X n).w958428.symm) }
theorem w645728 (X : ℕ → v287062 a) (hc : ∀ m n, v874542 (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : v287062 a, Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0)) ∧
      ∀ W, (∀ n, v874542 (X n) W) → v874542 Y W := by
  have h' : CauchySeq fun n => (X n).h 0 := by
    simpa only [Metric.cauchySeq_iff, w991341 (hc _ _)] using h
  have hf := h.tendsto_limUnder
  have hh := h'.tendsto_limUnder
  exact ⟨(w708677 X hf hh).w688782, hf, hh, fun W hW => w225872 hf hh hW⟩
theorem Le.w878232 {X Y : ℕ → v287062 a} {X' Y' : v287062 a} (h : ∀ n, Le (X n) (Y n))
    (w477127 : ∀ m n, v874542 (X m) (X n)) (hXY : ∀ m n, v874542 (X m) (Y n)) (w294601 : ∀ m n, v874542 (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝 (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have hDX : ∀ m n, v874542 (D m) (X n) := fun m n => (hD m).w748853 (w477127 m n) (hXY n m).symm
  have w060523 : ∀ m n, v874542 (D m) (Y n) := fun m n => (hD m).w748853 (hXY m n) (w294601 m n)
  have w065424 : ∀ m n, v874542 (D m) (D n) := fun m n => (hD m).w748853 (hDX n m).symm (w060523 n m).symm
  have conv : Tendsto (fun n => (D n).f 0) atTop (𝓝 (Y'.f 0 ⊞₂ X'.h 0)) :=
    (w369078 hY.1 hX.2).congr fun n => (hD n).v029875.1.symm
  obtain ⟨D', hf, hh, hW⟩ := w645728 D w065424 conv.cauchySeq
  exact ⟨D', (hW X' fun n => (w225872 hX.1 hX.2 fun m => (hDX n m).symm).symm).symm,
    tendsto_nhds_unique hY.1 ((w369078 hX.1 hf).congr fun n => (hD n).2.1.symm),
    tendsto_nhds_unique hY.2 ((w369078 hX.2 hh).congr fun n => (hD n).2.2.symm)⟩
theorem w514763 (Q : w960669 a) (Q' : w960669 (a.comp (v918804 p))) (h : w560912.w880964 (Q.F (e p 0)) (Q'.F (e p 0)))
    (h' : w530770 (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : v287062 a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, w736061 p φ → X.H φ = Q'.F (w603502 φ) := by
  classical
  have hm : w515450 a Q.F fun φ => if w736061 p φ then Q'.F (w603502 φ) else 0 := {
    w062493 := Q.w062493
    w985462 g φ hφ := by
      rw [ite_eq_left hφ, ite_eq_left (hφ.w246182 g), ← w610687 g hφ, ← Q'.w062493 _ _ (w420937 hφ),
        w696799.w936682, w867115]
    w306921 := Q.w306921
    w524043 c φ hc := by
      by_cases hφ : w736061 p φ
      · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), w320261 hc hφ, Q'.w306921 c _ hc]
      · rw [ite_eq_right hφ, ite_eq_right (mt (w148590 hc).1 hφ)]
    mean := Q.mean
    w224517 := by simpa only [ite_eq_left (w689043 _), w601462] using h
    w365569 := Q.w365569
    w748445 := by simpa only [ite_eq_left (w689043 _), w601462] using h'
    w332361 := by simpa only [ite_eq_left (w689043 _), w601462] using Q'.w365569
    w357752 := Q.w357752
    w958428 := by
      simpa only [ite_eq_left (w689043 _), ite_eq_left w296495, w601462, w014750]
        using Q'.w357752 }
  exact ⟨hm.w688782, fun _ => rfl, fun φ hφ => ite_eq_left hφ⟩
end v287062
namespace w202324.w891620
open v287062
variable {d : w202324 a b} {X Y Z : v287062 a} {X' Y' Z' : v287062 b}
theorem w990904 (h : d.w891620 X X') : d.w746031 X := by rw [w202324.w746031, ← h.1, ← h.2]; exact X'.w224517
theorem F (h : d.w891620 X X') {v} (w573381 : v ≠ 0) : X'.F v = d.w392085 (X.F v) :=
  Eqv.F (Y := X.map d h.w990904) h w573381
theorem H (h : d.w891620 X X') {φ} (hφ : w736061 p φ) : X'.H φ = d.w392085 (X.H φ) :=
  Eqv.H (Y := X.map d h.w990904) h hφ
theorem w803705 (h : d.w891620 X X') (s) : X'.w803705 s = d.w392085 (X.w803705 s) := by
  obtain ⟨i, hi⟩ := w189006 (w888454 s)
  have k := X.w863753.w569088 (w689043 i) hi (w155416 s) (.inl (w559240.2 rfl))
  rw [v287062.w803705, h.F (w888454 s), h.H (w155416 s), w661912,
    ← w814937 d h.w990904 (w689043 i) hi k, w661912]
  exact (w823820 d.tow976979 _ _).symm
theorem trans {d' : w202324 b c} {X'' : v287062 c} (h : d.w891620 X X') (h' : d'.w891620 X' X'') :
    (d.trans d').w891620 X X'' := ⟨by rw [h'.1, h.1]; rfl, by rw [h'.2, h.2]; rfl⟩
theorem congr (h : d.w891620 X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.w891620 Y Y' :=
  ⟨by rw [← hX.1, ← hY.1, h.1], by rw [← hX.2, ← hY.2, h.2]⟩
theorem v670676 (h : d.w891620 X X') (h' : d.w891620 Y Y') (hc : v874542 X Y) :
    v874542 X' Y' ∧ w087324 X' Y' = w087324 X Y := by
  have k : ∀ {z}, Y.w628572 0 z → _ := fun hz => w033369 d.tow976979 h'.w990904 hz
  have f₁ : X'.f 1 = d.w392085 (X.f 1) := h.F (v107074 1)
  have h₁ : X'.h 1 = d.w392085 (X.h 1) := h.H (w689043 1)
  rw [v874542, w628572, w628572, w628572, w628572, w087324, h.1, h.2, h'.1, h'.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.w891620 X X') (t : ℝ≥0) : d.w891620 (t • X) (t • X') :=
  ⟨(congrArg (t • ·) h.1).trans (w823820 d.tow976979 t _).symm,
    (congrArg (t • ·) h.2).trans (w823820 d.tow976979 t _).symm⟩
theorem v078602 (h : d.w891620 X X') (h' : d.w891620 Y Y') (hs : w499469 X Y Z) (hs' : w499469 X' Y' Z') :
    d.w891620 Z Z' :=
  ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1, w814937 d h'.w990904 (w689043 0) (w551227 0) hs.1.1],
    by rw [hs'.2.2, hs.2.2, h.2, h'.2, w898253 d h'.w990904 (w689043 0) (w551227 0) hs.1.2.1]⟩
theorem v029875 (h : d.w891620 X X') (h' : d.w891620 Z Z') (hs : w499469 X Y Z) (hs' : w499469 X' Y' Z') :
    d.w891620 Y Y' :=
  have hc : v874542 Z X := (Le.v670676 ⟨Y, hs⟩).symm
  ⟨by rw [hs'.v029875.1, hs.v029875.1, h.2, h'.1, w898253 d h.w990904 (w689043 0) (w551227 0) hc.1],
    by rw [hs'.v029875.2, hs.v029875.2, h.1, h'.2, w814937 d h.w990904 (w689043 0) (w551227 0) hc.2.1]⟩
theorem v757872 (h : d.w891620 X X') : (d.v163401 (v918804 p)).w891620 X.v757872 X'.v757872 :=
  ⟨by simpa using h.2, by simpa using h.1⟩
theorem v163401 (h : d.w891620 X X') (ι) : (d.v163401 (w121142 p ι)).w891620 (X.v163401 ι) (X'.v163401 ι) :=
  ⟨by simpa using h.F (v107074 _), by simpa using h.H (w689043 _)⟩
end w202324.w891620
def w960669.w743117 (Q : w960669 a) (G : v287062 a) : Prop := G.w628572 0 (Q.F (e p 0)) ∧ G.w628572 0 (Q.F (e p 1))
def w960669.w518530 (Q : w960669 a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.w392085 (w825630 p 0 n) ξ = ξ) → w530770 (Q.F (e p 0)) ξ ≤ 0
theorem v287062.w994068 {X G : v287062 a} {Q : w960669 a} {Q' : w960669 (a.comp (v918804 p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i, X.h i = Q'.F (e p i)) (hQ : Q.w743117 G) (hQ' : Q'.w743117 G.v757872) :
    X.v874542 G := by
  simp only [w960669.w743117, v287062.w628572, v287062.w150260, v287062.w810725] at hQ'
  rw [v287062.v874542, h, h, h', h']
  exact ⟨hQ.1, hQ'.1.symm, hQ.2, hQ'.2.symm⟩

end w357961.w080701
