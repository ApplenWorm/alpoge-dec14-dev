module

public import P.M71103
public import P.M19375
public import P.M97898
import P.M39259

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]
open w903466
theorem w057316 (x : w560912 L) (S T : L) :
    w530770 (v777704 S) x + w530770 (v777704 T) x ≤ w530770 (v777704 (S ⊔ T)) x + w530770 (v777704 (S ⊓ T)) x :=
  w047084.w057316 x S T
theorem w911232 (z x : w560912 L) : w530770 z x = w615686 (fun S => w530770 (v777704 S) x) z :=
  w047084.w911232 z x
theorem w259590 (x : w560912 L) : w530770 (v777704 ⊤) x = x.v463997 := w047084.w259590 x
theorem w335166 (S T : L) (x : w560912 L) :
    |w530770 (v777704 S) x - w530770 (v777704 T) x| ≤ w225675 x * √(w919496.v560712 S T) :=
  w047084.w335166 S T x
theorem w068042 (S : L) {x y : w560912 L} (h : x ≤ y) : w530770 (v777704 S) x ≤ w530770 (v777704 S) y :=
  w047084.w068042 S h
theorem w132437 {x y : w560912 L} (h : x ≤ y) : x.v463997 ≤ y.v463997 := by
  rw [← w259590, ← w259590]
  exact w068042 ⊤ h
theorem w192795 {x y : w560912 L} (h : x ≤ y) (hm : y.v463997 ≤ x.v463997) : x = y :=
  w047084.w192795 h hm
theorem w383440 (x : w560912 L) (a : ℝ) (S : L) :
    w530770 (v777704 S) x - a * val S ≤ w530770 (v777704 (x.step a)) x - a * val (x.step a) ∧
    (w530770 (v777704 (x.step a)) x - a * val (x.step a) ≤ w530770 (v777704 S) x - a * val S → S ≤ x.step a) :=
  w047084.w383440 x a S

theorem w880964.symm {x x' : w560912 L} (h : w880964 x x') : w880964 x' x :=
  show x' ⊞₂ x = 0 from (w661912 x' x).trans h
theorem w880964.smul {x x' : w560912 L} (h : w880964 x x') (a : ℝ≥0) : w880964 (a • x) (a • x') :=
  show a • x ⊞₂ a • x' = 0 from w586972 h a
theorem w880964.v008408 {x x' : w560912 L} (h : w880964 x x') : x'.v008408 = x.v008408.map Neg.neg :=
  w047084.w993587 h
theorem w880964.v463997 {x x' : w560912 L} (h : w880964 x x') : x'.v463997 = -x.v463997 := w047084.w182818 h
theorem w880964.v538817 {x x' : w560912 L} (h : w880964 x x') {a : ℝ} (ha : x.v008408 {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := w047084.w297291 h ha
theorem w880964.w497637 {x x' : w560912 L} (h : w880964 x x') (a : ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Set.Ioi (-a), x'.step b) := w047084.w152341 h a
theorem w750518 {x x' : w560912 L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : w880964 x x' := w047084.w750518 hD h
theorem w880964.comp {x x' : w560912 L} (h : w880964 x x') (φ : ℝ → ℝ) (hφ : w143928 φ)
    (hφ' : w143928 fun a => -φ (-a)) :
    w880964 (comp φ hφ x) (comp _ hφ' x') := w047084.w438148 h φ hφ hφ'
theorem w880964.w572674 {x x' : w560912 L} (h : w880964 x x') (z : w560912 L) : w530770 z x + w530770 z x' ≤ 0 :=
  w677269 h z
theorem w880964.w584887 {x x' : w560912 L} (h : w880964 x x') (z : w560912 L) :
    w746031 x x' z ↔ w530770 z x + w530770 z x' = 0 :=
  w047084.w584887 h z
theorem w880964.w083920 {x x' : w560912 L} (h : w880964 x x') {z : w560912 L} : w746031 x x' z ↔ w478944 x x' z :=
  h.w584887 z
theorem w880964.w023243 {x x' : w560912 L} (h : w880964 x x') (S : L) : w911999 x x' S ↔
    ∀ a, x.v008408 {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := w047084.w023243 h S
theorem w911999.symm {x x' : w560912 L} {S : L} (h : w911999 x x' S) : w911999 x' x S :=
  show w530770 (v777704 S) x' + w530770 (v777704 S) x = 0 from (add_comm _ _).trans h
theorem w746031.symm {x x' z : w560912 L} (h : w746031 x x' z) : w746031 x' x z := fun a => (h a).symm
theorem w880964.w426676 {x x' : w560912 L} (h : w880964 x x') : w911999 x x' ⊥ ∧ w911999 x x' ⊤ ∧
    SupClosed {S | w911999 x x' S} ∧ InfClosed {S | w911999 x x' S} ∧
    w919496.v510590 {S | w911999 x x' S} ⊆ {S | w911999 x x' S} := w047084.w426676 h
theorem w880964.w718488 {x x' : w560912 L} (h : w880964 x x') (φ : ℝ → ℝ) (hφ : w143928 φ)
    (hφ' : w143928 fun a => -φ (-a)) {S : L} (hS : w911999 x x' S) :
    w911999 (w560912.comp φ hφ x) (w560912.comp _ hφ' x') S :=
  w047084.w718488 h φ hφ hφ' hS
section Shift
variable {n n' x y z : w560912 L} (h : w880964 n n')
include h
theorem w880964.w472739 : w746031 n n' n := h.w083920.2 (w216329 h)
theorem w880964.w190929 : w746031 n n' n' := h.w083920.2 (w216329 h.symm).symm
theorem w880964.w906249 (c : ℝ) : w746031 n n' (const c) := by
  refine (h.w584887 _).2 ?_
  rw [w120078, w120078, h.v463997]
  ring
theorem w880964.w426290 (hx : w746031 n n' x) (a : ℝ≥0) : w746031 n n' (a • x) :=
  h.w083920.2 ((h.w083920.1 hx).smul a)
theorem w880964.w867545 (hx : w746031 n n' x) (hy : w746031 n n' y) : w746031 n n' (x ⊞₂ y) :=
  h.w083920.2 ((h.w083920.1 hx).box h (h.w083920.1 hy))
theorem w880964.w651856 : v767560.w248633 {z | w746031 n n' z} := by
  rw [show {z | w746031 n n' z} = {z | w478944 n n' z} from Set.ext fun _ => h.w083920]
  exact w076971 h
theorem w880964.w305559 (hx : w746031 n n' x) (a : ℝ≥0) : w746031 (a • n) (a • n') x :=
  (h.smul a).w083920.2 ((h.w083920.1 hx).v391426 a)
theorem w880964.w527326 (hx : w746031 n n' x) : x ⊞₂ n ⊞₂ n' = x :=
  (h.w083920.1 hx).v193183 h
theorem w880964.w772878 (hx : w746031 n n' x) (hy : w746031 n n' y) : w530770 n (x ⊞₂ y) = w530770 n x + w530770 n y :=
  (h.w083920.1 hx).w772878 h (h.w083920.1 hy)
theorem w880964.w828581 (hx : w746031 n n' x) (hz : w746031 n n' z) : w530770 z (x ⊞₂ n) = w530770 z x + w530770 z n :=
  (h.w083920.1 hx).w828581 h (h.w083920.1 hz)
theorem w880964.w933315 (hx : w746031 n n' x) (hy : w746031 n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y :=
  (h.w083920.1 hx).w933315 h (h.w083920.1 hy)
theorem w880964.w184614 (hx : w746031 n n' x) (hy : w746031 n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) :=
  (h.w083920.1 hx).v084743 h (h.w083920.1 hy)
end Shift
theorem w880964.v193183 {x x' z z' : w560912 L} (h : w880964 x x') (hz : w746031 x x' z) (hz' : w746031 x x' z')
    (e : z ⊞₂ x = z' ⊞₂ x) : z = z' :=
  calc z = z ⊞₂ x ⊞₂ x' := (h.w527326 hz).symm
    _ = z' ⊞₂ x ⊞₂ x' := by rw [e]
    _ = z' := h.w527326 hz'

section w554195
variable {L' : Type*} [w694147 L'] (f : L →o L') (w573381 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
theorem w023146 (x y : w560912 L) :
    w530770 x y ≤ w530770 (v470658 f w573381 ht x) (v470658 f w573381 ht y) ∧ w225675 (v470658 f w573381 ht x) = w225675 x :=
  w047084.w023146 f w573381 ht x y
theorem w903514 (t : ℝ≥0) (x : w560912 L) : v470658 f w573381 ht (t • x) = t • v470658 f w573381 ht x := by
  rw [v050755, v050755, w188656]
theorem w200962 : v470658 f w573381 ht 0 = 0 := by
  simp only [v974325, w509320]
theorem w670827 : LipschitzWith 1 (v470658 f w573381 ht) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  obtain ⟨hxy, hx⟩ := w023146 f w573381 ht x y
  have hy := (w023146 f w573381 ht y x).2
  rw [NNReal.coe_one, one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [v758105, v758105, hx, hy]
  linarith
theorem w327571 {x y : w560912 L} (h : w530770 (v470658 f w573381 ht x) (v470658 f w573381 ht y) = w530770 x y) :
    dist (v470658 f w573381 ht x) (v470658 f w573381 ht y) = dist x y := by
  have hx := (w023146 f w573381 ht x y).2
  have hy := (w023146 f w573381 ht y x).2
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [v758105, v758105, hx, hy, h]
theorem w615912 {x y : w560912 L}
    (h : dist (v470658 f w573381 ht x) (v470658 f w573381 ht y) = dist x y) :
    v470658 f w573381 ht (x ⊞₂ y) = v470658 f w573381 ht x ⊞₂ v470658 f w573381 ht y :=
  w191633 (w670827 f w573381 ht) (w903514 f w573381 ht) h
theorem w749858 (x y : w560912 L) (h : w530770 (v470658 f w573381 ht x) (v470658 f w573381 ht y) = w530770 x y) :
    v470658 f w573381 ht (x ⊞₂ y) = v470658 f w573381 ht x ⊞₂ v470658 f w573381 ht y :=
  w615912 f w573381 ht (w327571 f w573381 ht h)
theorem w202104 {x y : w560912 L} (h : w530770 (v470658 f w573381 ht x) (v470658 f w573381 ht y) ≤ w530770 x y) :
    w663959 (v470658 f w573381 ht x) (v470658 f w573381 ht y) = w663959 x y :=
  w047084.w202104 f w573381 ht h
theorem w880964.v470658 {x x' : w560912 L} (h : w880964 x x')
    (e : dist (v470658 f w573381 ht x) (v470658 f w573381 ht x') = dist x x') :
    w880964 (v470658 f w573381 ht x) (v470658 f w573381 ht x') := by
  show w560912.v470658 f w573381 ht x ⊞₂ w560912.v470658 f w573381 ht x' = 0
  rw [← w615912 f w573381 ht e, show x ⊞₂ x' = 0 from h, w200962]
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
theorem w371787 : Isometry (v470658 f w573381 ht) :=
  Isometry.of_dist_eq fun x y => w269363 f w573381 ht hi x y
theorem w008466 (x y : w560912 L) : w530770 (v470658 f w573381 ht x) (v470658 f w573381 ht y) = w530770 x y :=
  w723331 (w371787 f w573381 ht hi) (w200962 f w573381 ht) x y
theorem w514415 (x y : w560912 L) : w663959 (v470658 f w573381 ht x) (v470658 f w573381 ht y) = w663959 x y :=
  w202104 f w573381 ht (w008466 f w573381 ht hi x y).le
theorem w464533 (x y : w560912 L) :
    v470658 f w573381 ht (x ⊞₂ y) = v470658 f w573381 ht x ⊞₂ v470658 f w573381 ht y :=
  w615912 f w573381 ht (w269363 f w573381 ht hi x y)
theorem w652631 : Set.range (v470658 f w573381 ht) = {y | ∀ a, y.step a ∈ Set.range f} :=
  w047084.w652631 f w573381 ht hi
end w554195
theorem w219764 {L' : Type*} [w694147 L'] (f : L →o L') (C : ℝ) (w573381 ht hb) (x y : w560912 L) :
    dist (w134097 f C w573381 ht hb x) (w134097 f C w573381 ht hb y) ≤ √C * dist x y :=
  w047084.w219764 f C w573381 ht hb x y

instance (S : L) : Fact (⊥ ≤ S) := ⟨bot_le⟩
instance (S : L) : Fact (S ≤ ⊤) := ⟨le_top⟩
theorem w849514 (b a : L) [Fact (b ≤ a)] : LipschitzWith 1 (v163401 b a) :=
  LipschitzWith.of_dist_le_mul fun x y =>
    (w219764 (w255355 b a) 1 (w027109 b a) _ _ x y).trans (by simp)
theorem w382896 (b a : L) [Fact (b ≤ a)] (x : w560912 L) :
    (v163401 b a x).v463997 = w530770 (v777704 a) x - w530770 (v777704 b) x :=
  w047084.w382896 x
theorem w359561 {x y : w560912 L} (h : ∀ a, 0 ≤ w530770 (v777704 (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.v008408 ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).v008408 :=
  w047084.w359561 h c
end w560912

end w357961
