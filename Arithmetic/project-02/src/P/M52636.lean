module

public import P.M22167
public import P.M48901
import P.M65838

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w830403
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {X : v287062 a} {ε : ℝ} (Φ : v996760 X ε)
variable {a' : w696799 (w921064 p) N} (c : w202324 (a.comp (w121142 p w383107)) a') (b' : N.F)

def v921748 (v : v954643 p) : N.F := c.tow976979.w392085 (Φ.H v) ⊞₂ b'
variable {c b'}
theorem w565966 (hb' : ∀ g, a'.w392085 g b' = b') (g : w921064 p) {v : v954643 p} (w573381 : v ≠ 0) :
    a'.w392085 g (v921748 Φ c b' v) = v921748 Φ c b' (g.1 v) := by
  rw [v921748, w223838, hb', v921748, ← Φ.w985462 g v w573381]
  exact congrArg (· ⊞₂ b') (c.w861383 g _).symm
theorem w067117 (hb' : ∀ g, a'.w392085 g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    w530770 (v921748 Φ c b' (w924615 s)) (v921748 Φ c b' (w924615 t)) = w530770 (v921748 Φ c b' (e p 0)) (v921748 Φ c b' (e p 1)) := by
  obtain ⟨g, hg₀, hg₁⟩ := w761074 h
  rw [← w909138 a' g (v921748 Φ c b' (e p 0)), w565966 Φ hb' g (v107074 0), w565966 Φ hb' g (v107074 1), hg₀, hg₁]

variable (hc : w322504.w344565 c.tow976979 Φ.b b')
include hc
theorem w998404 (v : v954643 p) : v921748 Φ c b' v ⊞₂ c.tow976979.w392085 Φ.b = c.tow976979.w392085 (Φ.H v) :=
  hc.w224517.symm.w527326 (hc.w990904 _).symm
theorem w386182 (v : v954643 p) : w560912.w746031 (c.tow976979.w392085 Φ.b) b' (v921748 Φ c b' v) :=
  hc.w224517.w867545 (hc.w990904 _) hc.w224517.w190929
theorem w696563 (z : M.F) (v : v954643 p) :
    w530770 (c.tow976979.w392085 z) (v921748 Φ c b' v) = w530770 (c.tow976979.w392085 z) (c.tow976979.w392085 (Φ.H v)) - w530770 z Φ.b := by
  have h₁ := hc.w224517.symm.w828581 (hc.w990904 (Φ.H v)).symm (hc.w990904 z).symm
  rw [hc.w224517.w860340 (hc.w990904 z), hc.w360990] at h₁
  exact h₁
theorem w335545 {v : v954643 p} (w573381 : v ≠ 0) : w530770 (v921748 Φ c b' v) (c.tow976979.w392085 Φ.b) = 0 := by
  rw [w044525, w696563 Φ hc, w044525, w206583]
  exact sub_eq_zero.2 ((hc.w360990 _).trans (w897099 Φ w573381))
theorem w507669 {v : v954643 p} (w573381 : v ≠ 0) : w225675 (v921748 Φ c b' v) ^ 2 = w225675 Φ.H₀ ^ 2 - w225675 Φ.b ^ 2 := by
  have h₁ := w909958 (v921748 Φ c b' v) (c.tow976979.w392085 Φ.b)
  rw [w998404 Φ hc, w335545 Φ hc w573381, w305770, w305770, w944535 Φ w573381] at h₁
  linarith
theorem w763420 : (v921748 Φ c b' (e p 0)).v463997 = 0 := by
  have h₁ := w560912.w115079 (v921748 Φ c b' (e p 0)) (c.tow976979.w392085 Φ.b)
  rw [w998404 Φ hc, w321507, w321507, w551979] at h₁
  linarith
theorem w425349 (hb' : ∀ g, a'.w392085 g b' = b') {ξ : N.F} (hξ : ∀ᶠ n in atTop, a'.w392085 (w825630 p 0 n) ξ = ξ) :
    w530770 (v921748 Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hξ
  obtain ⟨ex, w802162⟩ := Φ.w800454.w732221 (addRightEmbedding m)
  have hc' : w322504.w344565 c.tow976979 (v042171 ((fun n => Φ.H (e p n)) ∘ addRightEmbedding m)) b' := by rwa [w802162]
  have bound := fun n => (ex.w542206 hc' n).trans_eq (mul_comm _ _)
  refine w616788 (ξ := ξ) bound fun i => ?_
  rw [← w909138 a' (w825630 p 0 (i + m)), hm _ (Nat.le_add_left m i), w565966 Φ hb' _ (v107074 0), w951464,
    Equiv.swap_apply_left]
  rfl
theorem w695864 (hb' : ∀ g, a'.w392085 g b' = b') : w530770 (v921748 Φ c b' (e p 0)) (v921748 Φ c b' (e p 1)) ≤ 0 := by
  refine w425349 Φ hc hb' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [w565966 Φ hb' _ (v107074 1), w951464, Equiv.swap_apply_of_ne_of_ne one_ne_zero hn.ne]
theorem w167338 {x x' : M.F} (ho : w560912.w880964 x x') (hb : w560912.w746031 x x' Φ.b) {v : v954643 p}
    (hH : w560912.w746031 x x' (Φ.H v)) : w560912.w746031 (c.tow976979.w392085 x) (c.tow976979.w392085 x') (v921748 Φ c b' v) ∧
      w530770 (v921748 Φ c b' v) (c.tow976979.w392085 x) = w530770 (Φ.H v) x - w530770 Φ.b x := by
  obtain ⟨o, -, k⟩ := w871867 hc ho hb
  obtain ⟨k', e, -⟩ := w033369 c.tow976979 o hH
  refine ⟨o.w867545 k' k, ?_⟩
  rw [w044525, w696563 Φ hc, w044525, w044525 x]
  exact congrArg (· - _) e

theorem w416996 [IsAlgClosed K] (hM : M.v296260 = 1) (hl : X.w628572 0 Φ.H₀) (t : ℝ≥0) :
    w980156 (fun s => Φ.H (w924615 s) ⊞₂ t • X.h 0) ^ 2 ≤ w980156 (fun s => v921748 Φ c b' (w924615 s)) ^ 2 +
      (p + 1) ^ 2 * (w225675 Φ.b ^ 2 + t ^ 2 * w225675 (X.f 0) ^ 2 - 2 * t * w530770 Φ.b (X.f 0)) := by
  have l := (w646004 X 0).symm
  have lb := (w651671 Φ hl).symm
  have w844682 := fun s : OnePoint (ZMod p) => (w267773 Φ hl (w888454 s)).symm
  obtain ⟨o, w091031, kb'⟩ := w871867 hc l lb
  have w117922 := fun s => w167338 Φ hc l lb (w844682 s)
  have w163234 := o.smul t
  have label : ∀ s, c.tow976979.w392085 (Φ.H (w924615 s) ⊞₂ t • X.h 0) =
      v921748 Φ c b' (w924615 s) ⊞₂ (c.tow976979.w392085 Φ.b ⊞₂ t • c.tow976979.w392085 (X.h 0)) := fun s => by
    rw [← w163234.w184614 (o.w305559 (w117922 s).1 t) (o.w305559 w091031 t), w998404 Φ hc, w739792,
      w823820]
    rw [w823820, w659468, w659468, (w033369 c.tow976979 o (w844682 s)).2.1]
  have w775305 : ∀ s, w530770 (v921748 Φ c b' (w924615 s)) (c.tow976979.w392085 Φ.b ⊞₂ t • c.tow976979.w392085 (X.h 0)) = 0 := fun s => by
    have h₁ : w530770 Φ.H₀ (X.h 0) = w530770 Φ.b (X.h 0) := by
      rw [l.symm.w860340 hl, l.symm.w860340 lb.symm, w369939 Φ hl]
    rw [o.w388871 w091031 (w117922 s).1 t, w335545 Φ hc (w888454 s), (w117922 s).2,
      w473198 Φ (w898615 X) (w888454 s), h₁, sub_self, mul_zero, add_zero]
  have level : w225675 (c.tow976979.w392085 Φ.b ⊞₂ t • c.tow976979.w392085 (X.h 0)) ^ 2 =
      w225675 Φ.b ^ 2 + t ^ 2 * w225675 (X.f 0) ^ 2 - 2 * t * w530770 Φ.b (X.f 0) := by
    rw [w909958, w889675, w659468, w305770, w305770, l.symm.w362796,
      (w033369 c.tow976979 o lb).2.1, l.symm.w860340 lb.symm]
    ring
  have split := w756952 ((w794493 c.tow976979).trans hM) (fun s => v921748 Φ c b' (w924615 s))
    (w163234.box hc.w224517 (o.w305559 w091031 t) (o.w305559 kb' t))
    (fun s => w163234.w271414 hc.w224517 (o.w305559 w091031 t) (o.w305559 kb' t) (o.w305559 (w117922 s).1 t)
      (w386182 Φ hc _)) (Finset.sum_eq_zero fun s _ => w775305 s)
  have up := w841785 hM c.tow976979 fun s => Φ.H (w924615 s) ⊞₂ t • X.h 0
  rw [← level]
  refine (pow_le_pow_left₀ (w603083 _) up 2).trans_eq (Eq.trans ?_ split)
  exact congrArg (fun z => w980156 z ^ 2) (funext label)

end w357961.w080701.w830403
