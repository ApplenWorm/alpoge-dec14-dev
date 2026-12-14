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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {X : v287062 a} {ε : ℝ} (Φ : v996760 X ε)
variable {a' : w696799 (w921064 p) N} (c : w202324 (a.comp (w121142 p w383107)) a') (b' : N.F)

def v921748 (v : v954643 p) : N.F := c.tow976979.w392085 (Φ.H v) ⊞₂ b'
variable {c b'}
theorem w565966 (hb' : ∀ g, a'.w392085 g b' = b') (g : w921064 p) {v : v954643 p} (w573381 : v ≠ 0) :
    a'.w392085 g (v921748 Φ c b' v) = v921748 Φ c b' (g.1 v) := by
  unfold v921748
  rw [w223838, hb', ← Φ.w985462 g v w573381]
  exact congrArg (· ⊞₂ b') (c.w861383 g _).symm
theorem w067117 (hb' : ∀ g, a'.w392085 g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    w530770 (v921748 Φ c b' (w924615 s)) (v921748 Φ c b' (w924615 t)) =
      w530770 (v921748 Φ c b' (e p 0)) (v921748 Φ c b' (e p 1)) := by
  obtain ⟨g, h₀, h₁⟩ := w761074 h
  rw [← h₀, ← h₁, ← w565966 Φ hb' g (v107074 0), ← w565966 Φ hb' g (v107074 1), w909138]
variable (hc : w322504.w344565 c.tow976979 Φ.b b')
include hc
theorem w998404 (v : v954643 p) : v921748 Φ c b' v ⊞₂ c.tow976979.w392085 Φ.b = c.tow976979.w392085 (Φ.H v) :=
  hc.w224517.symm.w527326 (hc.w990904 _).symm
theorem w386182 (v : v954643 p) : w560912.w746031 (c.tow976979.w392085 Φ.b) b' (v921748 Φ c b' v) :=
  hc.w224517.w867545 (hc.w990904 _) hc.w224517.w190929
theorem w696563 (z : M.F) (v : v954643 p) :
    w530770 (c.tow976979.w392085 z) (v921748 Φ c b' v) =
      w530770 (c.tow976979.w392085 z) (c.tow976979.w392085 (Φ.H v)) - w530770 z Φ.b := by
  rw [v921748, hc.w224517.symm.w828581 (hc.w990904 _).symm (hc.w990904 z).symm]
  linarith [(hc.w224517.w584887 _).1 (hc.w990904 z), hc.w360990 z]
theorem w335545 {v : v954643 p} (w573381 : v ≠ 0) : w530770 (v921748 Φ c b' v) (c.tow976979.w392085 Φ.b) = 0 := by
  rw [w044525, w696563 Φ hc, w044525 (c.tow976979.w392085 Φ.b), hc.w360990, w897099 Φ w573381, w206583, sub_self]
theorem w507669 {v : v954643 p} (w573381 : v ≠ 0) :
    w225675 (v921748 Φ c b' v) ^ 2 = w225675 Φ.H₀ ^ 2 - w225675 Φ.b ^ 2 := by
  rw [v921748, w909958, w305770, w944535 Φ w573381, (w098175 hc.w224517).1, w305770]
  linarith [(hc.w224517.w584887 _).1 (hc.w990904 (Φ.H v)), hc.w360990 (Φ.H v), w897099 Φ w573381]
theorem w763420 : (v921748 Φ c b' (e p 0)).v463997 = 0 := by
  rw [v921748, w560912.w115079, hc.w224517.v463997, w321507, w321507, w551979]
  exact add_neg_cancel _
theorem w425349 (hb' : ∀ g, a'.w392085 g b' = b') {ξ : N.F}
    (hξ : ∀ᶠ n in atTop, a'.w392085 (w825630 p 0 n) ξ = ξ) : w530770 (v921748 Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hξ
  obtain ⟨hx, w802162⟩ := Φ.w800454.w732221 ⟨(k + ·), add_right_injective k⟩
  refine w616788 (ξ := ξ) (x := fun i => v921748 Φ c b' (e p (k + i)))
    (fun n => (hx.w542206 (w802162 ▸ hc) n).trans_eq (mul_comm _ _)) fun i => le_of_eq ?_
  rw [← w909138 a' (w825630 p 0 (k + i)), w565966 Φ hb' _ (v107074 0), w951464,
    Equiv.swap_apply_left, hk _ (by omega)]
theorem w695864 (hb' : ∀ g, a'.w392085 g b' = b') :
    w530770 (v921748 Φ c b' (e p 0)) (v921748 Φ c b' (e p 1)) ≤ 0 :=
  w425349 Φ hc hb' <| (eventually_ge_atTop 2).mono fun n hn => by
    rw [w565966 Φ hb' _ (v107074 1), w951464, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
theorem w167338 {x x' : M.F} (ho : w560912.w880964 x x') (hb : w560912.w746031 x x' Φ.b) {v : v954643 p}
    (hH : w560912.w746031 x x' (Φ.H v)) : w560912.w746031 (c.tow976979.w392085 x) (c.tow976979.w392085 x') (v921748 Φ c b' v) ∧
      w530770 (v921748 Φ c b' v) (c.tow976979.w392085 x) = w530770 (Φ.H v) x - w530770 Φ.b x := by
  obtain ⟨o, -, kb'⟩ := w871867 hc ho hb
  obtain ⟨w093005, w239445, -⟩ := w033369 _ o hH
  refine ⟨o.w867545 w093005 kb', ?_⟩
  rw [v921748, w044525, o.w772878 w093005 kb', w044525 (c.tow976979.w392085 x), w239445, w044525 Φ.b]
  linarith [(hc.w224517.w584887 _).1 (hc.w990904 x), hc.w360990 x]
theorem w416996 [IsAlgClosed K] (hM : M.v296260 = 1) (hl : X.w628572 0 Φ.H₀) (t : ℝ≥0) :
    w980156 (fun s => Φ.H (w924615 s) ⊞₂ t • X.h 0) ^ 2 ≤ w980156 (fun s => v921748 Φ c b' (w924615 s)) ^ 2 +
      (p + 1) ^ 2 * (w225675 Φ.b ^ 2 + t ^ 2 * w225675 (X.f 0) ^ 2 - 2 * t * w530770 Φ.b (X.f 0)) := by
  have w531197 := w646004 X 0
  have w091031 := w651671 Φ hl
  obtain ⟨o, w817625, kb'⟩ := w871867 hc w531197 w091031
  have o' := o.symm.smul t
  have par := fun {z} (k : w560912.w746031 (c.tow976979.w392085 (X.h 0)) (c.tow976979.w392085 (X.f 0)) z) =>
    (o.symm.w083920.1 k).v391426 t
  have w117922 := fun s => w167338 Φ hc w531197.symm w091031.symm (w267773 Φ hl (w888454 s)).symm
  obtain ⟨w483171, w069785⟩ := w710409 o' hc.w224517 (par w817625.symm) (par kb'.symm)
  have w514821 : w530770 Φ.b (X.h 0) = w530770 Φ.H₀ (X.h 0) := by
    linarith [w369939 Φ hl, (w531197.w584887 _).1 w091031, (w531197.w584887 _).1 hl]
  have key : ∀ s, c.tow976979.w392085 (Φ.H (w924615 s) ⊞₂ t • X.h 0) =
      v921748 Φ c b' (w924615 s) ⊞₂ (c.tow976979.w392085 Φ.b ⊞₂ t • c.tow976979.w392085 (X.h 0)) := fun s => by
    rw [w739792, w823820, ← w998404 Φ hc (w924615 s), w478944.v084743 o' (par (w117922 s).1) (par w817625.symm)]
    rw [w823820, w659468, w659468,
      (w033369 _ o (w267773 Φ hl (w888454 s))).2.2]
  have hn : w225675 (c.tow976979.w392085 Φ.b ⊞₂ t • c.tow976979.w392085 (X.h 0)) ^ 2 =
      w225675 Φ.b ^ 2 + t ^ 2 * w225675 (X.f 0) ^ 2 - 2 * t * w530770 Φ.b (X.f 0) := by
    rw [w909958, w305770, w889675, w305770, w659468, w044525 (c.tow976979.w392085 Φ.b),
      hc.w360990, w044525 (X.h 0), (w098175 w531197).1]
    linear_combination 2 * (t : ℝ) * (w531197.w584887 _).1 w091031
  have e1 := w756952 ((w794493 c.tow976979).trans hM) (fun s => v921748 Φ c b' (w924615 s)) w483171
    (fun s => (w560912.w880964.w083920 w483171).2 (w069785 _ (par (w117922 s).1)
      (hc.w224517.w083920.1 (w386182 Φ hc _))))
    (Finset.sum_eq_zero fun s _ => by
      rw [w478944.w828581 o' (par w817625.symm) (par (w117922 s).1), w335545 Φ hc (w888454 s),
        w659468, (w117922 s).2, w473198 Φ (w898615 X) (w888454 s), w514821]
      ring)
  rw [hn, ← funext key] at e1
  exact e1 ▸ pow_le_pow_left₀ (w603083 _) (w841785 hM _ _) 2
end w357961.w080701.w830403
