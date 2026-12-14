module

public import P.M05776
public import P.M97127
public import P.M52225
import P.M22167
import P.M10397

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w318114
open w903466 v767560 v287062 w830403

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N} {d : w202324 a b} {X Y : v287062 a}
  {X' : v287062 b} (Φ : v996760 Y 0) {B : w882689 X'} {γ : w354910 (p := p)}

theorem w219545 {Y' : v287062 b} (hY : d.w891620 Y Y') :
    d.w392085 Φ.w283160 = d.w392085 Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  have h := w033369 d.tow976979 hY.w990904 (v996760.w743117.w006794 Φ Φ.w403448).1
  rw [hY.2, v996760.w283160, w202324.w392085, w202324.w392085, w202324.w392085, w739792, w823820]
  rw [w823820, w659468, w659468, h.2.2]
theorem w385425 {Y' : v287062 b} (hY : d.w891620 Y Y') :
    d.w392085 Φ.sig = d.w392085 Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  obtain ⟨h₁, h₂⟩ := w588523 hY
  have w224517 : w560912.w880964 (d.w392085 Y.V) (d.w392085 Y.V') := h₁.symm ▸ h₂.symm ▸ Y'.w816516
  have h := w033369 d.tow976979 w224517 Φ.w264957.1
  rw [← h₂, v996760.sig, w202324.w392085, w202324.w392085, w202324.w392085, w739792, w823820]
  rw [w823820, w659468, w659468, h.2.2]

variable [IsAlgClosed K] (hM : M.v296260 = 1) (hN : N.v296260 = 1)
include hN in
theorem w911139 (hX : d.w891620 X X') (hK : Φ.w743117 X 0) (B : w882689 X') (i : ℕ) :
    w280460 B (i + 1) (d.w392085 Φ.b) := fun δ => by
  have w278090 := fun t => (B.v163401 hN w383107).w990904 hN ((d.w392085 Φ.b).step t) (fun v φ hφ w573381 => by
    have w224517 := w793727 X' hφ w573381
    change w560912.w911999 (X'.F (w166090 w383107 v)) (X'.H (w946462 w383107 φ)) _
    rw [hX.F (w577917 w383107 (w889685 w573381)), hX.H (hφ.w946462 w383107)] at w224517 ⊢
    exact (w033369 d.tow976979 w224517 ((hK.w006794 Φ).2 v φ hφ w573381).1).1 t) δ (e p i) (w864331 p i)
    (w689043 i) (by simp)
  simp only [B.w854781, w832055, w121323, w758855] at w278090
  exact ⟨fun t => by rw [w560912.w911999, (w278090 t).1, (w278090 t).2, add_zero],
    w699014.w730136 (fun t => (w278090 t).1) (w292090 _ (v107074 _))⟩

include hM in
theorem w801642 {P : N.F} (h0 : w530770 (d.w392085 Φ.b) P = 0) (h₁ : w225675 P ^ 2 ≤ w530770 (d.w392085 Φ.H₀) P)
    (h₂ : w225675 P ^ 2 = (p + 1) ^ 2 * w225675 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    w225675 Φ.w283160 ^ 2 = Y.S ^ 2 / 2 ∧ d.w392085 Φ.H₀ = d.w392085 Φ.b ⊞₂ P ∧ w530770 (d.w392085 Φ.H₀) (d.w392085 Φ.b) = w530770 Φ.H₀ Φ.b := by
  have hH : w225675 (d.w392085 Φ.H₀) ^ 2 = (p + 1) ^ 2 * w225675 (Y.f 0) ^ 2 / 2 + Y.S ^ 2 := by
    rw [w202324.w392085, w305770, Φ.w380386, w849625 hM]
  have hw : w225675 (d.w392085 Φ.b ⊞₂ P) ^ 2 = w225675 Φ.b ^ 2 + w225675 P ^ 2 := by
    rw [w909958, h0, w202324.w392085, w305770, mul_zero, add_zero]
  have hb : w530770 Φ.H₀ Φ.b = w225675 Φ.b ^ 2 := w897099 Φ (v107074 0)
  have h₃ : w530770 Φ.H₀ Φ.b ≤ w530770 (d.w392085 Φ.H₀) (d.w392085 Φ.b) := w501434 _ _ _
  have h₄ := w828581 (d.w392085 Φ.H₀) (d.w392085 Φ.b) P
  have h₅ := Φ.w679209
  have h₆ := Φ.w422062 hM
  have eq : d.w392085 Φ.H₀ = d.w392085 Φ.b ⊞₂ P := w620398 (by linarith) (by linarith)
  rw [← eq] at hw
  rw [← eq, w206583] at h₄
  exact ⟨by linarith, eq, by linarith⟩

omit [IsAlgClosed K] in
theorem w154686 {u : N.F} (h₁ : w280460 B 1 u) :
    u ⊞₂ (B.w740982 γ.v365686).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.w740982 γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.w740982 γ).h 0 ⊞₂ B.w499190 γ.w929785 γ.w359030 1 := by
  set t := ((p : ℝ≥0) + 1) / 2
  have hl := (w038099 B γ zero_ne_one).smul t
  have o := (w646004 (B.w740982 γ) 1).symm
  have w289015 := w646004 (B.w740982 γ.v365686) 1
  have w117922 := o.w305559 (w940489 (B.v670676 γ.v365686 γ) 1 1).symm t
  have w990904 : ∀ {v}, w280460 B 1 v → _ := fun h => o.w305559 (h γ).1.symm t
  rw [← w432833, V', w658576, ← (o.smul t).w184614 ((o.smul t).w867545 (w990904 h₁) w117922) (w990904 hl),
    ← (o.smul t).w184614 (w990904 (h₁.box hl)) w117922, w661912 _ (t • (B.w740982 γ).h 0),
    ← w289015.w184614 (hl _).1 (h₁ _).1, w661912 (t • (B.w740982 γ).h 0)]

include hM hN in
theorem w135072 (hX : d.w891620 X X') (hK : Φ.w743117 X 0) (hγ : d.w891620 Y (B.w740982 γ))
    (h₁ : w225675 ((B.w740982 γ.v365686).f 1) ^ 2 ≤ w530770 (d.w392085 Φ.H₀) ((B.w740982 γ.v365686).f 1))
    (h₂ : w225675 ((B.w740982 γ.v365686).f 1) ^ 2 = (p + 1) ^ 2 * w225675 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    w225675 Φ.w283160 ^ 2 = Y.S ^ 2 / 2 ∧ d.w392085 Φ.H₀ = d.w392085 Φ.b ⊞₂ (B.w740982 γ.v365686).f 1 ∧
      w530770 (d.w392085 Φ.H₀) (d.w392085 Φ.b) = w530770 Φ.H₀ Φ.b ∧ d.w392085 Φ.sig = d.w392085 Φ.w283160 ⊞₂ B.w499190 γ.w929785 γ.w359030 1 ∧
      ∀ δ i, 1 ≤ i → (B.w740982 δ).w628572 i (d.w392085 Φ.w283160) ∧ w530770 (d.w392085 Φ.w283160) ((B.w740982 δ).f i) = 0 := by
  have hb := w911139 Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := w801642 Φ hM (hb 0 γ.v365686).2 h₁ h₂
  have e₄ := w219545 Φ hγ
  refine ⟨e₁, e₂, e₃, by rw [w385425 Φ hγ, e₂, e₄, w154686 (hb 0)], fun δ i hi => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact e₄ ▸ (hb i).box ((w038099 B γ (Nat.succ_ne_zero i).symm).smul _) δ

end w357961.w080701.w318114
