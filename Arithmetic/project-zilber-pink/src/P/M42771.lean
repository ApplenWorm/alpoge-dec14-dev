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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N} {d : w202324 a b}
  {X Y : v287062 a} {X' : v287062 b} (Φ : v996760 Y 0) {B : w882689 X'} {γ : w354910 (p := p)}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem w371982 {x x' z : M.F} (h : w560912.w880964 (d.w392085 x) (d.w392085 x'))
    (hz : w560912.w746031 x x' z) (t : ℝ≥0) : d.w392085 (z ⊞₂ t • x) = d.w392085 z ⊞₂ t • d.w392085 x := by
  have k := (w033369 d.tow976979 h hz).2.1
  simp only [w202324.w392085] at k ⊢
  rw [w739792 _ (le_of_eq (by rw [w823820, w659468, w659468, k])), w823820]
theorem w219545 {Y' : v287062 b} (hY : d.w891620 Y Y') :
    d.w392085 Φ.w283160 = d.w392085 Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  rw [v996760.w283160, w371982 hY.w990904.symm
    (w651671 Φ (w869068 (Φ.w403448 0 (by norm_num)))).symm, hY.2]
theorem w385425 {Y' : v287062 b} (hY : d.w891620 Y Y') :
    d.w392085 Φ.sig = d.w392085 Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  have hV := w588523 hY
  rw [v996760.sig, w371982 (hV.1 ▸ hV.2 ▸ Y'.w816516.symm) Φ.w264957.1.symm, hV.2]
variable [IsAlgClosed K] (hM : M.v296260 = 1) (hN : N.v296260 = 1)
include hN in
theorem w911139 (hX : d.w891620 X X') (hK : Φ.w743117 X 0) (B : w882689 X') (i : ℕ) :
    w280460 B (i + 1) (d.w392085 Φ.b) := by
  intro δ
  have step := fun t => (B.v163401 hN w383107).w990904 hN ((d.w392085 Φ.b).step t) (fun v φ hφ w573381 => by
    have hv' : w166090 w383107 v ≠ 0 := fun h => w573381 (by rw [← w442896 w383107, h, map_zero])
    have w224517 := X'.w066619 (hφ.w946462 w383107) (d := w166090 w383107 v) (by rwa [w442896])
    change w560912.w911999 (X'.F (w166090 w383107 v)) (X'.H (w946462 w383107 φ)) _
    rw [hX.F hv', hX.H (hφ.w946462 w383107)] at w224517 ⊢
    exact (w033369 d.tow976979 w224517 ((hK.w006794 Φ).2 v φ hφ w573381).1).1 t) δ (e p i) (w864331 p i)
    (w689043 i) (by simp)
  have hf := w699014.w730136 (fun t => (step t).1) (w292090 _ (v107074 i))
  have hh := w699014.w730136 (fun t => (step t).2) (w564652 _ (w689043 i))
  rw [B.w854781, ← v287062.f, w832055] at hf
  rw [B.w854781, ← v287062.h, w121323] at hh
  exact ⟨(w646004 _ (w383107 i)).w943628 (by rw [hf, hh, add_zero]), hf⟩
include hM in
theorem w801642 {P : N.F} (h0 : w530770 (d.w392085 Φ.b) P = 0) (h₁ : w225675 P ^ 2 ≤ w530770 (d.w392085 Φ.H₀) P)
    (h₂ : w225675 P ^ 2 = (p + 1) ^ 2 * w225675 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    w225675 Φ.w283160 ^ 2 = Y.S ^ 2 / 2 ∧ d.w392085 Φ.H₀ = d.w392085 Φ.b ⊞₂ P ∧
      w530770 (d.w392085 Φ.H₀) (d.w392085 Φ.b) = w530770 Φ.H₀ Φ.b := by
  have w807418 : ∀ z, w225675 (d.w392085 z) = w225675 z := w305770 _
  have hQ : w225675 (d.w392085 Φ.b ⊞₂ P) ^ 2 = w225675 Φ.b ^ 2 + w225675 P ^ 2 := by rw [w909958, h0, w807418]; ring
  have hx : w225675 (d.w392085 Φ.H₀) ^ 2 = Y.v384309 := by rw [w807418, Φ.w380386]
  have lb : _ ≤ w530770 (d.w392085 Φ.H₀) (d.w392085 Φ.b) := w501434 _ _ _; have := w897099 Φ (v107074 0)
  have := w849625 hM Y; have := Φ.w679209; have := Φ.w422062 hM
  have eq := w966426 (w := d.w392085 Φ.H₀) ((pow_le_pow_iff_left₀ (w603083 _) (w603083 _)
    two_ne_zero).1 (by linarith)) (by linarith)
  have up := w828581 (d.w392085 Φ.H₀) (d.w392085 Φ.b) P
  have n := congrArg (fun z => w225675 z ^ 2) eq
  rw [← eq, w206583] at up
  exact ⟨by linarith, eq, by linarith⟩
omit [IsAlgClosed K] in
theorem w154686 {u : N.F} (h₁ : w280460 B 1 u) :
    u ⊞₂ (B.w740982 γ.v365686).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.w740982 γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.w740982 γ).h 0 ⊞₂ B.w499190 γ.w929785 γ.w359030 1 := by
  rw [← w432833 B γ 1, V', w658576]
  generalize ((p : ℝ≥0) + 1) / 2 = t
  have o := w646004 (B.w740982 γ) 1
  have o' := o.symm.smul t
  have k := fun {x} (hx : (B.w740982 γ).w628572 1 x) => o.symm.w305559 hx.symm t
  have c := w940489 (B.v670676 γ.v365686 γ) 1 1
  have l := o.w426290 (w254860 (B.v670676 γ γ) 1 0) t
  rw [← o'.w184614 (k (o.w867545 (h₁ γ).1 c)) (k l),
    ← o'.w184614 (k (o.w867545 (h₁ γ).1 l)) (k c)]
  congr 1
  rw [w661912, ← (w646004 _ 1).w184614
    ((w646004 _ 1).w426290 (w254860 (B.v670676 γ γ.v365686) 1 0) t) (h₁ γ.v365686).1, w661912 _ u]
include hM hN in
theorem w135072 (hX : d.w891620 X X') (hK : Φ.w743117 X 0) (hγ : d.w891620 Y (B.w740982 γ))
    (h₁ : w225675 ((B.w740982 γ.v365686).f 1) ^ 2 ≤ w530770 (d.w392085 Φ.H₀) ((B.w740982 γ.v365686).f 1))
    (h₂ : w225675 ((B.w740982 γ.v365686).f 1) ^ 2 =
      (p + 1) ^ 2 * w225675 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    w225675 Φ.w283160 ^ 2 = Y.S ^ 2 / 2 ∧ d.w392085 Φ.H₀ = d.w392085 Φ.b ⊞₂ (B.w740982 γ.v365686).f 1 ∧
      w530770 (d.w392085 Φ.H₀) (d.w392085 Φ.b) = w530770 Φ.H₀ Φ.b ∧
      d.w392085 Φ.sig = d.w392085 Φ.w283160 ⊞₂ B.w499190 γ.w929785 γ.w359030 1 ∧
      ∀ δ i, 1 ≤ i → (B.w740982 δ).w628572 i (d.w392085 Φ.w283160) ∧ w530770 (d.w392085 Φ.w283160) ((B.w740982 δ).f i) = 0 := by
  have hb := w911139 Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := w801642 Φ hM ((hb 0 γ.v365686).2) h₁ h₂
  refine ⟨e₁, e₂, e₃, by rw [w385425 Φ hγ, e₂, w154686 (hb 0), ← w219545 Φ hγ], fun δ i hi => ?_⟩
  rcases i with _ | j; · omega
  rw [w219545 Φ hγ]
  exact ((hb j).box ((w038099 B γ (Nat.succ_ne_zero j).symm).smul _)) δ
end w357961.w080701.w318114
