module

public import P.M05537
public import P.M97127
public import P.M52225
import P.M95519

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w699014
open w903466 v767560 v287062

theorem w730136 {L : Type*} [w694147 L] {x y : w560912 L} (h : ∀ t, w530770 (w560912.v777704 (x.step t)) y = 0)
    (hy : y.v463997 = 0) : w530770 x y = 0 := by
  simp [w560912.w447700 x y, h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N} {Y : v287062 a} (Φ : v996760 Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem w780196 : w478944 (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h₁ := Φ.w403448 0 (by norm_num)
  have h₂ := Y.w224517.w572674 Φ.H₀
  rw [w316019] at h₁
  exact le_antisymm h₂ (by linarith)
theorem w171536 : ((p : ℝ) + 1) ^ 2 * w225675 (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.v384309 -
    2 * p * (p + 1) * ((p + 1) * w225675 (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * w225675 (Y.f 0) ^ 2 := by
  have h : w530770 Φ.H₀ (Y.h 0) = -w530770 Φ.H₀ (Y.f 0) := eq_neg_of_add_eq_zero_right (w780196 Φ)
  rw [hat, w909958, Φ.w380386, w889675, w659468, h, Y.w944535 (w689043 0), v996760.g]
  push_cast
  field_simp
  ring
theorem w019843 (s : OnePoint (ZMod p)) :
    a.w392085 (w121142 p w383107 (w164690 s)) (hat Φ) = Φ.H (w924615 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  have h₁ := Φ.w985462 (w164690 s) _ (v107074 0)
  have h₂ := Y.w985462 (w121142 p w383107 (w164690 s)) _ (w689043 0)
  rw [w971043] at h₁
  rw [show _ ∘ₗ _ = _ from w771067 w383107 (w164690 s) (n := 0) (by simp)] at h₂
  rw [← h₁]
  conv_rhs => rw [h, ← h₂]
  rw [hat, w696799.w392085, w127528, w919229]
  rfl

variable {d : w202324 a b} {Y' : v287062 b} (hY : d.w891620 Y Y')
include hY
theorem w646541 {u : N.F} (hu : w560912.w746031 (Y'.f 0) (Y'.h 0) u) (h0 : w530770 u (Y'.h 0) = 0) :
    w530770 (d.w392085 (hat Φ)) u = w530770 (d.w392085 Φ.H₀) u := by
  have h₁ := w033369 d.tow976979 hY.w990904 ((Y.w224517.w584887 _).2 (w780196 Φ))
  have h₂ : d.w392085 (hat Φ) = d.w392085 Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y'.h 0 := by
    rw [hY.2, hat, w202324.w392085, w739792, w823820]
    · rfl
    · rw [w823820, w659468, w659468, h₁.2.2]
  have h₃ : w560912.w746031 (Y'.f 0) (Y'.h 0) (d.w392085 Φ.H₀) := by rw [hY.1, hY.2]; exact h₁.1
  have w224517 : Y'.h 0 ⊞₂ Y'.f 0 = 0 := (w661912 _ _).trans Y'.w224517
  rw [w044525, h₂, w478944.w828581 (w586972 w224517 _) ((w478944.symm ((Y'.w224517.w584887 _).1 h₃)).v391426 _)
    ((w478944.symm ((Y'.w224517.w584887 _).1 hu)).v391426 _), w659468, h0, mul_zero, add_zero, w044525]
theorem w886167 {W : v287062 b} (hW : v874542 W Y') (i : ℕ) :
    w530770 (d.w392085 (hat Φ)) (W.f (i + 1)) = w530770 (d.w392085 Φ.H₀) (W.f (i + 1)) :=
  w646541 Φ hY (hW.w381038 (w689043 0) (by simp) (v107074 _) (.inl (by simp)))
    ((hW.w959880 (w689043 0) (v107074 _)).trans (by simp))
theorem w561229 {W : v287062 b} (hW : v874542 W Y') (i : ℕ) :
    w530770 (d.w392085 (hat Φ)) (W.h (i + 1)) = w530770 (d.w392085 Φ.H₀) (W.h (i + 1)) := by
  refine w646541 Φ hY (hW.w569088 (w689043 0) (by simp) (w689043 _) (.inl (by simp)))
    (hW.w318104 (w689043 _) (w689043 0) (LinearIndependent.pair_iff.2 fun s t h => ⟨?_, ?_⟩))
  · simpa using LinearMap.congr_fun h (e p (i + 1))
  · simpa using LinearMap.congr_fun h (e p 0)
theorem w430226 : (p + 1) * w225675 (Y.f 0) ^ 2 / 2 - Φ.g ≤ w530770 (d.w392085 (hat Φ)) (Y'.f 1) := by
  rw [w886167 Φ hY Y'.w863753 0, ← Φ.w415212, show Y'.f (0 + 1) = _ from hY.F (v107074 1)]
  exact w501434 _ _ _

omit hY
variable [IsAlgClosed K] (hM : M.v296260 = 1) (hN : N.v296260 = 1)
include hM in
theorem w344551 : (p ^ 2 + p + 1) * (Y.v384309 - p * w225675 (Y.f 0) ^ 2) ≤
    w980156 (v718188 (b.comp (w121142 p w383107)) (d.w392085 (hat Φ))) ^ 2 := by
  have h₁ := w841785 hM d.tow976979 fun s => Φ.H (w924615 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
  have h₂ : v718188 (b.comp (w121142 p w383107)) (d.w392085 (hat Φ)) =
      fun s => d.tow976979.w392085 (Φ.H (w924615 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0) := funext fun s => by
    rw [v718188, w696799.w936682, ← d.w861383, w019843, w202324.w392085]
  rw [h₂]
  exact (Φ.w284285.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (w603083 _) h₁ 2)

variable {X : v287062 a} {X' : v287062 b} (hX : d.w891620 X X') (B : w882689 X')
  (hK : w316019 (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem w745285 (δ) : w530770 (d.w392085 Φ.H₀) (((B.v163401 hN w383107).w740982 δ).f 1) = 0 ∧
    w530770 (d.w392085 Φ.H₀) (((B.v163401 hN w383107).w740982 δ).h 1) = 0 := by
  have w278090 := fun t => (B.v163401 hN w383107).w975877 hN 1 ((d.w392085 Φ.H₀).step t) (fun v φ hφ h0 w573381 => by
    have hv' : w166090 w383107 v ≠ 0 := fun h => w573381 (by rw [← w442896 w383107, h, map_zero])
    have w224517 := X'.w066619 (hφ.w946462 w383107) (d := w166090 w383107 v) (by rwa [w442896])
    change w560912.w911999 (X'.F (w166090 w383107 v)) (X'.H (w946462 w383107 φ)) _
    rw [hX.F hv', hX.H (hφ.w946462 w383107)] at w224517 ⊢
    exact (w033369 d.tow976979 w224517 (Φ.w965404 hK hφ (h0 0 one_pos) w573381).1).1 t) δ (e p 1) (w864331 p 1)
    (w689043 1) (fun i hi => by simp [hi.ne']) (by simp)
  exact ⟨w730136 (fun t => (w278090 t).1) (w292090 _ (v107074 1)),
    w730136 (fun t => (w278090 t).2) (w564652 _ (w689043 1))⟩

include hM in
theorem w513977 (d : w202324 a b) (B₁ : w882689 (X'.v163401 w383107)) (c) :
    w730013 B₁ (v718188 (b.comp (w121142 p w383107)) (d.w392085 (hat Φ))) c ≤ p * ((p + 1) ^ 2 * w225675 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 -
      (p + 1) * Φ.g - w225675 ((B₁.w740982 c).f 0) ^ 2) := by
  have h₁ := w344551 Φ (d := d) hM
  rw [w014519, show w225675 (d.w392085 (hat Φ)) = _ from w305770 _ _, w171536]
  rw [w849625 hM] at h₁ ⊢
  linarith

variable {γ : w354910 (p := p)} (hγ : d.w891620 Y (B.w740982 γ))
include hX hK hγ in
theorem w169013 : v010282 (B.v163401 hN w383107) (d.w392085 (hat Φ)) := fun δ => by
  have h := w745285 Φ hN hX B hK δ
  rw [B.w854781, w832055, w121323] at h ⊢
  exact ⟨(w886167 Φ hγ (B.v670676 δ γ) 1).trans h.1, (w561229 Φ hγ (B.v670676 δ γ) 1).trans h.2⟩
theorem w988132 (δ) : ((B.v163401 hN w383107).w740982 δ).f 0 = (B.w740982 δ).f 1 := by rw [B.w854781, w832055]; rfl
include hγ in
theorem w377664 : γ.w617790 B.m = (p + 1) ^ 2 * w225675 (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * w087324 ((B.v163401 hN w383107).w740982 γ) ((B.v163401 hN w383107).w740982 γ.v365686) +
      2 * w225675 (((B.v163401 hN w383107).w740982 γ.v365686).f 0) ^ 2 := by
  have h : w225675 (((B.v163401 hN w383107).w740982 γ).f 0) = w225675 (Y.f 0) := by
    rw [w988132, f, hγ.F (v107074 1), ← Y.w211348 (v107074 1)]
    exact w305770 _ _
  rw [← B.w049227 hN w383107, ← (B.v163401 hN w383107).w027139 hN, ((B.v163401 hN w383107).w645476 hN γ).eq,
    w621962 ((B.v163401 hN w383107).v670676 _ _), h]
  ring

include hM hN hX hK hγ
theorem v896264 : Y.S ^ 2 = γ.w617790 B.m := by
  refine le_antisymm ?_ ?_
  · rw [← B.w027139 hN]
    exact pow_le_pow_left₀ (w603083 _) (w327479 hM hγ) 2
  · have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h₁ := le_of_mul_le_mul_left
      (((w169013 Φ hN hX B hK hγ).w452053 hN γ).trans (w513977 Φ hM d (B.v163401 hN w383107) γ.v365686)) hp
    have h₂ := mul_le_mul_of_nonneg_left (w430226 Φ hγ) (show (0 : ℝ) ≤ p + 1 by positivity)
    rw [← w988132 hN] at h₂
    rw [w377664 hN B hγ]
    linarith

omit hγ in
theorem w429464 {l : ℝ≥0} (hl : w030636 p B.m l) (hγ : d.w891620 Y (B.w740982 (.const l))) :
    w225675 ((B.w740982 (w354910.const l).v365686).f 1) ^ 2 ≤ w530770 (d.w392085 Φ.H₀) ((B.w740982 (w354910.const l).v365686).f 1) ∧
      w225675 ((B.w740982 (w354910.const l).v365686).f 1) ^ 2 =
        (p + 1) ^ 2 * w225675 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hx := (v896264 Φ hM hN hX B hK hγ).trans (w377664 hN B hγ)
  have h := (w169013 Φ hN hX B hK hγ).w523586 hN (l := l) (by rwa [B.w049227])
    (E := (p + 1) * w225675 (Y.f 0) ^ 2 / 2 - Φ.g -
      w087324 ((B.v163401 hN w383107).w740982 (.const l)) ((B.v163401 hN w383107).w740982 (w354910.const l).v365686))
    (by rw [w988132 hN B (.const l)]; linarith [w430226 Φ hγ])
    ((w513977 Φ hM d _ _).trans_eq (by rw [hx]; ring))
  rw [w988132, w886167 Φ hγ (B.v670676 _ _) 0] at h
  rw [w988132] at hx
  exact ⟨h.1, by linear_combination -hx / 2 - (p + 1) * h.2⟩

end w357961.w080701.w699014
