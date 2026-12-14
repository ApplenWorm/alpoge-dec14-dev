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

theorem w730136 {L : Type*} [w694147 L] {x y : w560912 L}
    (h : ∀ t, w530770 (w560912.v777704 (x.step t)) y = 0) (hy : y.v463997 = 0) : w530770 x y = 0 := by
  rw [w560912.w447700]; simp [h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N} {Y : v287062 a} (Φ : v996760 Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem w780196 : w478944 (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h := Φ.w403448 0 (by norm_num)
  rw [w316019] at h; exact le_antisymm (Y.w224517.w572674 _) (by linarith)

theorem w171536 : ((p : ℝ) + 1) ^ 2 * w225675 (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.v384309 -
    2 * p * (p + 1) * ((p + 1) * w225675 (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * w225675 (Y.f 0) ^ 2 := by
  have h : w530770 Φ.H₀ (Y.f 0) + w530770 Φ.H₀ (Y.h 0) = 0 := w780196 Φ
  rw [hat, w909958, w889675, w659468, Φ.w380386, Y.w944535 (w689043 0),
    eq_neg_of_add_eq_zero_right h, v996760.g]
  push_cast; field_simp; ring

theorem w019843 (s : OnePoint (ZMod p)) :
    a.w392085 (w121142 p w383107 (w164690 s)) (hat Φ) =
      Φ.H (w924615 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  rw [hat, w696799.w392085, w127528, w919229, ← w696799.w392085, ← w696799.w392085, Φ.w985462 _ _ (v107074 0), w971043,
    Y.w985462 _ _ (w689043 0)]
  exact congrArg (fun φ => _ ⊞₂ _ • Y.H φ) (w771067 w383107 _ (by simp [w383107]))

variable {d : w202324 a b} {Y' : v287062 b} (hY : d.w891620 Y Y')
include hY
theorem w646541 {u : N.F} (hu : w560912.w746031 (Y'.f 0) (Y'.h 0) u) (h0 : w530770 u (Y'.h 0) = 0) :
    w530770 (d.w392085 (hat Φ)) u = w530770 (d.w392085 Φ.H₀) u := by
  rw [hY.1, hY.2] at hu; rw [hY.2] at h0
  have ho : w560912.w880964 (d.w392085 (Y.f 0)) (d.w392085 (Y.h 0)) := by rw [← hY.1, ← hY.2]; exact Y'.w224517
  have hp : w530770 Φ.H₀ (Y.f 0) + w530770 Φ.H₀ (Y.h 0) = 0 := w780196 Φ
  obtain ⟨-, e₁, e₂⟩ : _ ∧ w530770 (d.w392085 Φ.H₀) (d.w392085 (Y.f 0)) = _ ∧
      w530770 (d.w392085 Φ.H₀) (d.w392085 (Y.h 0)) = _ :=
    w033369 d.tow976979 ho (Y.w224517.w083920.2 hp)
  have hu' : w530770 u (d.w392085 (Y.f 0)) + w530770 u (d.w392085 (Y.h 0)) = 0 := ho.w083920.1 hu
  rw [hat]
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht := (ho.smul t).symm
  have key := ht.w828581 (x := d.w392085 Φ.H₀) (z := u)
    (ht.w083920.2 (by simp only [w478944, w659468]; linear_combination t * (e₁ + e₂ + hp)))
    (ht.w083920.2 (by simp only [w478944, w659468]; linear_combination t * hu'))
  have hb := w739792 d.tow976979 (x := Φ.H₀) (y := t • Y.h 0) (by
    rw [w823820, w659468, w659468]; exact (congrArg _ e₂).le)
  rw [w823820] at hb
  rw [show d.w392085 (Φ.H₀ ⊞₂ t • Y.h 0) = d.w392085 Φ.H₀ ⊞₂ t • d.w392085 (Y.h 0) from hb, w044525, key,
    w659468, h0, mul_zero, add_zero, w044525]

theorem w886167 {W : v287062 b} (hW : v874542 W Y') (i : ℕ) :
    w530770 (d.w392085 (hat Φ)) (W.f (i + 1)) = w530770 (d.w392085 Φ.H₀) (W.f (i + 1)) := by
  have hn : (w864331 p 0) (e p (i + 1)) = 0 := by simp
  refine w646541 Φ hY (hW.w381038 (w689043 0) (by simp) (v107074 _) (.inl hn)) ?_
  simpa only [hn, ↓reduceIte] using hW.w959880 (w689043 0) (v107074 (i + 1))

theorem w561229 {W : v287062 b} (hW : v874542 W Y') (i : ℕ) :
    w530770 (d.w392085 (hat Φ)) (W.h (i + 1)) = w530770 (d.w392085 Φ.H₀) (W.h (i + 1)) := by
  have hn : (w864331 p (i + 1)) (e p 0) = 0 := by simp
  have hk := hW.w569088 (w689043 0) (by simp) (w689043 (i + 1)) (.inl hn)
  refine w646541 Φ hY hk ?_
  have h := hW.symm.w959880 (w689043 (i + 1)) (v107074 0)
  simp only [hn, ↓reduceIte] at h
  have hp : w530770 (W.h (i + 1)) (Y'.f 0) + w530770 (W.h (i + 1)) (Y'.h 0) = 0 := Y'.w224517.w083920.1 hk
  rw [w044525] at h
  change w530770 (W.h (i + 1)) (Y'.f 0) = 0 at h
  linarith

theorem w430226 : (p + 1) * w225675 (Y.f 0) ^ 2 / 2 - Φ.g ≤ w530770 (d.w392085 (hat Φ)) (Y'.f 1) := by
  rw [w886167 Φ hY Y'.w863753 0, show Y'.f (0 + 1) = d.w392085 (Y.f 1) from hY.F (v107074 1),
    ← Φ.w415212]
  exact w501434 d.tow976979 _ _

omit hY
variable [IsAlgClosed K] (hM : M.v296260 = 1) (hN : N.v296260 = 1)
include hM in
theorem w344551 : (p ^ 2 + p + 1) * (Y.v384309 - p * w225675 (Y.f 0) ^ 2) ≤
    w980156 (v718188 (b.comp (w121142 p w383107)) (d.w392085 (hat Φ))) ^ 2 := by
  refine (Φ.w284285.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (w603083 _)
    ((w841785 hM d.tow976979 _).trans_eq (congrArg w980156 (funext fun s => ?_))) 2)
  rw [v718188, w696799.w936682, ← w202324.w861383, w019843]; rfl

variable {X : v287062 a} {X' : v287062 b} (hX : d.w891620 X X') (B : w882689 X')
  (hK : w316019 (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem w745285 (δ) : w530770 (d.w392085 Φ.H₀) (((B.v163401 hN w383107).w740982 δ).f 1) = 0 ∧
    w530770 (d.w392085 Φ.H₀) (((B.v163401 hN w383107).w740982 δ).h 1) = 0 := by
  have w278090 := fun t => (B.v163401 hN w383107).w975877 hN 1 ((d.w392085 Φ.H₀).step t) (fun v φ hφ h0 w573381 => by
    have hu : w166090 w383107 v ≠ 0 := fun h => w573381 (by rw [← w442896 w383107, h, map_zero])
    have ho := X'.w066619 (hφ.w946462 w383107) (d := w166090 w383107 v) (by rwa [w442896])
    rw [hX.F hu, hX.H (hφ.w946462 w383107)] at ho
    show w560912.w911999 (X'.F (w166090 w383107 v)) (X'.H (w946462 w383107 φ)) _
    rw [hX.F hu, hX.H (hφ.w946462 w383107)]
    exact (w033369 d.tow976979 ho (Φ.w965404 hK hφ (h0 0 one_pos) w573381).1).1 t)
    δ (e p 1) (w864331 p 1) (w689043 1) (by simp) (by simp)
  exact ⟨w730136 (fun t => (w278090 t).1) (w292090 _ (v107074 1)),
    w730136 (fun t => (w278090 t).2) (w564652 _ (w689043 1))⟩

include hM in
theorem w513977 (d : w202324 a b) (B₁ : w882689 (X'.v163401 w383107)) (c) :
    w730013 B₁ (v718188 (b.comp (w121142 p w383107)) (d.w392085 (hat Φ))) c ≤
      p * ((p + 1) ^ 2 * w225675 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g -
        w225675 ((B₁.w740982 c).f 0) ^ 2) := by
  rw [w014519, show w225675 (d.w392085 (hat Φ)) = w225675 (hat Φ) from w305770 d.tow976979 _]
  nlinarith [w344551 Φ hM (d := d), w171536 Φ, w849625 hM Y]

variable {γ : w354910 (p := p)} (hγ : d.w891620 Y (B.w740982 γ))
include hX hK hγ in
theorem w169013 : v010282 (B.v163401 hN w383107) (d.w392085 (hat Φ)) := by
  intro δ
  have h₀ := w745285 Φ hN hX B hK δ
  simp only [w882689.w854781, w832055, w121323] at h₀ ⊢
  exact ⟨(w886167 Φ hγ (B.v670676 δ γ) 1).trans h₀.1, (w561229 Φ hγ (B.v670676 δ γ) 1).trans h₀.2⟩

theorem w988132 (δ) : ((B.v163401 hN w383107).w740982 δ).f 0 = (B.w740982 δ).f 1 := by
  rw [w882689.w854781, w832055]; rfl

include hγ in
theorem w377664 : γ.w617790 B.m = (p + 1) ^ 2 * w225675 (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * w087324 ((B.v163401 hN w383107).w740982 γ) ((B.v163401 hN w383107).w740982 γ.v365686) +
      2 * w225675 (((B.v163401 hN w383107).w740982 γ.v365686).f 0) ^ 2 := by
  have hf : w225675 (((B.v163401 hN w383107).w740982 γ).f 0) = w225675 (Y.f 0) := by
    rw [w988132, w211348 _ (v107074 1), hγ.1]
    exact w305770 d.tow976979 _
  have e : γ.w617790 B.m =
      2 * ∫ μ, (((p : ℝ) + 1) / 2 * γ.1 μ - 1 * γ.v365686.1 μ) ^ 2 ∂B.m := by
    rw [w354910.w617790, ← integral_const_mul]
    exact B.w835305 fun μ hμ => by rw [w417478 γ hμ]; ring
  have h := (B.v163401 hN w383107).w098403 ((p + 1) / 2) 1 γ γ.v365686
  rw [w882689.w049227] at h; rw [e, h]; simp only [w087324, w206583, hf]; ring

include hM hN hX hK hγ
theorem v896264 : Y.S ^ 2 = γ.w617790 B.m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have w974735 : Y.S ^ 2 ≤ γ.w617790 B.m := by
    rw [← B.w027139 hN γ]
    exact pow_le_pow_left₀ (w603083 _) (w327479 hM hγ) 2
  have h₁ := (w169013 Φ hN hX B hK hγ).w452053 hN γ
  have h₂ := w513977 Φ hM d (B.v163401 hN w383107) γ.v365686
  have h₃ := mul_le_mul_of_nonneg_left (w430226 Φ hγ) (by positivity : (0 : ℝ) ≤ p + 1)
  have h₄ := w377664 hN B hγ
  rw [w988132 hN B γ] at h₁
  have h₅ := le_of_mul_le_mul_left (h₁.trans h₂) hp
  exact le_antisymm w974735 (by linarith)

omit hγ in
theorem w429464 {l : ℝ≥0} (hl : w030636 p B.m l) (hγ : d.w891620 Y (B.w740982 (.const l))) :
    w225675 ((B.w740982 (w354910.const l).v365686).f 1) ^ 2 ≤
            w530770 (d.w392085 Φ.H₀) ((B.w740982 (w354910.const l).v365686).f 1) ∧
      w225675 ((B.w740982 (w354910.const l).v365686).f 1) ^ 2 =
        (p + 1) ^ 2 * w225675 (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hS := v896264 Φ hM hN hX B hK hγ
  have hx := w377664 hN B hγ
  have hI := w430226 Φ hγ
  rw [← w988132 hN B] at hI
  have hl' : w030636 p (B.v163401 hN w383107).m l := by rwa [w882689.w049227]
  have hcap := w513977 Φ hM d (B.v163401 hN w383107) (w354910.const l).v365686
  have e := ((w169013 Φ hN hX B hK hγ).w523586 hN hl'
    (E := (p + 1) * w225675 (Y.f 0) ^ 2 / 2 - Φ.g -
      w087324 ((B.v163401 hN w383107).w740982 (.const l)) ((B.v163401 hN w383107).w740982 (w354910.const l).v365686)) (by linarith)
    (hcap.trans_eq (by rw [hS, hx]; ring)))
  rw [w988132 hN B, w886167 Φ hγ (B.v670676 (w354910.const l).v365686 _) 0] at e
  rw [w988132 hN B] at hx
  exact ⟨e.1, by rw [hS, hx]; linear_combination (-(p : ℝ) - 1) * e.2⟩

end w357961.w080701.w699014
