module

public import P.M09897
public import P.M48901
import P.M52636
import P.M52497

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {a₂ : w696799 (w921064 p) N}
open v287062 w830403
namespace v996760
variable {X G : v287062 a} (Φ : v996760 X 0)
theorem w380386 : w225675 Φ.H₀ ^ 2 = X.v384309 := by
  have h := Φ.norm
  rw [abs_nonpos_iff, sub_eq_zero] at h
  rw [h, v384309]

private theorem w743117.w259617 (h : Φ.w743117 G 0) {i : ℕ} (hi : i ≤ 2) : G.w628572 i Φ.H₀ :=
  w869068 (h i hi)

private theorem w259617 {i : ℕ} (hi : i ≤ 2) : X.w628572 i Φ.H₀ :=
  w869068 (Φ.w403448 i hi)

theorem w743117.w006794 (h : Φ.w743117 G 0) :
    G.w628572 0 Φ.b ∧ ∀ v ψ, w736061 p ψ → ψ v ≠ 0 →
      w560912.w746031 (G.F (w166090 w383107 v)) (G.H (w946462 w383107 ψ)) Φ.b ∧
      w530770 Φ.b (G.F (w166090 w383107 v)) = 0 ∧ w530770 Φ.b (G.H (w946462 w383107 ψ)) = 0 :=
  ⟨w651671 Φ (w743117.w259617 Φ h (by norm_num)), fun _ _ hψ w573381 =>
    ⟨w404898 Φ (w743117.w259617 Φ h le_rfl) hψ w573381, w240968 Φ (w743117.w259617 Φ h le_rfl) hψ w573381⟩⟩

theorem w965404 (h : w316019 (G.f 2) (G.h 2) Φ.H₀ ≤ 0) {v ψ} (hψ : w736061 p ψ) (h0 : ψ (e p 0) = 0)
    (w573381 : ψ v ≠ 0) :
    w560912.w746031 (G.F (w166090 w383107 v)) (G.H (w946462 w383107 ψ)) Φ.H₀ ∧ w530770 Φ.H₀ (G.H (w946462 w383107 ψ)) = 0 :=
  w101820 Φ (w869068 h) (v107074 0) hψ h0 w573381

theorem w856752 {ε : ℝ} (Φ : v996760 X ε) (hc : v874542 X G) (h : w316019 (G.f 2) (G.h 2) Φ.H₀ ≤ 0)
    (i : ℕ) :
    G.w628572 (i + 1) Φ.b ∧ G.w628572 (i + 1) Φ.w283160 := by
  have hb : G.w628572 (i + 1) Φ.b := w481646 Φ (w869068 (G := G) (i := 2) h) i
  have hl : G.w628572 (i + 1) (X.h 0) := hc.w320653 G (i := i + 1) (j := 0) (by omega)
  refine ⟨hb, ?_⟩
  rw [v996760.w283160]
  exact (w646004 G (i + 1)).w867545 hb ((w646004 G (i + 1)).w426290 hl _)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem w865014 {z : M.F} (h₀ : X.w628572 0 z) (h₁ : X.w628572 1 z) :
    w560912.w746031 X.V X.V' z ∧ w530770 z X.V = w530770 z (X.f 0) + w530770 z (X.f 1) := by
  have o₁ : w560912.w880964 (X.f 1) (X.h 1) := w646004 X 1
  have k₀ : X.w628572 1 (X.f 0) := w138009 X (i := 1) (j := 0) (by norm_num)
  have k₀' : X.w628572 1 (X.h 0) := X.w863753.w320653 X (i := 1) (j := 0) (by norm_num)
  have e := o₁.w388871 k₀ h₁ 1
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [v287062.V, v287062.V']
  exact ⟨o₁.w271414 (w646004 X 0) k₀ k₀' h₁ h₀, e⟩

private theorem w886144 : w530770 Φ.H₀ (X.f 0) + w530770 Φ.H₀ (X.f 1) = (p + 1) * w225675 (X.f 0) ^ 2 := by
  have h := Φ.w070766
  rw [abs_nonpos_iff, sub_eq_zero] at h
  exact h

theorem w264957 : w560912.w746031 X.V X.V' Φ.H₀ ∧ w530770 Φ.H₀ X.V = (p + 1) * w225675 (X.f 0) ^ 2 := by
  obtain ⟨k, e⟩ := w865014 (w259617 Φ (by norm_num)) (w259617 Φ (by norm_num))
  exact ⟨k, e.trans (w886144 Φ)⟩

theorem w415212 : w530770 Φ.H₀ (X.f 1) = (p + 1) * w225675 (X.f 0) ^ 2 / 2 - Φ.g := by
  have := w886144 Φ
  rw [g]
  linarith

theorem w152958 : w530770 Φ.b (X.f 0) = (p + 1) * w225675 (X.f 0) ^ 2 / 2 + Φ.g := by
  rw [w369939 Φ (w259617 Φ (by norm_num)), g]
  ring

private theorem w634014 : X.w628572 0 Φ.b := w651671 Φ (w259617 Φ (by norm_num))

private theorem w267829 : w530770 Φ.b (X.h 0) = -((p + 1) * w225675 (X.f 0) ^ 2 / 2 + Φ.g) := by
  rw [(w646004 X 0).w860340 (w634014 Φ), w152958]

theorem w350630 : Φ.w283160 ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.f 0 = Φ.b :=
  ((w646004 X 0).symm.smul _).w527326 ((w646004 X 0).symm.w305559 (w634014 Φ).symm _)

theorem w679209 :
    w225675 Φ.b ^ 2 = (p + 1) ^ 2 * w225675 (X.f 0) ^ 2 / 4 + (p + 1) * Φ.g + w225675 Φ.w283160 ^ 2 := by
  rw [w283160, w909958, w889675, w659468, w267829, (w646004 X 0).w362796]
  push_cast
  ring

theorem w215006 : w530770 Φ.sig Φ.w283160 = w225675 Φ.w283160 ^ 2 := by
  set T : ℝ≥0 := ((p : ℝ≥0) + 1) / 2
  have o := w646004 X 0
  have w450000 : X.w628572 0 Φ.H₀ := w259617 Φ (by norm_num)
  have w254759 : X.w628572 1 (X.h 0) := X.w863753.w320653 X (i := 1) (j := 0) (by norm_num)
  have w091031 := w865014 (w634014 Φ) (w481646 Φ (w259617 Φ le_rfl) 0)
  have w202795 := w865014 o.w190929 w254759
  have w076561 : X.w628572 0 Φ.sig := o.w867545 w450000 (o.w426290
    (o.w867545 o.w190929 (X.w863753.w320653 X (i := 0) (j := 1) (by norm_num))) T)
  have A : w530770 Φ.sig Φ.w283160 = _ := o.symm.w388871 (w634014 Φ).symm w076561.symm T
  have B : w530770 Φ.b Φ.sig = _ := X.w816516.symm.w388871 (w264957 Φ).1.symm w091031.1.symm T
  have C : w530770 (X.h 0) Φ.sig = _ := X.w816516.symm.w388871 (w264957 Φ).1.symm w202795.1.symm T
  have D := (w646004 X 1).w860340 w254759
  have E := o.w860340 o.w190929
  rw [X.w332361] at D
  rw [w206583, o.w362796] at E
  have hg : w530770 Φ.H₀ (X.f 0) = Φ.g + (p + 1) * w225675 (X.f 0) ^ 2 / 2 := by unfold v996760.g; ring
  rw [A, w044525 Φ.sig, B, w044525 Φ.sig, C, w044525 Φ.b, w897099 Φ (v107074 0),
    X.w816516.w860340 w091031.1, w091031.2, X.w816516.w860340 w202795.1, w202795.2, w044525 (X.h 0), o.w860340 w450000,
    (w652624 Φ (w259617 Φ le_rfl) 0).1,
    w152958 Φ, hg, w679209 Φ]
  simp only [T]
  push_cast
  linear_combination -((↑p + 1) ^ 2 / 4) * E - (↑p + 1) ^ 2 / 4 * D

variable [IsAlgClosed K] (hM : M.v296260 = 1)
include hM
theorem w661347 : w225675 Φ.sig ^ 2 = X.S ^ 2 := by
  have e := (w264957 Φ).2
  rw [v996760.sig, w909958, w889675, w659468, X.w816516.w860340 (w264957 Φ).1, e, w380386,
    v287062.w849625 hM X, X.w816516.w362796]
  have hV : w225675 X.V ^ 2 = 2 * w225675 (X.f 0) ^ 2 := by
    rw [v287062.V, w909958, X.w365569, X.w211348 (v107074 1)]
    ring
  push_cast
  nlinarith [hV]

section w265480
variable {a' : w696799 (w921064 p) N} {c : w202324 (a.comp (w121142 p w383107)) a'} {b' : N.F}
  (hc : w322504.w344565 c.tow976979 Φ.b b')
include hc
private theorem w153709 :
    (p ^ 2 + 1) * w225675 (v921748 Φ c b' (e p 0)) ^ 2 + p * (X.S ^ 2 - 2 * w225675 Φ.w283160 ^ 2) ≤
    w980156 (fun s => v921748 Φ c b' (w924615 s)) ^ 2 := by
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have pl := Φ.w284285
  have w501155 := w416996 Φ hc hM (w259617 Φ (by norm_num)) t
  have key : ((p : ℝ) + 1) ^ 2 * ((t : ℝ) ^ 2 * w225675 (X.f 0) ^ 2 - 2 * t * w530770 Φ.b (X.f 0)) =
      p ^ 2 * w225675 (X.f 0) ^ 2 - 2 * p * (p + 1) * w530770 Φ.b (X.f 0) := by
    have : (p : ℝ) + 1 ≠ 0 := by positivity
    simp only [t]
    push_cast
    field_simp
  rw [w507669 Φ hc (v107074 0), w380386, w849625 hM X, w679209 Φ]
  rw [w849625 hM X, add_zero] at pl
  rw [w679209 Φ] at w501155
  rw [w152958 Φ] at key w501155
  linear_combination pl + w501155 + key

private theorem w317805 (hb' : ∀ g, a'.w392085 g b' = b') :
    X.S ^ 2 / 2 ≤ w225675 Φ.w283160 ^ 2 + w530770 (v921748 Φ c b' (e p 0)) (v921748 Φ c b' (e p 1)) := by
  have st := w153709 Φ hM hc
  have up := w097808 ((w794493 c.tow976979).trans hM) (fun s => v921748 Φ c b' (w924615 s))
    (n := w225675 (v921748 Φ c b' (e p 0)) ^ 2) (t := w530770 (v921748 Φ c b' (e p 0)) (v921748 Φ c b' (e p 1)))
    (fun s => by rw [w507669 Φ hc (w888454 s), w507669 Φ hc (v107074 0)])
    (fun s s' h => w067117 Φ hb' h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith

end w265480
theorem w422062 : X.S ^ 2 / 2 ≤ w225675 Φ.w283160 ^ 2 := by
  obtain ⟨O', c, b', hc, hb'⟩ :=
    w630060 (⟨M, a.comp (w121142 p w383107), hM⟩ : v011500 K (w921064 p)) Φ.b fun g => Φ.w881367 g
  have h₁ := w317805 Φ hM hc hb'
  have h₂ := w695864 Φ hc hb'
  linarith

theorem w214202 (hb : w225675 Φ.w283160 ^ 2 ≤ X.S ^ 2 / 2) {a' : w696799 (w921064 p) N}
    (c : w202324 (a.comp (w121142 p w383107)) a')
    {b' : N.F} (hc : w322504.w344565 c.tow976979 Φ.b b') (hb' : ∀ g, a'.w392085 g b' = b') :
    ∃ Q : w960669 a', (∀ v, Q.F v = c.w392085 (Φ.H v) ⊞₂ b') ∧ Q.w518530 ∧
      (p ^ 2 + 1) * w225675 (Q.F (e p 0)) ^ 2 ≤ w980156 (fun s => Q.F (w924615 s)) ^ 2 ∧
      dist (Q.F (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.w392085 (X.f 1)) ^ 2 = X.S ^ 2 / 2 ∧
      ∀ G : v287062 a, Φ.w743117 G 0 →
        ∃ G' : v287062 a', c.w891620 (G.v163401 w383107) G' ∧ Q.w743117 G' := by
  have hbl : w225675 Φ.w283160 ^ 2 = X.S ^ 2 / 2 := le_antisymm hb (w422062 Φ hM)
  have w254759 : w530770 (v921748 Φ c b' (e p 0)) (v921748 Φ c b' (e p 1)) = 0 :=
    le_antisymm (w695864 Φ hc hb') (by linarith [w317805 Φ hM hc hb'])
  have star := w153709 Φ hM hc
  rw [hbl, show X.S ^ 2 - 2 * (X.S ^ 2 / 2) = 0 by ring, mul_zero, add_zero] at star
  have hn : ∀ s, w225675 (v921748 Φ c b' (w924615 s)) ^ 2 = w225675 (v921748 Φ c b' (e p 0)) ^ 2 := fun s => by
    rw [w507669 Φ hc (w888454 s), w507669 Φ hc (v107074 0)]
  have flat := w687075 (fun s => v921748 Φ c b' (w924615 s)) hn
    (fun s s' h => (w067117 Φ hb' h).trans w254759) star (a := OnePoint.infty)
    (b := ((1 : ZMod p) : OnePoint (ZMod p))) (s := ((0 : ZMod p) : OnePoint (ZMod p)))
    (OnePoint.infty_ne_coe _) (OnePoint.infty_ne_coe _) (by simp)
  simp only [w924615, one_smul, zero_smul, add_zero] at flat
  let Q : w960669 a' :=
    { F := v921748 Φ c b'
      w062493 := fun g d hd => w565966 Φ hb' g hd
      w306921 := fun r d hr => by simp only [v921748, Φ.w524043 r d hr]
      mean := w763420 Φ hc
      w365569 := w254759
      w357752 := by rw [w661912, flat, w661912] }
  refine ⟨Q, fun v => rfl, fun ξ hξ => w425349 Φ hc hb' hξ, star, ?_, ?_⟩
  · have w456038 : X.w628572 1 Φ.b := w481646 Φ (w259617 Φ le_rfl) 0
    have e1 := (w167338 Φ hc (w646004 X 1) w456038 (w259617 Φ (i := 1) (by norm_num))).2
    have w747348 : w530770 Φ.b (X.f 1) = 0 := (w652624 Φ (w259617 Φ le_rfl) 0).1
    change dist (v921748 Φ c b' (e p 0)) ((((p : ℝ≥0) + 1) / 2) • c.tow976979.w392085 (X.f 1)) ^ 2 = _
    rw [v758105, w889675, w659468, w305770, X.w211348 (v107074 1), e1, w747348, w415212,
      w507669 Φ hc (v107074 0), w380386, w849625 hM X, w679209 Φ, hbl]
    push_cast
    ring
  · intro G hG
    have ho : w560912.w880964 ((G.v163401 w383107).f 0) ((G.v163401 w383107).h 0) := w646004 _ 0
    have w777486 : (G.v163401 w383107).w628572 0 Φ.b := by
      simpa [v287062.w628572] using
        ((w743117.w006794 Φ hG).2 (e p 0) (w864331 p 0) (w689043 0) (by simp)).1
    have hH : ∀ i ≤ 1, (G.v163401 w383107).w628572 0 (Φ.H (e p i)) := fun i hi => by
      interval_cases i
      · simpa [v287062.w628572] using w743117.w259617 Φ hG (i := 1) (by norm_num)
      · simpa [v287062.w628572] using (w101820 Φ (w743117.w259617 Φ hG le_rfl) (v107074 1)
          (w689043 0) (v := e p 0) (by simp) (by simp)).1
    obtain ⟨o, -, -⟩ := w871867 hc ho w777486
    exact ⟨_, w753386 c o, (w167338 Φ hc ho w777486 (hH 0 (by norm_num))).1,
      (w167338 Φ hc ho w777486 (hH 1 le_rfl)).1⟩
end v996760
theorem w890814 [IsAlgClosed K] (hM : M.v296260 = 1) {X P : v287062 a} (hc : v874542 X P) {x : ℝ}
    (hx : x ≤ X.S ^ 2) (hs : (p ^ 2 + 1) * w225675 (P.f 0) ^ 2 ≤ P.v384309)
    (hd : dist (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0) ^ 2 ≤ x / 2) : w970258 X P := by
  classical
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have w803705 : w225675 (P.w803705 OnePoint.infty) ^ 2 = w225675 (P.f 0) ^ 2 / 2 := by
    rw [← w206583, P.w863753.w320822, ite_eq_left rfl, w087324, w206583]
  have w368210 : P.w775541 := by
    apply w612150 hM
    rw [w803705]
    rw [w849625 hM P] at hs
    nlinarith
  refine ⟨hc, w368210, le_antisymm (w702726 hM X w368210) ?_⟩
  have g2 := w621962 hc
  have w396367 := v758105 (P.f 0) ((((p : ℝ≥0) + 1) / 2) • X.f 0)
  rw [w889675, w659468, w044525] at w396367
  rw [w087324] at g2
  push_cast at w396367
  have w586492 : 0 ≤ w938749 X P := dist_nonneg
  have s0 : 0 ≤ X.S := w603083 _
  nlinarith

end w357961.w080701
