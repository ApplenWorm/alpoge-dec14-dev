module
public import P.M25091
import P.M23618

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w163986
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open v287062 w830403

theorem w989860 {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N} (d : w202324 a b)
    {x x' z : M.F} (h : w560912.w880964 (d.w392085 x) (d.w392085 x')) (hz : w560912.w746031 x x' z) (t : ℝ≥0) :
    d.w392085 (z ⊞₂ t • x) = d.w392085 z ⊞₂ t • d.w392085 x := by
  have hk := w033369 d.tow976979 h hz
  have hle : w530770 (d.w392085 z) (d.w392085 (t • x)) ≤ w530770 z (t • x) := by
    rw [w202324.w392085, w202324.w392085, w823820, w659468, w659468, hk.2.1]
  rw [w202324.w392085, w739792 d.tow976979 hle, w823820]
  rfl

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure w502244 (σ : w342987 K p) (l : ℝ≥0) (Φ : v996760 (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  w260769 : w030636 p σ.B.m l
  w283160 : σ.S.d.w392085 Φ.w283160 = σ.B.w499190 (w354910.const l).w359030 (w354910.const l).w929785 0
  w810407 : σ.S.d.w392085 u = σ.B.w499190 (w354910.const l).w929785 (w354910.const l).w359030 0
  fixed : ∀ g, σ.S.src.a.w392085 (w121142 p w383107 g) u = u
  w403448 : σ.X.w628572 0 u
def w757064 {σ : w342987 K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F :=
  u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

namespace w502244
variable {σ : w342987 K p} {l : ℝ≥0} {Φ : v996760 (l • σ.X) 0} {u : σ.S.src.M.F} (h : w502244 σ l Φ u)
include h
theorem w169807 : w560912.w880964 (σ.S.d.w392085 Φ.w283160) (σ.S.d.w392085 u) := by
  rw [h.w283160, h.w810407]
  exact σ.B.w410230 _ _ 0

theorem w115561 : (l • σ.X).w628572 0 u :=
  (w646004 σ.X 0).w305559 h.w403448 l

omit h in
theorem w196603 (Φ : v996760 (l • σ.X) 0) : (l • σ.X).w628572 0 Φ.w283160 := by
  have ho := w646004 (l • σ.X) 0
  exact ho.w867545 (v996760.w743117.w006794 Φ Φ.w403448).1 (ho.w426290 ho.w190929 _)

omit h in
private theorem w224525 {z : σ.S.src.M.F} (hz : (l • σ.X).w628572 0 z) :
    (l • σ.X').w628572 0 (σ.S.d.w392085 z) := by
  have hc := σ.w133764.smul l
  show w560912.w746031 ((l • σ.X').f 0) ((l • σ.X').h 0) (σ.S.d.w392085 z)
  rw [hc.1, hc.2]
  exact (w033369 σ.S.d.tow976979 hc.w990904 hz).1

private theorem v770421 :
    σ.S.d.w392085 Φ.b = σ.S.d.w392085 Φ.w283160 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').f 0 ∧
    σ.S.d.w392085 (w757064 l u) = σ.S.d.w392085 u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').h 0 := by
  have hc := σ.w133764.smul l
  have hb := (v996760.w743117.w006794 Φ Φ.w403448).1
  have ho := w646004 (l • σ.X') 0
  rw [v996760.w283160, w757064, w989860 σ.S.d hc.w990904.symm hb.symm, ← hc.2,
    w989860 σ.S.d hc.w990904.symm h.w115561.symm, ← hc.2,
    (ho.symm.smul _).w527326 (ho.w305559 (w224525 hb) _).symm]
  exact ⟨rfl, rfl⟩

theorem w009364 (g : w921064 p) : σ.S.src.a.w392085 (w121142 p w383107 g) (w757064 l u) = w757064 l u := by
  rw [w757064, w830403.w223838, w830403.w744018, h.fixed, w830403.w898615]

theorem w057888 : w560912.w880964 (σ.S.d.w392085 Φ.b) (σ.S.d.w392085 (w757064 l u)) := by
  have ho := w646004 (l • σ.X') 0
  rw [h.v770421.1, h.v770421.2]
  exact (ho.smul _).box h.w169807 (ho.w305559 (w224525 (w196603 Φ)) _)
    (ho.w305559 (w224525 h.w115561) _)

theorem w700661 : w560912.w880964 Φ.b (w757064 l u) := w350751 σ.S.d.tow976979 h.w057888

theorem w978795 (δ : w354910) :
    w560912.w746031 (σ.S.d.w392085 Φ.b) (σ.S.d.w392085 (w757064 l u)) ((σ.B.w740982 δ).f 1) := by
  have hP := w646004 (σ.B.w740982 δ) 1
  have kf : ∀ γ, (σ.B.w740982 δ).w628572 1 ((σ.B.w740982 γ).f 0) := fun γ =>
    (σ.B.v670676 γ δ).w381038 (w689043 1) (by simp) (v107074 0) (.inl (by simp))
  have w202795 : ∀ γ, (σ.B.w740982 δ).w628572 1 ((σ.B.w740982 γ).h 0) := fun γ =>
    (σ.B.v670676 γ δ).w320653 _ (by norm_num)
  have el := σ.B.w721083 l
  have kl : (σ.B.w740982 δ).w628572 1 (σ.S.d.w392085 Φ.w283160) :=
    ((σ.w135072 h.w260769 Φ).2.2.2.2 δ 1 le_rfl).1
  have k₁ : (σ.B.w740982 δ).w628572 1 (σ.S.d.w392085 Φ.b) := by
    rw [h.v770421.1, ← el.1]
    exact hP.w867545 kl (hP.w426290 (kf (w354910.const l)) _)
  have k₂ : (σ.B.w740982 δ).w628572 1 (σ.S.d.w392085 (w757064 l u)) := by
    rw [h.v770421.2, ← el.2, h.w810407, w882689.w499190]
    exact hP.w867545 (hP.w867545 (kf (w354910.const l).w929785) (w202795 (w354910.const l).w359030))
      (hP.w426290 (w202795 (w354910.const l)) _)
  exact (w353390 h.w057888 hP k₁ k₂).1

theorem w512951 {G : v287062 σ.S.src.a} (hc : v874542 σ.X G) (hG : Φ.w743117 G 0)
    (hu : G.w628572 1 u) :
    w560912.w746031 Φ.b (w757064 l u) (G.f 1) ∧ w560912.w746031 Φ.b (w757064 l u) (G.h 1) := by
  have ho := w646004 G 1
  have w091031 : G.w628572 1 Φ.b := by
    simpa using ((v996760.w743117.w006794 Φ hG).2 (e p 0) (w864331 p 0) (w689043 0) (by simp)).1
  have w292208 : G.w628572 1 (w757064 l u) :=
    ho.w867545 hu (ho.w426290 (ho.w426290 (hc.w320653 G zero_ne_one) l) _)
  exact w353390 h.w700661 ho w091031 w292208

theorem w425064 {z : σ.S.src.M.F} (hf : w530770 z ((l • σ.X).f 0) = 0)
    (hh : w530770 z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ w530770 z Φ.w283160) (h₂ : 0 ≤ w530770 z u) : w560912.w746031 Φ.b (w757064 l u) z ∧ 0 ≤ w530770 z (w757064 l u) := by
  have ho := w646004 (l • σ.X) 0
  have e := (ho.symm.smul (((p : ℝ≥0) + 1) / 2)).w527326
    (ho.w305559 (v996760.w743117.w006794 Φ Φ.w403448).1 _).symm
  have i₁ := w828581 z Φ.w283160 ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have i₂ := w828581 z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [v996760.w283160] at h₁ i₁
  rw [e, w659468, hf] at i₁
  rw [w659468, hh, ← w757064] at i₂
  exact ⟨h.w700661.w943628 (by linarith), by linarith⟩

theorem w618434 {T : w456370 K (w921064 p)} (E : Ext (σ.S.v163401 (w121142 p w383107)) T)
    {c : w202324 (σ.S.src.a.comp (w121142 p w383107)) T.src.a}
    (hc : w322504.w344565 c.tow976979 Φ.b (E.i.w392085 (w757064 l u)))
    (hd : ∀ x, w530770 (σ.S.d.w392085 x) (σ.S.d.w392085 Φ.b) ≤ w530770 x Φ.b →
      w560912.w746031 (σ.S.d.w392085 Φ.b) (σ.S.d.w392085 (w757064 l u)) (σ.S.d.w392085 x) →
        T.d.w392085 (c.w392085 x) = E.i'.w392085 (σ.S.d.w392085 x)) :
    T.d.w392085 (c.w392085 Φ.H₀ ⊞₂ E.i.w392085 (w757064 l u)) = E.i'.w392085 ((σ.B.w740982 (w354910.const l).v365686).f 1) := by
  obtain ⟨-, hH, hip, -, -⟩ := σ.w135072 h.w260769 Φ
  have ho := h.w057888
  have w730600 := h.w978795 (w354910.const l).v365686
  have w093005 := ho.w867545 ho.w472739 w730600
  rw [← hH] at w093005
  have e₁ := hd Φ.H₀ hip.le w093005
  have e₂ : T.d.w392085 (E.i.w392085 (w757064 l u)) = E.i'.w392085 (σ.S.d.w392085 (w757064 l u)) := E.comm _
  have a₁ := hc.w224517.w860340 (hc.w990904 Φ.H₀)
  rw [hc.w360990] at a₁
  have hle : w530770 (T.d.w392085 (c.w392085 Φ.H₀)) (T.d.w392085 (E.i.w392085 (w757064 l u))) ≤
      w530770 (c.w392085 Φ.H₀) (E.i.w392085 (w757064 l u)) := by
    rw [e₁, e₂, w024512.w392085, w024512.w392085, w314965, ho.w860340 w093005, hip]
    exact a₁.ge
  refine (w739792 T.d.tow976979 hle).trans ?_
  show T.d.w392085 _ ⊞₂ T.d.w392085 _ = _
  rw [e₁, e₂, w024512.w392085, w024512.w392085, w024512.w392085, ← w127528, hH, w661912 (σ.S.d.w392085 Φ.b),
    ho.w527326 w730600]

theorem w214202 :
    ∃ (T : w456370 K (w921064 p)) (E : Ext (σ.S.v163401 (w121142 p w383107)) T) (Q : w960669 T.src.a),
    (∀ v ≠ 0, T.d.w392085 (Q.F v) = E.i'.w392085 ((σ.B.w740982 (w354910.const l).v365686).F (w166090 w383107 v))) ∧
    (p ^ 2 + 1) * w225675 (Q.F (e p 0)) ^ 2 ≤ w980156 (fun s => Q.F (w924615 s)) ^ 2 ∧
    (∀ G, v874542 σ.X G → Φ.w743117 G 0 → G.w628572 1 u → Q.w743117 ((G.v163401 w383107).w386463 E.i)) ∧
    ∀ z, w530770 z ((l • σ.X).f 0) = 0 → w530770 z ((l • σ.X).h 0) = 0 → 0 ≤ w530770 z Φ.H₀ → 0 ≤ w530770 z Φ.w283160 →
      0 ≤ w530770 z u → 0 ≤ w530770 (E.i.w392085 z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, hci, hd⟩ :=
    w690321 (σ.S.v163401 (w121142 p w383107)) Φ.b (w757064 l u) h.w057888 Φ.w881367 h.w009364
  obtain ⟨Q, hQ, -, w254445, -, w847363⟩ := v996760.w214202 Φ σ.S.src.one (σ.w135072 h.w260769 Φ).1.le
    c hc fun g => (E.i.w861383 g _).symm.trans (congrArg E.i.w392085 (h.w009364 g))
  have h0 : T.d.w392085 (Q.F (e p 0)) = E.i'.w392085 ((σ.B.w740982 (w354910.const l).v365686).f 1) := by
    rw [hQ]
    exact h.w618434 E hc hd
  refine ⟨T, E, Q, fun v w573381 => ?_, w254445, fun G w344235 hG hu => ?_, fun z hf hh hH hbl hu => ?_⟩
  · obtain ⟨g, rfl⟩ := w830403.w484661 w573381
    rw [← Q.w062493 g _ (v107074 0), w202324.w861383, h0, ← w024512.w861383]
    congr 1
    exact w830403.w567197 _ g 0
  · obtain ⟨G', w120650, w180066⟩ := w847363 G hG
    obtain ⟨k₁, k₂⟩ := h.w512951 w344235 hG hu
    rw [w960669.w743117, w628572, w628572, w120650.1, w120650.2,
      hci ((G.v163401 w383107).f 0) (by rw [v287062.w832055]; simpa using k₁),
      hci ((G.v163401 w383107).h 0) (by rw [v287062.w121323]; simpa using k₂)] at w180066
    exact w180066
  · obtain ⟨w776711, nz⟩ := h.w425064 hf hh hbl hu
    rw [hQ, ← hci z w776711]
    have i₁ := w828581 (c.w392085 z) (c.w392085 Φ.H₀) (E.i.w392085 (w757064 l u))
    have i₂ : w530770 z Φ.H₀ ≤ w530770 (c.w392085 z) (c.w392085 Φ.H₀) := w501434 c.tow976979 z Φ.H₀
    have i₃ : w530770 (c.w392085 z) (E.i.w392085 (w757064 l u)) = w530770 z (w757064 l u) := by
      rw [hci z w776711]
      exact w314965 _ _ _ _
    linarith

end w502244

end w357961.w080701.w163986
