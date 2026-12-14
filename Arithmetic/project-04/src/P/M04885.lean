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

theorem w989860 {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N} (d : w202324 a b) {x x' z : M.F}
    (h : w560912.w880964 (d.w392085 x) (d.w392085 x')) (hz : w560912.w746031 x x' z) (t : ℝ≥0) :
    d.w392085 (z ⊞₂ t • x) = d.w392085 z ⊞₂ t • d.w392085 x := by
  simp only [w202324.w392085]
  rw [w739792, w823820]
  rw [w823820, w659468, w659468, (w033369 d.tow976979 h hz).2.1]

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure w502244 (σ : w342987 K p) (l : ℝ≥0) (Φ : v996760 (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  w260769 : w030636 p σ.B.m l
  w283160 : σ.S.d.w392085 Φ.w283160 = σ.B.w499190 (w354910.const l).w359030 (w354910.const l).w929785 0
  w810407 : σ.S.d.w392085 u = σ.B.w499190 (w354910.const l).w929785 (w354910.const l).w359030 0
  fixed : ∀ g, σ.S.src.a.w392085 (w121142 p w383107 g) u = u
  w403448 : σ.X.w628572 0 u
def w757064 {σ : w342987 K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F := u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

set_option linter.unusedSectionVars false
namespace w502244
variable {σ : w342987 K p} {l : ℝ≥0} {Φ : v996760 (l • σ.X) 0} {u : σ.S.src.M.F} (h : w502244 σ l Φ u)
include h
theorem w169807 : w560912.w880964 (σ.S.d.w392085 Φ.w283160) (σ.S.d.w392085 u) := by
  rw [h.w283160, h.w810407]
  exact σ.B.w410230 _ _ 0
theorem w115561 : (l • σ.X).w628572 0 u := (w646004 σ.X 0).w305559 h.w403448 l
omit h in
theorem w196603 (Φ : v996760 (l • σ.X) 0) : (l • σ.X).w628572 0 Φ.w283160 :=
  (w646004 _ 0).w867545 (v996760.w743117.w006794 Φ Φ.w403448).1 ((w646004 _ 0).w426290 (w646004 _ 0).w190929 _)
theorem w009364 (g : w921064 p) : σ.S.src.a.w392085 (w121142 p w383107 g) (w757064 l u) = w757064 l u := by
  rw [w757064, w223838, w830403.w744018, h.fixed, w898615]
theorem w057888 : w560912.w880964 (σ.S.d.w392085 Φ.b) (σ.S.d.w392085 (w757064 l u)) := by
  have o : w560912.w880964 (σ.S.d.w392085 ((l • σ.X).f 0)) (σ.S.d.w392085 ((l • σ.X).h 0)) := (σ.w807959 l).w133764.w990904
  rw [← Φ.w350630, w757064, w989860 _ o (w196603 Φ), w989860 _ o.symm h.w115561.symm]
  exact (o.smul _).box h.w169807 (o.w305559 (w033369 _ o (w196603 Φ)).1 _)
    (o.w305559 (w033369 _ o h.w115561).1 _)
theorem w700661 : w560912.w880964 Φ.b (w757064 l u) := w350751 σ.S.d.tow976979 h.w057888
theorem w978795 (δ : w354910) : w560912.w746031 (σ.S.d.w392085 Φ.b) (σ.S.d.w392085 (w757064 l u)) ((σ.B.w740982 δ).f 1) := by
  have o := w646004 (σ.B.w740982 δ) 1
  have w133764 := (σ.w807959 l).w133764
  have kf : ∀ γ, (σ.B.w740982 δ).w628572 1 ((σ.B.w740982 γ).f 0) := fun γ =>
    (σ.B.v670676 γ δ).w381038 (w689043 1) (by simp) (v107074 0) (.inl (by simp))
  have w202795 : ∀ γ, (σ.B.w740982 δ).w628572 1 ((σ.B.w740982 γ).h 0) := fun γ => (σ.B.v670676 γ δ).w320653 _ zero_ne_one
  refine (w353390 h.w057888 o ?_ ?_).1
  · rw [← Φ.w350630, w989860 _ w133764.w990904 (w196603 Φ), h.w283160, ← w133764.1]
    exact o.w867545 (o.w867545 (kf _) (w202795 _)) (o.w426290 (kf _) _)
  · rw [w757064, w989860 _ w133764.w990904.symm h.w115561.symm, h.w810407, ← w133764.2]
    exact o.w867545 (o.w867545 (kf _) (w202795 _)) (o.w426290 (w202795 _) _)
theorem w512951 {G : v287062 σ.S.src.a} (hc : v874542 σ.X G) (hG : Φ.w743117 G 0) (hu : G.w628572 1 u) :
    w560912.w746031 Φ.b (w757064 l u) (G.f 1) ∧ w560912.w746031 Φ.b (w757064 l u) (G.h 1) := by
  have hc' : v874542 (l • σ.X) G := by simpa only [v287062.v660773] using hc.smul l 1
  have o := w646004 G 1
  exact w353390 h.w700661 o (Φ.w856752 hc' (hG 2 le_rfl) 0).1
    (o.w867545 hu (o.w426290 (hc'.w320653 G zero_ne_one) _))
theorem w425064 {z : σ.S.src.M.F} (hf : w530770 z ((l • σ.X).f 0) = 0) (hh : w530770 z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ w530770 z Φ.w283160) (h₂ : 0 ≤ w530770 z u) : w560912.w746031 Φ.b (w757064 l u) z ∧ 0 ≤ w530770 z (w757064 l u) := by
  have h₃ := w828581 z Φ.w283160 ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have h₄ := w828581 z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [Φ.w350630, w659468, hf, mul_zero, add_zero] at h₃
  rw [w659468, hh, mul_zero, add_zero] at h₄
  exact ⟨h.w700661.w943628 (add_nonneg (h₁.trans h₃) (h₂.trans h₄)), h₂.trans h₄⟩

theorem w618434 {T : w456370 K (w921064 p)} (E : Ext (σ.S.v163401 (w121142 p w383107)) T)
    {c : w202324 (σ.S.src.a.comp (w121142 p w383107)) T.src.a} (hc : w322504.w344565 c.tow976979 Φ.b (E.i.w392085 (w757064 l u)))
    (hd : ∀ x, w530770 (σ.S.d.w392085 x) (σ.S.d.w392085 Φ.b) ≤ w530770 x Φ.b →
      w560912.w746031 (σ.S.d.w392085 Φ.b) (σ.S.d.w392085 (w757064 l u)) (σ.S.d.w392085 x) → T.d.w392085 (c.w392085 x) = E.i'.w392085 (σ.S.d.w392085 x)) :
    T.d.w392085 (c.w392085 Φ.H₀ ⊞₂ E.i.w392085 (w757064 l u)) = E.i'.w392085 ((σ.B.w740982 (w354910.const l).v365686).f 1) := by
  obtain ⟨-, split, prod, -⟩ := σ.w135072 h.w260769 Φ
  have o := h.w057888
  have w117922 := h.w978795 (w354910.const l).v365686
  have w093005 : w560912.w746031 (σ.S.d.w392085 Φ.b) (σ.S.d.w392085 (w757064 l u)) (σ.S.d.w392085 Φ.H₀) :=
    split ▸ o.w867545 o.w472739 w117922
  have e₁ := hd _ prod.le w093005
  have e₂ : T.d.w392085 (E.i.w392085 (w757064 l u)) = E.i'.w392085 (σ.S.d.w392085 (w757064 l u)) := E.comm _
  have w555095 : w530770 (T.d.w392085 (c.w392085 Φ.H₀)) (T.d.w392085 (E.i.w392085 (w757064 l u))) = w530770 (c.w392085 Φ.H₀) (E.i.w392085 (w757064 l u)) := by
    rw [e₁, e₂, w024512.w392085, w024512.w392085, w314965, o.w860340 w093005, prod]
    exact ((hc.w224517.w860340 (hc.w990904 _)).trans (congrArg _ (hc.w360990 _))).symm
  refine (w739792 T.d.tow976979 w555095.le).trans ?_
  change T.d.w392085 _ ⊞₂ T.d.w392085 _ = _
  rw [e₁, e₂, w024512.w392085, w024512.w392085, ← w127528, split, w661912 (σ.S.d.w392085 Φ.b), o.w527326 w117922]
  rfl

theorem w214202 : ∃ (T : w456370 K (w921064 p)) (E : Ext (σ.S.v163401 (w121142 p w383107)) T) (Q : w960669 T.src.a),
    (∀ v ≠ 0, T.d.w392085 (Q.F v) = E.i'.w392085 ((σ.B.w740982 (w354910.const l).v365686).F (w166090 w383107 v))) ∧
    (p ^ 2 + 1) * w225675 (Q.F (e p 0)) ^ 2 ≤ w980156 (fun s => Q.F (w924615 s)) ^ 2 ∧
    (∀ G, v874542 σ.X G → Φ.w743117 G 0 → G.w628572 1 u → Q.w743117 ((G.v163401 w383107).w386463 E.i)) ∧
    ∀ z, w530770 z ((l • σ.X).f 0) = 0 → w530770 z ((l • σ.X).h 0) = 0 → 0 ≤ w530770 z Φ.H₀ → 0 ≤ w530770 z Φ.w283160 → 0 ≤ w530770 z u →
      0 ≤ w530770 (E.i.w392085 z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, w118672, hd⟩ :=
    w690321 (σ.S.v163401 (w121142 p w383107)) Φ.b (w757064 l u) h.w057888 Φ.w881367 h.w009364
  obtain ⟨Q, hQ, -, star, -, hG⟩ := Φ.w214202 σ.S.src.one (σ.w135072 h.w260769 Φ).1.le c hc fun g => by
    rw [← E.i.w861383, w696799.w936682, h.w009364]
  refine ⟨T, E, Q, fun v w573381 => ?_, star, fun G hc' hK hu => ?_, fun z hf hh h₀ h₁ h₂ => ?_⟩
  · obtain ⟨g, rfl⟩ := w484661 w573381
    rw [← Q.w062493 g _ (v107074 0), T.d.w861383, hQ, h.w618434 E hc hd, ← E.i'.w861383, w696799.w936682, w567197 _ g 0]
  · obtain ⟨G', w133764, w403448⟩ := hG G hK
    obtain ⟨kf, w202795⟩ := h.w512951 hc' hK hu
    have w160708 : c.w392085 ((G.v163401 w383107).f 0) = E.i.w392085 ((G.v163401 w383107).f 0) := w118672 _ (by rwa [w832055])
    have w766643 : c.w392085 ((G.v163401 w383107).h 0) = E.i.w392085 ((G.v163401 w383107).h 0) := w118672 _ (by rwa [w121323])
    rwa [w960669.w743117, w628572, w628572, w133764.1, w133764.2, w160708, w766643] at w403448
  · obtain ⟨w776711, h₃⟩ := h.w425064 hf hh h₁ h₂
    rw [hQ]
    refine le_trans (add_nonneg ?_ ?_) (w828581 _ _ _)
    · rw [← w118672 z w776711]
      exact h₀.trans (w501434 c.tow976979 _ _)
    · rwa [w024512.w392085, w024512.w392085, w314965]
end w502244

end w357961.w080701.w163986
