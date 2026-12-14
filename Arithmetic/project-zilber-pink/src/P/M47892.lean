module
public import P.M98009
public import P.M34018
public import P.M19347
public import P.M99325

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w551565
open w357961 w357961.w080701 w903466 v767560 w357961.w080701.w714229

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (B : w052702 p M)

theorem w252113 {y : M.F} (hy : ∀ γ, w485894 p γ → v010796 B γ y) (σ : ℝ → OnePoint (ZMod p)) :
    w743117 (w387106 B σ) y := by
  intro q hq
  have w339905 := (v612185 B σ).w224517 q hq
  rcases hq with ⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩
  · have w254759 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
    obtain ⟨hV, hV'⟩ := w893107 B ha w254759
    refine w579243 w339905 ?_ ?_
    · change 0 ≤ w530770 y (V B a)
      rw [hV]
      exact w722039 (hy a ha _).1 (hy a ha _).1
    · change 0 ≤ w530770 y (V' B a)
      rw [hV']
      exact w722039 (hy a ha _).2 (hy a ha _).2
  · exact w579243 w339905 (hy b hb t).1 (hy b hb (v427928 t)).2

theorem w011861 {b : ℝ → ℝ≥0} (hb : w485894 p b) (v : OnePoint (ZMod p)) :
    v957874 B b v ∈ w615998 (w387106 B fun _ => v) :=
  (v612185 B _).v509008 (n' := hyp B b (v427928 v)) (Or.inr ⟨b, v, hb, fun _ _ => rfl, rfl⟩)

theorem w293333 {a : ℝ → ℝ≥0} (ha : w485894 p a) (σ : ℝ → OnePoint (ZMod p)) :
    V B a ∈ w615998 (w387106 B σ) :=
  (v612185 B σ).v509008 (n' := V' B a) (Or.inl ⟨a, ha, rfl⟩)

theorem w154686 {a b d c : ℝ → ℝ≥0} (ha : w485894 p a) (hb : w485894 p b) (hd : w485894 p d)
    (hc : w485894 p c) (ω β : ℝ≥0) {y : M.F} (hy : ∀ γ, w485894 p γ → v010796 B γ y) (v : OnePoint (ZMod p)) :
    (v957874 B (ω • a + d) v ⊞₂ V B (β • b + c)) ⊞₂ y =
      (ω • v957874 B a v ⊞₂ β • V B b) ⊞₂ ((v957874 B d v ⊞₂ V B c) ⊞₂ y) := by
  have hC := (v612185 B (fun _ => v)).w087394
  have h1 : v957874 B (ω • a + d) v = ω • v957874 B a v ⊞₂ v957874 B d v := by
    show B.F (ω • a + d) (w924615 v) = ω • B.F a (w924615 v) ⊞₂ B.F d (w924615 v)
    rw [B.w793539 (ha.smul ω) hd (w888454 v), B.w306921 ha ω (w888454 v)]
  have h2 : V B (β • b + c) = β • V B b ⊞₂ V B c := by
    rw [w396273 B (hb.smul β) hc, w849428 B hb β]
  have x1 : ω • v957874 B a v ∈ w615998 (w387106 B fun _ => v) := hC.smul ω _ (w011861 B ha v)
  have w838305 : v957874 B d v ∈ w615998 (w387106 B fun _ => v) := w011861 B hd v
  have w617143 : β • V B b ∈ w615998 (w387106 B fun _ => v) := hC.smul β _ (w293333 B hb _)
  have w020316 : V B c ∈ w615998 (w387106 B fun _ => v) := w293333 B hc _
  rw [h1, h2]
  have h4 : ω • v957874 B a v ⊞₂ v957874 B d v ⊞₂ (β • V B b ⊞₂ V B c) =
      ω • v957874 B a v ⊞₂ β • V B b ⊞₂ (v957874 B d v ⊞₂ V B c) := by
    rw [hC.v084743 x1 w838305 (hC.box _ w617143 _ w020316), ← hC.v084743 w838305 w617143 w020316, w661912 (v957874 B d v) (β • V B b),
      hC.v084743 w617143 w838305 w020316, ← hC.v084743 x1 w617143 (hC.box _ w838305 _ w020316)]
  rw [h4]
  exact w615998.v084743 (hC.box _ x1 _ w617143) (w615998.w403448 (hC.box _ w838305 _ w020316)) (w252113 B hy _)

theorem w286400 {γ d c : ℝ → ℝ≥0} (hγ : w485894 p γ) (hd : w485894 p d) (hc : w485894 p c)
    (w356450 : ∀ μ, γ μ * d μ = 0) (w615323 : ∀ μ, γ μ * c μ = 0) {y : M.F} (hy : ∀ γ, w485894 p γ → v010796 B γ y)
    (v : OnePoint (ZMod p)) : v010796 B γ ((v957874 B d v ⊞₂ V B c) ⊞₂ y) := by
  have w254759 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have w579870 : ∀ μ, d μ * γ μ = 0 := fun μ => by rw [mul_comm]; exact w356450 μ
  have hc0 : ∀ μ, c μ * γ μ = 0 := fun μ => by rw [mul_comm]; exact w615323 μ
  refine v010796.box (v010796.box (w437200 hd hγ w579870 v) ?_) (hy γ hγ)
  rw [(w893107 B hc w254759).1]
  exact v010796.box (w437200 hc hγ hc0 _) (w437200 hc hγ hc0 _)

theorem w689512 (N : Finset (OnePoint (ZMod p))) : w322081 N (fun _ => (0 : ℝ≥0)) = 0 :=
  le_antisymm ((w442408 N _).trans (by simp)) (by positivity)

end w883580.Cone.w551565
