module

public import P.M82523
public import P.M45105

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w919496
namespace w904492
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

namespace w912438

def w157829 (x : w775528 Λ M) : EReal := -(x.v201174 : EReal)

theorem w012331 : w775528.v201174 (⊤ : w775528 Λ M) = 0 := w775528.w070763 (Λ := Λ) (M := M) ▸ w775528.w537502 ⊤
theorem w470578 : w775528.v201174 (⊥ : w775528 Λ M) = 0 := w775528.w985357 (Λ := Λ) (M := M) ▸ w775528.w537502 ⊥

omit [Infinite K] in
private theorem w077342 {x : w775528 Λ M} {c : EReal} : c ≤ w157829 x ↔ c ≤ 0 ∧ x.v201174 ≤ (-c).toENNReal := by
  rw [w157829, EReal.le_neg]
  refine ⟨fun h => ⟨EReal.neg_le_neg_iff.1 ?_, ?_⟩, fun h => ?_⟩
  · simpa using (EReal.coe_ennreal_nonneg _).trans h
  · simpa using EReal.toENNReal_le_toENNReal h
  · rw [← EReal.coe_toENNReal (x := -c) (by simpa using EReal.neg_le_neg_iff.2 h.1)]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h.2

theorem w362174 : w560912.w203559 (w157829 : w775528 Λ M → EReal) where
  bot := by simp [w157829, w470578]
  top := by simp [w157829, w012331]
  ne_top x := by simp [w157829]
  sup x y := by
    have neg : ∀ a b : ℝ≥0∞, -(a : EReal) + -(b : EReal) = -((a + b : ℝ≥0∞) : EReal) := fun a b => by
      rw [EReal.coe_ennreal_add, EReal.neg_add (by simp) (by simp), sub_eq_add_neg]
    rw [w157829, w157829, w157829, w157829, neg, neg, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact w775528.w315555 x y
  w873438 := by
    let := w919496.v424952 (L := w775528 Λ M)
    refine upperSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
    exact w077342.2 ⟨(w077342.1 (hx 0)).1, w775528.w930467 x y _ (tendsto_iff_dist_tendsto_zero.1 lim)
      fun i => (w077342.1 (hx i)).2⟩

theorem w882868 : w560912.w421156 (w157829 : w775528 Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [w157829, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [w560912.w767154]
  split_ifs <;> simp [w157829, w012331, w470578]

theorem w090872 (ξ : w628217 Λ M) : w560912.w316019 w157829 0 ξ = ξ.v593690 := by
  simp [w560912.w316019, w628217.v593690, w157829, sub_eq_add_neg]

theorem w148760 : LowerSemicontinuous (w628217.v593690 : w628217 Λ M → ℝ≥0∞) :=
  funext (w090872 (Λ := Λ) (M := M)) ▸ w882868.w456489 w362174

theorem w845715 {ξ : w628217 Λ M} (fin : (range ξ.step).Finite) (h : ξ.w106031) (a : ℝ) : (ξ.step a).v201174 ≠ ∞ := by
  obtain ⟨b, hb, e⟩ := w560912.w013470 fin a
  refine fun top => h (top_le_iff.1 (le_trans ?_ (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [← top, le_antisymm (ξ.anti hc.1 |>.trans e.le) (ξ.anti hc.2)]]
  simp [hb]

theorem w797788 {ξ : w628217 Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).v201174 ≠ ∞) :
    ξ.v593690 = ENNReal.ofReal (∫ a, (ξ.step a).v201174.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (w560912.w517048 fin (fun S => S.v201174.toReal) (by simp [w470578]) (by simp [w012331]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h _), w628217.v593690]

theorem w564615 {ξ : w628217 Λ M} (h : ξ.w106031) {ε : ℝ} (hε : 0 < ε) : ∃ y : w628217 Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).v201174 ≠ ∞) ∧ dist ξ y < ε ∧ y.v201174 ≤ ξ.v201174 := by
  obtain ⟨y, fin, -, w305471, le⟩ := w882868.w253504 w362174 ξ hε
  rw [w090872, w090872] at le
  exact ⟨y, fin, w845715 fin (ne_top_of_le_ne_top h le), w305471, ENNReal.toReal_mono h le⟩

theorem w048976 (ξ : w628217 Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : w628217 Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).v201174 ≠ ∞) ∧ dist ξ y < ε := by
  have dense := w560912.w564720 (𝒟 := {x : w775528 Λ M | x.v201174 ≠ ∞}) (by simp [w012331]) (by simp [w470578])
    (fun x hx y hy => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (le_self_add.trans (w775528.w315555 x y)))
    fun x δ hδ => by
      obtain ⟨f, 𝔟, h, w305471⟩ := x.2 _ (half_pos hδ)
      exact ⟨w775528.gen Λ f 𝔟 h, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (w775528.w107534 f 𝔟 h),
        ((w775528.w898529 x (w775528.gen Λ f 𝔟 h) _).2 w305471).trans_lt (half_lt_self hδ)⟩
  obtain ⟨y, hy, w305471⟩ := Metric.mem_closure_iff.1 (dense ξ) ε hε
  exact ⟨y, hy.1, hy.2, w305471⟩

end w912438
end w904492
end w357961
