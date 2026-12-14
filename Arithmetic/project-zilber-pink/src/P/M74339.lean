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

theorem w012331 : w775528.v201174 (⊤ : w775528 Λ M) = 0 := by
  simpa [w775528.w070763] using w775528.w537502 (Λ := Λ) (⊤ : M.Sub Unit)
theorem w470578 : w775528.v201174 (⊥ : w775528 Λ M) = 0 := by
  simpa [w775528.w985357] using w775528.w537502 (Λ := Λ) (⊥ : M.Sub Unit)

theorem w362174 : w560912.w203559 (w157829 : w775528 Λ M → EReal) := by
  refine ⟨by simp [w157829, w470578], by simp [w157829, w012331], fun x => by simp [w157829],
    fun x y => ?_, ?_⟩
  · simp only [w157829]
    rcases eq_or_ne x.v201174 ∞ with hx | hx
    · simp [hx]
    rcases eq_or_ne y.v201174 ∞ with hy | hy
    · simp [hy]
    have w942729 := w775528.w315555 x y
    have fin := ENNReal.add_ne_top.2 ⟨hx, hy⟩
    have hs : (x ⊔ y).v201174 ≠ ∞ := ne_top_of_le_ne_top fin (le_self_add.trans w942729)
    have hi : (x ⊓ y).v201174 ≠ ∞ := ne_top_of_le_ne_top fin (le_add_self.trans w942729)
    have r := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hs, hi⟩) fin).2 w942729
    rw [ENNReal.toReal_add hs hi, ENNReal.toReal_add hx hy] at r
    rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_ennreal_toReal hy, ← EReal.coe_ennreal_toReal hs,
      ← EReal.coe_ennreal_toReal hi]
    exact_mod_cast (by linarith :
      -(x.v201174.toReal) + -(y.v201174.toReal) ≤ -((x ⊔ y).v201174.toReal) + -((x ⊓ y).v201174.toReal))
  · let _ := w919496.v424952 (L := w775528 Λ M)
    have w241212 : LowerSemicontinuous (w775528.v201174 : w775528 Λ M → ℝ≥0∞) := fun x c hc => by
      by_contra w713276
      obtain ⟨u, hu, hle⟩ := frequently_iff_seq_forall.1 (not_eventually.1 w713276)
      exact (not_le.2 hc)
        (w775528.w930467 u x c (tendsto_iff_dist_tendsto_zero.1 hu) fun i => not_lt.1 (hle i))
    exact (continuous_neg.comp continuous_coe_ennreal_ereal).comp_lowerSemicontinuous_antitone w241212
      fun a b h => EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

theorem w882868 : w560912.w421156 (w157829 : w775528 Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [w157829, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [w560912.w767154]
  split_ifs <;> simp [w157829, w012331, w470578]

theorem w090872 (ξ : w628217 Λ M) : w560912.w316019 w157829 0 ξ = ξ.v593690 := by
  simp [w560912.w316019, w628217.v593690, w157829]

theorem w148760 : LowerSemicontinuous (w628217.v593690 : w628217 Λ M → ℝ≥0∞) := by
  have e : w560912.w316019 (w157829 (Λ := Λ) (M := M)) 0 = w628217.v593690 := funext w090872
  exact e ▸ w882868.w456489 w362174

theorem w845715 {ξ : w628217 Λ M} (fin : (range ξ.step).Finite) (h : ξ.w106031) (a : ℝ) : (ξ.step a).v201174 ≠ ∞ := by
  intro ha
  obtain ⟨b, hb, e⟩ := w560912.w013470 fin a
  refine h (top_unique ((le_of_eq ?_).trans (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [le_antisymm (e ▸ ξ.anti hc.1) (ξ.anti hc.2), ha]]
  rw [setLIntegral_const, Real.volume_Icc,
    ENNReal.top_mul (ENNReal.ofReal_pos.2 (sub_pos.2 hb)).ne']

theorem w797788 {ξ : w628217 Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).v201174 ≠ ∞) :
    ξ.v593690 = ENNReal.ofReal (∫ a, (ξ.step a).v201174.toReal) := by
  have int : Integrable fun a => (ξ.step a).v201174.toReal :=
    w560912.w517048 fin (fun S => S.v201174.toReal) (by simp [w470578]) (by simp [w012331])
  rw [w628217.v593690, ofReal_integral_eq_lintegral_ofReal int (.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (h a)).symm

theorem w564615 {ξ : w628217 Λ M} (h : ξ.w106031) {ε : ℝ} (hε : 0 < ε) : ∃ y : w628217 Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).v201174 ≠ ∞) ∧ dist ξ y < ε ∧ y.v201174 ≤ ξ.v201174 := by
  obtain ⟨y, fin, -, w305471, le⟩ := w882868.w253504 w362174 ξ hε
  rw [w090872, w090872] at le
  exact ⟨y, fin, w845715 fin (ne_top_of_le_ne_top h le), w305471, ENNReal.toReal_mono h le⟩

theorem w048976 (ξ : w628217 Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : w628217 Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).v201174 ≠ ∞) ∧ dist ξ y < ε := by
  have sup : ∀ a b : w775528 Λ M, a.v201174 ≠ ∞ → b.v201174 ≠ ∞ → (a ⊔ b).v201174 ≠ ∞ := fun a b ha hb =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hb⟩) (le_self_add.trans (w775528.w315555 a b))
  have w305471 : ∀ x : w775528 Λ M, ∀ δ > 0, ∃ b : w775528 Λ M, b.v201174 ≠ ∞ ∧ w919496.v560712 x b < δ := fun x δ hδ => by
    obtain ⟨f, 𝔟, hb, w305471⟩ := x.2 (δ / 2) (half_pos hδ)
    refine ⟨w775528.gen Λ f 𝔟 hb, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (w775528.w107534 f 𝔟 hb), ?_⟩
    exact ((w775528.w898529 x (w775528.gen Λ f 𝔟 hb) (δ / 2)).2 w305471).trans_lt (half_lt_self hδ)
  have top : (⊤ : w775528 Λ M).v201174 ≠ ∞ := by simp [w012331]
  have bot : (⊥ : w775528 Λ M).v201174 ≠ ∞ := by simp [w470578]
  have dense := w560912.w564720 (𝒟 := {x : w775528 Λ M | x.v201174 ≠ ∞}) top bot
    (fun a ha b hb => sup a b ha hb)
    fun x δ hδ => w305471 x δ hδ
  obtain ⟨y, hy, fin, hd⟩ := Metric.dense_iff.1 dense ξ ε hε
  refine ⟨y, fin, hd, ?_⟩
  rw [dist_comm]
  exact Metric.mem_ball.1 hy

end w912438
end w904492
end w357961
