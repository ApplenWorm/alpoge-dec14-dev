module
public import P.M72701

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w919496
namespace w904492
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

namespace w912438

omit [Infinite K] in
theorem w855786 (c : w569116 M) (χ : w657597 M → ℝ) (h₀ : χ (w657597.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (w657597.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact w053885 c.anti c.fin
    (fun a ha => le_antisymm (w859788 _) (hlo.symm.trans_le (c.anti ha)))
    (fun a ha => le_antisymm ((c.anti ha).trans_eq hhi) (w995346 _)) χ h₀

omit [Infinite K] in
theorem w089183 (c : w569116 M) : Integrable fun a => (c.step a).v201174 := by
  simpa [(w657597.w079396 ⊤).2] using w855786 c w657597.v201174 (w657597.w079396 ⊥).2

def w804694 (y : w628217 Λ M) (fin : (range y.step).Finite) (F : w775528 Λ M → w657597 M)
    (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).w015542) (top : F ⊤ = w657597.const ⊤)
        (bot : F ⊥ = w657597.const ⊥) : w569116 M where
  step a := F (y.step a)
  fin := (fin.image F).subset (by rintro _ ⟨a, rfl⟩; exact mem_image_of_mem F (mem_range_self a))
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := w560912.w013470 fin a
    exact ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F
      (le_antisymm ((y.anti (by linarith [hs.1] : b ≤ s)).trans_eq e) (y.anti hs.2))⟩
  low := by
    obtain ⟨R, hR⟩ := w560912.w508773 fin
    exact ⟨-R, (congrArg F (hR.low _ le_rfl)).trans top⟩
  high := by
    obtain ⟨R, hR⟩ := w560912.w508773 fin
    exact ⟨R + 1, (congrArg F (hR.high _ (by linarith))).trans bot⟩

theorem w904939 {f : ℕ} {𝔟 : w657597 M} {S : M.Sub Unit} (e : 𝔟 = w657597.const S) (h : 𝔟.w015542) :
    w775528.gen Λ f 𝔟 h = w775528.w220534 Λ S := by
  subst e
  exact w775528.ext fun s => congrFun (w858455 f S h) s

theorem w715476 {y : w628217 Λ M} (fin : (range y.step).Finite)
    (hy : ∀ a, (y.step a).v201174 ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : w569116 M, dist y (c.w034975 Λ f) ≤ ε ∧ c.v201174 / Λ.Q f ≤
        y.v201174 + ε := by
  obtain ⟨R, hR⟩ := w560912.w508773 fin
  have hR₀ : (0 : ℝ) ≤ R := R.2
  obtain ⟨δ, hδ, w456419⟩ := exists_pos_mul_lt (lt_min (pow_pos hε 2) hε) (16 * (R : ℝ) ^ 2 + 2 * R)
  have δ₁ : 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 :=
      by nlinarith [min_le_left (ε ^ 2) ε, mul_nonneg hR₀ hδ.le]
  have δ₂ : 2 * (R : ℝ) * δ ≤ ε :=
      by nlinarith [min_le_right (ε ^ 2) ε, mul_nonneg (sq_nonneg (R : ℝ)) hδ.le]
  have hs : ∀ x ∈ fin.toFinset, x.v201174 ≠ ∞ := fun x hx => by
    obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx
    exact hy a
  have chain : IsChain (· ≤ ·) (fin.toFinset : Set (w775528 Λ M)) := by
    rw [fin.coe_toFinset]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    rcases le_total a b with h | h
    exacts [Or.inr (y.anti h), Or.inl (y.anti h)]
  filter_upwards [w094008 fin.toFinset chain hs hδ] with f ⟨F, mono, good, top, bot⟩
  rw [fin.coe_toFinset] at mono
  have w603302 : ∀ a, w767388 (y.step a) f (F (y.step a)) δ := fun a =>
      good _ (fin.mem_toFinset.2 (mem_range_self a))
  let c := w804694 y fin F mono (fun a => (w603302 a).fin) top bot
  have step : ∀ a, (c.w034975 Λ f).step a = w775528.gen Λ f (F (y.step a)) (w603302 a).fin := fun a =>
      w023178.w120855 _ a
  refine ⟨c, ?_, ?_⟩
  ·
    have hW : w560912.v804745 (c.w034975 Λ f) R :=
      ⟨fun a ha => by rw [step, w904939 ((congrArg F (hR.low a ha)).trans top), w775528.w070763],
        fun a ha => by rw [step, w904939 ((congrArg F (hR.high a ha)).trans bot), w775528.w985357]⟩
    refine (w560912.w192371 (ε := δ) hR₀ hR hW (fun a => ?_) (fun a => ?_)).trans ?_
    · rw [step]
      exact (w387477 _ _).trans (w603302 a).w305471
    · rw [step]
      exact (w387477 _ _).trans ((w640794 _ _).trans_le (w603302 a).w305471)
    · exact (Real.sqrt_le_sqrt δ₁).trans_eq (Real.sqrt_sq hε.le)
  ·
    have w590547 : y.v201174 = ∫ a, (y.step a).v201174.toReal := by
      rw [w628217.v201174, w797788 fin hy,
          ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
    have w761905 : Integrable fun a => (y.step a).v201174.toReal := by
      simpa [w012331] using w053885 y.anti fin (fun a ha => hR.low a ha)
        (fun a (ha : (R : ℝ) + 1 ≤ a) => hR.high a (by linarith)) (fun x : w775528 Λ M => x.v201174.toReal)
            (by simp [w470578])
    have ii : Integrable ((Ioc (-(R : ℝ)) R).indicator fun _ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    rw [w569116.v201174, ← integral_div]
    refine (integral_mono (g := fun a =>
        (y.step a).v201174.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ => δ) a)
      ((w089183 c).div_const _) (w761905.add ii) fun a => ?_).trans ?_
    · change (F (y.step a)).v201174 / (Λ.Q f : ℝ) ≤
        (y.step a).v201174.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ => δ) a
      by_cases ha : a ∈ Ioc (-(R : ℝ)) R
      · rw [indicator_of_mem ha]
        exact (w603302 a).dg
      · rw [indicator_of_notMem ha, add_zero]
        obtain ⟨S, e⟩ : ∃ S, F (y.step a) = w657597.const S := (not_and_or.1 ha).elim
          (fun h => ⟨⊤, (congrArg F (hR.low a (not_lt.1 h))).trans top⟩)
          fun h => ⟨⊥, (congrArg F (hR.high a (not_le.1 h))).trans bot⟩
        rw [e, (w657597.w079396 S).2, zero_div]
        exact ENNReal.toReal_nonneg
    · rw [integral_add w761905 ii, ← w590547, integral_indicator_const _ measurableSet_Ioc,
        Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      linarith

theorem w514932 (ξ : w628217 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : w569116 M, dist ξ (c.w034975 Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, d⟩ := w048976 ξ (half_pos hε)
  filter_upwards [w715476 fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith)⟩

theorem w960902 {ξ : w628217 Λ M} (h : ξ.w106031) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : w569116 M, dist ξ (c.w034975 Λ f) ≤ ε ∧ c.v201174 / Λ.Q f ≤ ξ.v201174 + ε := by
  obtain ⟨y, fin, hy, d, hd⟩ := w564615 h (half_pos hε)
  filter_upwards [w715476 fin hy (half_pos hε)] with f ⟨c, hc, hcd⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith), by linarith⟩

end w912438
end w904492
end w357961
