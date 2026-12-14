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
  exact w053885 c.anti c.fin (fun a ha => (w859788 _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha).antisymm (w995346 _)) χ h₀

omit [Infinite K] in
theorem w089183 (c : w569116 M) : Integrable fun a => (c.step a).v201174 := by
  simpa [(w657597.w079396 _).2] using w855786 c w657597.v201174 (w657597.w079396 _).2

def w804694 (y : w628217 Λ M) (fin : (range y.step).Finite) (F : w775528 Λ M → w657597 M) (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).w015542) (top : F ⊤ = w657597.const ⊤) (bot : F ⊥ = w657597.const ⊥) : w569116 M where
  step a := F (y.step a)
  fin := range_comp F y.step ▸ fin.image F
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := w560912.w013470 fin a
    refine ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F (le_antisymm (e ▸ y.anti ?_) (y.anti hs.2))⟩
    simpa using hs.1.le
  low := by
    obtain ⟨R, hR⟩ := w560912.w508773 fin
    exact ⟨-R, by rw [hR.low _ le_rfl, top]⟩
  high := by
    obtain ⟨R, hR⟩ := w560912.w508773 fin
    exact ⟨R + 1, by rw [hR.high _ (lt_add_one _), bot]⟩

theorem w904939 {f : ℕ} {𝔟 : w657597 M} {S : M.Sub Unit} (e : 𝔟 = w657597.const S) (h : 𝔟.w015542) :
    w775528.gen Λ f 𝔟 h = w775528.w220534 Λ S := by
  subst e; exact Subtype.ext (w858455 f S h)

theorem w715476 {y : w628217 Λ M} (fin : (range y.step).Finite) (hy : ∀ a, (y.step a).v201174 ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : w569116 M, dist y (c.w034975 Λ f) ≤ ε ∧ c.v201174 / Λ.Q f ≤ y.v201174 + ε := by
  obtain ⟨R, hR⟩ := w560912.w508773 fin
  obtain ⟨δ, hδ, δ₁, δ₂⟩ : ∃ δ > 0, 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 ∧ 2 * R * δ ≤ ε := by
    have small : ∀ (C : ℝ) {e : ℝ}, 0 < e → ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ ≤ e := fun C e he =>
      nhdsWithin_le_nhds ((continuous_const_mul C).continuousAt.eventually_le_const (by simpa using he))
    exact (eventually_mem_nhdsWithin.and ((small _ (sq_pos_of_pos hε)).and (small _ hε))).exists
  have mem : ∀ a, y.step a ∈ fin.toFinset := fun a => fin.mem_toFinset.2 (mem_range_self a)
  filter_upwards [w094008 fin.toFinset (by rw [fin.coe_toFinset]; exact y.anti.isChain_range)
    (fun x hx => by obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx; exact hy a) hδ] with f ⟨F, mono, good, top, bot⟩
  let c := w804694 y fin F (fin.coe_toFinset ▸ mono) (fun a => (good _ (mem a)).fin) top bot
  have hc : w560912.v804745 (c.w034975 Λ f) R :=
    ⟨fun a ha => (w904939 ((congrArg F (hR.low a ha)).trans top) (c.deg a)).trans w775528.w070763,
      fun a ha => (w904939 ((congrArg F (hR.high a ha)).trans bot) (c.deg a)).trans w775528.w985357⟩
  have w305471 : ∀ a, v560712 (y.step a) ((c.w034975 Λ f).step a) ≤ δ := fun a => (good _ (mem a)).w305471
  refine ⟨c, (w560912.w192371 R.coe_nonneg hR hc (fun a => (w387477 _ _).trans (w305471 a))
    fun a => (w387477 _ _).trans ((w640794 _ _).trans_le (w305471 a))).trans (Real.sqrt_le_iff.2 ⟨hε.le, δ₁⟩), ?_⟩
  have w481695 : ∫ a, ((c.step a).v201174 / Λ.Q f - (y.step a).v201174.toReal) ≤ 2 * R * δ :=
    hR.w234376 R.coe_nonneg fin (fun x => (F x).v201174 / Λ.Q f - x.v201174.toReal)
      (by simp [bot, (w657597.w079396 _).2, w470578]) (by simp [top, (w657597.w079396 _).2, w012331])
      fun a => sub_le_iff_le_add'.2 (good _ (mem a)).dg
  rw [integral_sub ((w089183 c).div_const _)
    (w560912.w517048 fin (fun S => S.v201174.toReal) (by simp [w470578]) (by simp [w012331])), integral_div] at w481695
  rw [w628217.v201174, w797788 fin hy, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  exact (sub_le_iff_le_add'.1 w481695).trans (add_le_add_right δ₂ _)

theorem w514932 (ξ : w628217 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : w569116 M, dist ξ (c.w034975 Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, w305471⟩ := w048976 ξ (half_pos hε)
  filter_upwards [w715476 fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.w034975 Λ f)]⟩

theorem w960902 {ξ : w628217 Λ M} (h : ξ.w106031) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : w569116 M, dist ξ (c.w034975 Λ f) ≤ ε ∧ c.v201174 / Λ.Q f ≤ ξ.v201174 + ε := by
  obtain ⟨y, fin, hy, w305471, le⟩ := w564615 h (half_pos hε)
  filter_upwards [w715476 fin hy (half_pos hε)] with f ⟨c, hc, dg⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.w034975 Λ f)], by linarith⟩

end w912438
end w904492
end w357961
