module
public import P.M95519
public import P.M50206

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory Set
namespace w883580.Field
open w357961 w903466 v767560

theorem w800375 {𝔏 : Type} [w694147 𝔏] (u : w560912 𝔏) {lo hi : ℝ} (w971163 : 0 ≤ lo) (w475534 : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ w530770 (w560912.v777704 B) u - w530770 (w560912.v777704 A) u ∧
      w530770 (w560912.v777704 B) u - w530770 (w560912.v777704 A) u ≤ hi * (val B - val A) := by
  set D := val B - val A
  set g : ℝ → ℝ := fun a =>
    (val (B ⊓ u.step a) - if a ≤ 0 then val B else 0) - (val (A ⊓ u.step a) - if a ≤ 0 then val A else 0)
  have hint : Integrable g := (w560912.w164374 B u).sub (w560912.w164374 A u)
  have heq : w530770 (w560912.v777704 B) u - w530770 (w560912.v777704 A) u = ∫ a, g a := by
    rw [w560912.w881173, w560912.w881173,
      ← integral_sub (w560912.w164374 B u) (w560912.w164374 A u)]
  have htop : ∀ a, a ≤ lo → u.step a = ⊤ := fun a ha => top_unique (hlo ▸ u.anti ha)
  have hmono : ∀ a, 0 ≤ val (B ⊓ u.step a) - val (A ⊓ u.step a) := fun a =>
    sub_nonneg.2 (w560912.w472769 (inf_le_inf_right _ hAB))
  have hle : ∀ a, val (B ⊓ u.step a) - val (A ⊓ u.step a) ≤ D := fun a => by
    have := w919496.w181751 (u.step a) hAB
    rw [inf_comm (u.step a) B, inf_comm (u.step a) A] at this
    exact this
  have hind : ∀ c : ℝ, Integrable ((Ioc (0 : ℝ) c).indicator fun _ => D) := fun c =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  have w107972 : ∀ c : ℝ, 0 ≤ c → ∫ a, (Ioc (0 : ℝ) c).indicator (fun _ => D) a = c * D := fun c hc => by
    rw [integral_indicator_const _ measurableSet_Ioc]
    simp [Real.volume_real_Ioc, hc]
  refine ⟨?_, ?_⟩
  · rw [heq, ← w107972 lo w971163]
    refine integral_mono (hind lo) hint fun a => ?_
    by_cases h0 : a ≤ 0
    · have hs := htop a (h0.trans w971163)
      have hmem : a ∉ Ioc (0 : ℝ) lo := fun h => absurd h.1 (not_lt.2 h0)
      rw [indicator_of_notMem hmem]
      simp [g, h0, hs]
    · by_cases h1 : a ≤ lo
      · have hs := htop a h1
        have hmem : a ∈ Ioc (0 : ℝ) lo := ⟨lt_of_not_ge h0, h1⟩
        simp [g, indicator_of_mem hmem, h0, hs, D]
      · have hmem : a ∉ Ioc (0 : ℝ) lo := fun h => h1 h.2
        rw [indicator_of_notMem hmem]
        simp only [g, h0, if_false, sub_zero]
        exact hmono a
  · rw [heq, ← w107972 hi (w971163.trans w475534)]
    refine integral_mono hint (hind hi) fun a => ?_
    by_cases h0 : a ≤ 0
    · have hs := htop a (h0.trans w971163)
      have hmem : a ∉ Ioc (0 : ℝ) hi := fun h => absurd h.1 (not_lt.2 h0)
      rw [indicator_of_notMem hmem]
      simp [g, h0, hs]
    · by_cases h1 : a ≤ hi
      · have hmem : a ∈ Ioc (0 : ℝ) hi := ⟨lt_of_not_ge h0, h1⟩
        rw [indicator_of_mem hmem]
        simp only [g, h0, if_false, sub_zero]
        exact hle a
      · have hmem : a ∉ Ioc (0 : ℝ) hi := fun h => h1 h.2
        have hs := hhi a (lt_of_not_ge h1)
        rw [indicator_of_notMem hmem]
        simp [g, h0, hs]

end w883580.Field
