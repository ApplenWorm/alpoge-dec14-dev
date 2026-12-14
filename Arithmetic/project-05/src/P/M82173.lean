module

public import P.M13756

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w714229
variable {p : ℕ} [Fact p.Prime]

def hom (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := μ.toNNReal * f (γ μ / μ.toNNReal)
structure w492607 (k : ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  w994276 : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

variable {k : ℝ≥0} {f : ℝ≥0 → ℝ≥0} {γ γ' : ℝ → ℝ≥0} {μ : ℝ}
theorem w296501 (hμ : 0 ≤ μ) : (hom f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  rw [hom, NNReal.coe_mul, Real.coe_toNNReal μ hμ]
theorem w190138 (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal μ hμ]
theorem w174010 (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I
  · rcases eq_or_ne μ.toNNReal 0 with e | e
    · simp [hom, hI, e]
    · simp [hom, hI, e, mul_comm]
  · simp [hom, hI, h0]

namespace w492607
variable (h : w492607 k f)
include h
theorem v887515 : Continuous f :=
  (LipschitzWith.of_dist_le_mul fun ω ω' => h.w994276 ω ω').continuous
theorem v340681 (h0 : γ μ = 0) : hom f γ μ = 0 := by simp [hom, h0, h.zero]
theorem w974248 (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [w296501 hμ.le, w296501 hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  refine (mul_le_mul_of_nonneg_left (h.w994276 _ _) hμ.le).trans_eq ?_
  rw [w190138 hμ.le, w190138 hμ.le, ← sub_div, abs_div, abs_of_pos hμ]
  field_simp
omit [Fact p.Prime] in
theorem w477045 (hγ : w485894 p γ) : w485894 p (hom f γ) := by
  refine ⟨measurable_real_toNNReal.mul (h.v887515.measurable.comp (hγ.1.div measurable_real_toNNReal)), ?_⟩
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have w994276 := h.w974248 (γ := γ) (γ' := 0) (zero_lt_one.trans_le hμ.1)
  rw [h.v340681 (γ := 0) rfl] at w994276
  simp only [NNReal.coe_zero, sub_zero, Pi.zero_apply, NNReal.abs_eq] at w994276
  exact (NNReal.coe_le_coe.1 w994276).trans (mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) k)
theorem w787299 (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.1 (h0 μ) with e | e <;> simp [hom, e, h.zero]
theorem w280450 (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]
end w492607

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))
def v929462 (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - w964486 N ω) / 2
open Classical in
def w938749 (ω : ℝ≥0) : ℝ≥0 := if v054334 N ω s = t then w964486 N ω else 0

theorem w412831 (ω : ℝ≥0) : w964486 N ω ≤ N.card * ω := by simpa using w442408 N fun _ => ω
theorem w497277 : w964486 N 0 = 0 := by simpa using w412831 N 0
theorem w516771 (ω ω' : ℝ≥0) : |(w964486 N ω : ℝ) - w964486 N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using w780836 N (fun _ => ω) fun _ => ω'
theorem w236361 (ω : ℝ≥0) : (v929462 N ω : ℝ) = (N.card * ω - w964486 N ω) / 2 := by
  simp [v929462, NNReal.coe_sub (w412831 N ω)]
theorem w225868 : w492607 N.card (v929462 N) where
  zero := by simp [v929462]
  w994276 ω ω' := by
    have h₁ := abs_le.1 (w516771 N ω ω')
    have h₂ : |N.card * ((ω : ℝ) - ω')| = N.card * |(ω : ℝ) - ω'| := by rw [abs_mul, Nat.abs_cast]
    have h₃ := abs_le.1 h₂.le
    rw [w236361, w236361, abs_le, NNReal.coe_natCast]
    constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]
theorem w493118 {ω ω' : ℝ≥0} (h : v054334 N ω s ≠ v054334 N ω' s) : (w964486 N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have w994276 := (abs_le.1 (w516771 N ω ω')).2
  rcases w422207 N (fun _ => ω) (fun _ => ω') (fun e => h (congrFun e s)) with e | e
  · rcases min_eq_bot.1 e with e | e
    · rw [w964486, e]; positivity
    · rwa [show w964486 N ω' = 0 from e, NNReal.coe_zero, sub_zero] at w994276
  · simp only [Finset.sum_const, nsmul_eq_mul] at e
    exact (le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans e
theorem w247593 : w492607 N.card (w938749 N s t) where
  zero := by simp [w938749, w497277]
  w994276 ω ω' := by
    unfold w938749
    split_ifs with h h' h'
    · exact w516771 N ω ω'
    · simpa using w493118 N s fun e => h' (e ▸ h)
    · simpa [abs_sub_comm] using w493118 N s fun e => h (e ▸ h')
    · simp only [sub_self, abs_zero]; positivity
theorem w247180 (h : hom (w938749 N s t) γ μ ≠ 0) : γ μ ≠ 0 ∧ v054334 N (γ μ / μ.toNNReal) s = t :=
  ⟨fun e => h ((w247593 N s t).v340681 e), by_contra fun e => h (by simp [hom, w938749, e])⟩
theorem w509813 {ω : ℝ≥0} (h : 0 < w964486 N ω → v054334 N ω s = t) :
    w938749 N s t ω = w964486 N ω ∧ ∀ u, u ≠ t → w938749 N s u ω = 0 := by
  rcases eq_zero_or_pos (w964486 N ω) with e | e
  · simp [w938749, e]
  · exact ⟨by simp [w938749, h e], fun u hu => by simp [w938749, h e, hu.symm]⟩

theorem w939682 (hμ : 1 ≤ μ) (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (v929462 N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧ (∀ u, u ≠ s → hom (w938749 N s u) γ μ = 0) ∧
      hom (v929462 N) γ μ + hom (w938749 N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have pos : 0 < μ := zero_lt_one.trans_le hμ
  rcases h with h | h
  · simp [(w225868 N).v340681 h, (w247593 N s _).v340681 h, h]
  have ne : γ μ ≠ 0 := fun e => by simp only [e, NNReal.coe_zero, mul_zero] at h; linarith [h.1]
  have r := w864151 N (γ μ / μ.toNNReal) (by rw [w190138 pos.le, ← mul_div_assoc, le_div_iff₀ pos]; exact h.1)
    (by rw [← NNReal.coe_le_coe, w190138 pos.le, NNReal.coe_one, div_le_one pos]; exact h.2)
  have g := w509813 N s s fun e => congrFun (r.2 e) s
  have b : hom (v929462 N) γ μ = μ.toNNReal := by
    have : v929462 N (γ μ / μ.toNNReal) = 1 := NNReal.coe_injective (by rw [w236361, r.1]; simp)
    rw [hom, this, mul_one]
  refine ⟨by simp [b, ne], fun u hu => by simp [hom, g.2 u hu], ?_⟩
  refine eq_tsub_of_add_eq (NNReal.coe_injective ?_)
  rw [b, NNReal.coe_add, NNReal.coe_add, w296501 pos.le, g.1, r.1, w190138 pos.le, Real.coe_toNNReal μ pos.le]
  push_cast
  field_simp
  ring

section Three
variable (hp : 7 ≤ p)
include hp
theorem w310843 {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := fun e =>
  h (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le hp) (hb.trans_le hp))
theorem w296191 : (w070878 p).card = 3 := by
  rw [w070878, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3,
    by exact_mod_cast w310843 hp (a := 0) (b := 2) (by simp) (by simp) (by simp),
    by exact_mod_cast w310843 hp (a := 0) (b := 3) (by simp) (by simp) (by simp),
    by exact_mod_cast w310843 hp (a := 2) (b := 3) (by simp) (by simp) (by simp), by congr⟩
theorem w374657 : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun e =>
  w310843 hp (a := 6) (b := 2) (by simp) (by simp) (by simp) (by exact_mod_cast OnePoint.coe_injective e)
theorem w876537 (ω : ℝ≥0) :
    w938749 (w070878 p) (6 : ZMod p) (6 : ZMod p) ω + w938749 (w070878 p) (6 : ZMod p) (2 : ZMod p) ω = w964486 (w070878 p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) → w938749 (w070878 p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (w964486 (w070878 p) ω) with e | e
  · simp [w938749, e]
  rcases w287729 ω hp e with h | h
  · have g := w509813 _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (w374657 hp).symm, add_zero], fun u hu _ => g.2 u hu⟩
  · have g := w509813 _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (w374657 hp), zero_add], fun u _ hu => g.2 u hu⟩
theorem w599225 {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (w964486 (w070878 p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ v054334 (w070878 p) ω s = s := by
  have card := w296191 hp
  rcases le_total ω 1 with h | h
  · have r := w864151 (w070878 p) ω (by rw [card]; exact_mod_cast h₁.le) h
    have h' : (ω : ℝ) ≤ 1 := h
    rw [card, Nat.cast_ofNat] at r
    exact ⟨by rw [r.1, min_eq_left (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
  · have r := w942497 (w070878 p) ω card h (by exact_mod_cast h₂.le)
    have h' : (1 : ℝ) ≤ ω := h
    exact ⟨by rw [r.1, min_eq_right (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
theorem w053178 {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p) (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    5 * (w964486 (w070878 p) ω : ℝ) ≤ 3 * ω := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  refine mod_cast w244521 (w070878 p) ω (w296191 hp) fun i hi' => ?_
  rcases lt_trichotomy i 0 with neg | rfl | pos
  · have : (p : ℝ) ^ (i + 1) ≤ 1 := zpow_le_one_of_nonpos₀ hp1 (by omega)
    rw [zpow_add_one₀ (by positivity)] at this
    nlinarith [hi'.2]
  · simp only [zpow_zero, mul_one] at hi'
    exact h hi'
  · have : (p : ℝ) ^ (1 : ℤ) ≤ p ^ i := zpow_le_zpow_right₀ hp1 pos
    rw [zpow_one] at this
    linarith [hi'.1]
end Three

end w357961.w080701.w714229
