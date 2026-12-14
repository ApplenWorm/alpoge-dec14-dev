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
  simp [hom, Real.coe_toNNReal _ hμ]

theorem w190138 (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal _ hμ]

theorem w174010 (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I <;> rcases eq_or_ne μ.toNNReal 0 with h | h <;>
    simp [hom, hI, h, h0, mul_div_cancel_right₀, mul_comm]

namespace w492607

variable (h : w492607 k f)

include h

theorem v887515 : Continuous f := (LipschitzWith.of_dist_le_mul fun ω ω' => by
    simpa only [NNReal.dist_eq] using h.w994276 ω ω').continuous

theorem v340681 (h0 : γ μ = 0) : hom f γ μ = 0 := by
  simp [hom, h0, h.zero]

theorem w974248 (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [w296501 hμ.le, w296501 hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  have := h.w994276 (γ μ / μ.toNNReal) (γ' μ / μ.toNNReal)
  rw [w190138 hμ.le, w190138 hμ.le, ← sub_div, abs_div, abs_of_pos hμ] at this
  exact (mul_le_mul_of_nonneg_left this hμ.le).trans_eq (by field_simp)

private theorem w985952 (γ : ℝ → ℝ≥0) (μ : ℝ) : hom f γ μ ≤ k * γ μ := by
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [hom, Real.toNNReal_of_nonpos hμ]
  simpa [h.v340681 (γ := 0) rfl, ← NNReal.coe_le_coe] using h.w974248 (γ' := 0) hμ

omit [Fact p.Prime] in
theorem w477045 (hγ : w485894 p γ) : w485894 p (hom f γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨measurable_real_toNNReal.mul
    (h.v887515.measurable.comp (hγ.1.div measurable_real_toNNReal)), k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (w985952 h γ μ).trans (by gcongr; exact hC ⟨μ, hμ, rfl⟩)

theorem w787299 (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.mp (h0 μ) with h0 | h0 <;> simp [hom, h0, h.zero]

theorem w280450 (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]

end w492607

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))

def v929462 (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - w964486 N ω) / 2

open Classical in
def w938749 (ω : ℝ≥0) : ℝ≥0 := if v054334 N ω s = t then w964486 N ω else 0

theorem w412831 (ω : ℝ≥0) : w964486 N ω ≤ N.card * ω := by
  simpa using w442408 N (fun _ => ω)

theorem w497277 : w964486 N 0 = 0 := nonpos_iff_eq_zero.mp (by simpa using w412831 N 0)

theorem w516771 (ω ω' : ℝ≥0) : |(w964486 N ω : ℝ) - w964486 N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using w780836 N (fun _ => ω) (fun _ => ω')

theorem w236361 (ω : ℝ≥0) : (v929462 N ω : ℝ) = (N.card * ω - w964486 N ω) / 2 := by
  rw [v929462, NNReal.coe_div, NNReal.coe_sub (w412831 N ω)]; push_cast; ring

theorem w225868 : w492607 N.card (v929462 N) := by
  refine ⟨by rw [← NNReal.coe_eq_zero, w236361, w497277]; simp, fun ω ω' => ?_⟩
  rw [w236361, w236361, NNReal.coe_natCast, abs_le]
  have hl := abs_le.mp (w516771 N ω ω')
  have hc : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  constructor <;> nlinarith [hl.1, hl.2, mul_le_mul_of_nonneg_left (le_abs_self ((ω : ℝ) - ω')) hc,
    mul_le_mul_of_nonneg_left (neg_abs_le ((ω : ℝ) - ω')) hc]

theorem w493118 {ω ω' : ℝ≥0} (h : v054334 N ω s ≠ v054334 N ω' s) :
    (w964486 N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have hl := abs_le.mp (w516771 N ω ω')
  rcases w422207 N _ _ (fun e => h (congrFun e s)) with h0 | h0
  · rcases min_eq_iff.mp h0 with ⟨h0, -⟩ | ⟨h0, -⟩
    · rw [show w964486 N ω = 0 from h0, NNReal.coe_zero]; positivity
    · rw [show w964486 N ω' = 0 from h0, NNReal.coe_zero] at hl; linarith [hl.2]
  · simp only [Finset.sum_const, nsmul_eq_mul] at h0
    change (w964486 N ω : ℝ) + w964486 N ω' ≤ _ at h0
    linarith [(w964486 N ω').coe_nonneg]

theorem w247593 : w492607 N.card (w938749 N s t) := by
  refine ⟨by simp [w938749, w497277], fun ω ω' => ?_⟩
  rw [NNReal.coe_natCast]
  unfold w938749
  split_ifs with h h' h'
  · exact w516771 N ω ω'
  · simpa using w493118 N s (h ▸ Ne.symm h')
  · simpa [abs_sub_comm] using w493118 N s (ω := ω') (ω' := ω) (h' ▸ Ne.symm h)
  · simp; positivity

theorem w247180 (h : hom (w938749 N s t) γ μ ≠ 0) :
    γ μ ≠ 0 ∧ v054334 N (γ μ / μ.toNNReal) s = t := by
  unfold hom w938749 at h
  exact ⟨fun h0 => h (by simp [h0, w497277]), by_contra fun ht => h (by simp [ht])⟩

theorem w509813 {ω : ℝ≥0} (h : 0 < w964486 N ω → v054334 N ω s = t) :
    w938749 N s t ω = w964486 N ω ∧ ∀ u, u ≠ t → w938749 N s u ω = 0 := by
  rcases eq_zero_or_pos (w964486 N ω) with h0 | hpos
  · simp [w938749, h0]
  · exact ⟨by simp [w938749, h hpos], fun u hu => by simp [w938749, h hpos, hu.symm]⟩

theorem w939682 (hμ : 1 ≤ μ)
    (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (v929462 N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧
      (∀ u, u ≠ s → hom (w938749 N s u) γ μ = 0) ∧
      hom (v929462 N) γ μ + hom (w938749 N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have hμ0 : (0 : ℝ) ≤ μ := by linarith
  rcases h with h0 | ⟨h1, h2⟩
  · simp [h0, hom, v929462, w938749, w497277]
  set ω := γ μ / μ.toNNReal with hω
  have w546538 : (ω : ℝ) = γ μ / μ := w190138 hμ0 _
  have hμp : (0 : ℝ) < μ := by linarith
  obtain ⟨hd, hφ⟩ := w864151 N ω
    (by rw [w546538, mul_div_assoc', le_div_iff₀ hμp]; linarith)
    (by rw [← NNReal.coe_le_coe, w546538, NNReal.coe_one, div_le_one hμp]; exact h2)
  obtain ⟨hgs, hgu⟩ := w509813 N s s (ω := ω) fun hp => congrFun (hφ hp) s
  have hγ : γ μ ≠ 0 := fun h0 => by rw [h0, NNReal.coe_zero, mul_zero] at h1; linarith
  have hB : (hom (v929462 N) γ μ : ℝ) = μ := by rw [w296501 hμ0, ← hω, w236361, hd]; ring
  refine ⟨NNReal.coe_injective (by simp [hγ, hB, Real.coe_toNNReal _ hμ0]),
    fun u hu => by simp [hom, ← hω, hgu u hu], ?_⟩
  have hle : μ.toNNReal ≤ N.card * γ μ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hμ0]; push_cast; linarith
  apply NNReal.coe_injective
  rw [NNReal.coe_add, hB, w296501 hμ0, ← hω, hgs, hd, NNReal.coe_sub hle,
    Real.coe_toNNReal _ hμ0, w546538]
  push_cast
  field_simp
  ring

section Three

variable (hp : 7 ≤ p)

include hp

theorem w310843 {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := by
  rwa [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem w296191 : (w070878 p).card = 3 := by
  have h (a b : ℕ) (hab : a ≠ b := by decide) (ha : a < 7 := by decide) (hb : b < 7 := by decide) :
      (a : ZMod p) ≠ b := w310843 hp hab ha hb
  rw [w070878, Finset.card_map]
  exact Finset.card_eq_three.mpr
    ⟨0, 2, 3, by simpa using h 0 2, by simpa using h 0 3, by simpa using h 2 3, rfl⟩

theorem w374657 : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun h =>
  w310843 hp (a := 6) (b := 2) (by decide) (by decide) (by decide)
    (by exact_mod_cast OnePoint.coe_injective h)

theorem w876537 (ω : ℝ≥0) :
    w938749 (w070878 p) (6 : ZMod p) (6 : ZMod p) ω + w938749 (w070878 p) (6 : ZMod p) (2 : ZMod p) ω =
            w964486 (w070878 p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) →
        w938749 (w070878 p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (w964486 (w070878 p) ω) with h0 | hpos
  · simp [w938749, h0]
  rcases w287729 ω hp hpos with w911673 | h2
  · obtain ⟨ht, hu⟩ := w509813 _ _ _ fun _ => w911673
    exact ⟨by rw [ht, hu _ (Ne.symm (w374657 hp)), add_zero], fun u w911930 _ => hu u w911930⟩
  · obtain ⟨ht, hu⟩ := w509813 _ _ _ fun _ => h2
    exact ⟨by rw [ht, hu _ (w374657 hp), zero_add], fun u _ hu2 => hu u hu2⟩

theorem w599225 {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (w964486 (w070878 p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ v054334 (w070878 p) ω s = s := by
  have hc := w296191 hp
  rcases le_total ω 1 with hω | hω
  · obtain ⟨hd, hφ⟩ := w864151 (w070878 p) ω (by rw [hc]; push_cast; linarith) hω
    norm_num [hc] at hd
    have w399353 : (ω : ℝ) ≤ 1 := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_left (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩
  · obtain ⟨hd, hφ⟩ := w942497 (w070878 p) ω hc hω
      (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
    have w399353 : (1 : ℝ) ≤ ω := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_right (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩

theorem w053178 {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p)
    (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) : 5 * (w964486 (w070878 p) ω : ℝ) ≤ 3 * ω := by
  have w094685 : (1 : ℝ) ≤ p := by norm_cast; omega
  have key := w244521 (w070878 p) ω (w296191 hp) fun i ⟨hi1, w264240⟩ => by
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have hle : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ w094685 (by omega)
      rw [zpow_neg_one] at hle
      have : (p : ℝ)⁻¹ * (p * ω) = ω := by field_simp
      nlinarith [inv_pos.mpr (zero_lt_one.trans_le w094685)]
    · exact h (by simpa using And.intro hi1 w264240)
    · have hle : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ w094685 (by omega)
      rw [zpow_one] at hle
      linarith
  exact_mod_cast key

end Three

end w357961.w080701.w714229
