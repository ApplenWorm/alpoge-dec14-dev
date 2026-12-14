module

public import P.M01257
import P.M54024

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701

section Real
variable {p : ℕ} [Fact p.Prime]
theorem w815060 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ : ℝ≥0) (φ : OnePoint (ZMod p) → OnePoint (ZMod p)), ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, w912014 (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (w203314 (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, w689577 (f e) (g e) = φ) := by
  obtain ⟨δ, hδ⟩ := w946338.w335076 ω N
  have ht : ∀ f g : ℕ → (ZMod p)[X], (∀ e, w912014 (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (w203314 (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) := fun f g h =>
    hδ.congr fun e => by rw [w946338.w746312 (h e)]
  by_cases h0 : 0 < δ
  · obtain ⟨φ, hφ⟩ := w946338.w441859 ω hδ h0
    exact ⟨δ, φ, fun f g h => ⟨ht f g h, fun _ => hφ f g h⟩⟩
  · exact ⟨δ, id, fun f g h => ⟨ht f g h, fun h => absurd h h0⟩⟩
def w322081 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 := (w815060 N ω).choose
def w827764 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (w815060 N ω).choose_spec.choose
abbrev w964486 (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := w322081 N fun _ => ω
abbrev v054334 (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) := w827764 N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem w170236 (f g : ℕ → (ZMod p)[X]) (h : ∀ e, w912014 (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (w203314 (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (w322081 N ω)) ∧
      (0 < w322081 N ω → ∀ᶠ e in atTop, w689577 (f e) (g e) = w827764 N ω) :=
  (w815060 N ω).choose_spec.choose_spec f g h
private theorem w422891 : Tendsto (fun e => (w946338.w017850 (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (w322081 N ω)) := by
  obtain ⟨F, G, h⟩ := w946338.w831618 ω N
  exact (w170236 N ω F G h).1.congr fun e => by rw [w946338.w746312 (h e)]
theorem w520088 {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (w203314 (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) / p ^ e)
      atTop (𝓝 δ)) : (w322081 N ω : ℝ) = δ ∧ w827764 N ω = w689577 f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hp : ∀ᶠ e in atTop, 0 < w203314 (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) := by
    filter_upwards [hl.eventually_const_lt hδ] with e he
    exact_mod_cast (div_pos_iff_of_pos_right (w946338.w654653 e)).1 he
  have w472162 : (w322081 N ω : ℝ) = δ := by
    refine tendsto_nhds_unique_of_eventuallyEq (w422891 N ω) hl ?_
    filter_upwards [hp] with e he
    rw [w946338.w746312 (w946338.w913718 (w946338.w464459 ω e) (hc e) he)]
  refine ⟨w472162, ?_⟩
  obtain ⟨F, G, hFG⟩ := w946338.w831618 ω N
  have h0 : 0 < w322081 N ω := NNReal.coe_pos.1 (w472162 ▸ hδ)
  obtain ⟨e, h1, h2⟩ := (((w170236 N ω F G hFG).2 h0).and hp).exists
  rw [← h1, w946338.w006643 (w946338.w464459 ω e) (hFG e) (hc e) h2, w946338.w066640]
theorem w780836 : |(w322081 N ω : ℝ) - w322081 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| :=
  le_of_tendsto_of_tendsto' ((w422891 N ω).sub (w422891 N ω')).abs (w946338.w525971 ω ω')
    fun e => w946338.w359351 (w946338.w464459 ω' e) (w946338.w464459 ω e) e 0
theorem w422207 (h : w827764 N ω ≠ w827764 N ω') :
    min (w322081 N ω) (w322081 N ω') = 0 ∨ (w322081 N ω : ℝ) + w322081 N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hFG⟩ := w946338.w831618 ω N
  obtain ⟨F', G', w259076⟩ := w946338.w831618 ω' N
  obtain ⟨t, hφ⟩ := w170236 N ω F G hFG
  obtain ⟨t', hφ'⟩ := w170236 N ω' F' G' w259076
  refine le_of_tendsto_of_tendsto (t.add t') (w946338.w525971 ω ω') ?_
  filter_upwards [hφ h1, hφ' h2] with e he w681963
  have hle := (w946338.w353946 (w946338.w464459 ω' e) (w259076 e) (hFG e).1).resolve_left
    fun w573381 => h (he.symm.trans (w573381.symm.trans w681963))
  have hle' : (w203314 (wt p ω' e) N (F e) (G e) : ℝ) / p ^ e ≤ -(w203314 (wt p ω' e) N (F' e) (G' e) / p ^ e) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (w946338.w654653 e).le
  have hlip := w946338.w811263 (N := N) (wt p ω' e) (wt p ω e) (F e) (G e) e 0
  simp only [pow_zero, expand_one, add_zero] at hlip
  linarith [(abs_le.1 hlip).2]
theorem w442408 : w322081 N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hFG⟩ := w946338.w831618 ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto' (w170236 N ω F G hFG).1 fun e => ?_
  have h : (w203314 (wt p ω e) N (F e) (G e) : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) := by
    exact_mod_cast w946338.w210428 (wt p ω e) N (F e) (G e)
  refine (div_le_div_of_nonneg_right h (w946338.w654653 e).le).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun v _ => w946338.w569586 ω e v
theorem w605177 : w322081 N (fun v => p * ω v) = p * w322081 N ω ∧
    (0 < w322081 N ω → w827764 N (fun v => p * ω v) = w827764 N ω) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, G, hFG⟩ := w946338.w831618 ω N
  obtain ⟨t, hφ⟩ := w170236 N ω F G hFG
  obtain ⟨t', hφ'⟩ := w170236 N (fun v => p * ω v) (fun e => F (e + 1)) (fun e => G (e + 1))
    fun e => w946338.w554654 ω e ▸ hFG (e + 1)
  have hδ : w322081 N (fun v => p * ω v) = p * w322081 N ω := by
    refine NNReal.coe_injective (tendsto_nhds_unique t' ?_)
    refine ((t.comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    simp only [w946338.w554654, Function.comp, pow_succ]
    field_simp
  refine ⟨hδ, fun h0 => ?_⟩
  have h1 := hφ' (hδ ▸ mul_pos (Nat.cast_pos.2 hp) h0)
  obtain ⟨e, h2, h3⟩ := (h1.and ((tendsto_add_atTop_nat 1).eventually (hφ h0))).exists
  exact h2.symm.trans h3
end Real

end w357961.w080701
