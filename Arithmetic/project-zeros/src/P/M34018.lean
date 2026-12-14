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
  obtain ⟨φ, hφ⟩ : ∃ φ : OnePoint (ZMod p) → OnePoint (ZMod p), 0 < δ → ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, w912014 (wt p ω e) N (f e) (g e)) → ∀ᶠ e in atTop, w689577 (f e) (g e) = φ := by
    by_cases h0 : 0 < δ
    · exact (w946338.w441859 ω hδ (NNReal.coe_pos.2 h0)).imp fun _ h _ => h
    · exact ⟨id, fun h => absurd h h0⟩
  exact ⟨δ, φ, fun f g hb => ⟨hδ.congr fun e => by rw [w946338.w746312 (hb e)], (hφ · f g hb)⟩⟩
def w322081 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 :=
  (w815060 N ω).choose
def w827764 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (w815060 N ω).choose_spec.choose
abbrev w964486 (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := w322081 N fun _ => ω
abbrev v054334 (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  w827764 N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem w170236 (f g : ℕ → (ZMod p)[X]) (h : ∀ e, w912014 (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (w203314 (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (w322081 N ω)) ∧
      (0 < w322081 N ω → ∀ᶠ e in atTop, w689577 (f e) (g e) = w827764 N ω) :=
  (w815060 N ω).choose_spec.choose_spec f g h
private theorem w422891 :
    Tendsto (fun e => (w946338.w017850 (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (w322081 N ω)) := by
  obtain ⟨F, G, hb⟩ := w946338.w831618 ω N
  exact (w170236 N ω F G hb).1.congr fun e => by rw [w946338.w746312 (hb e)]
theorem w520088 {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (w203314 (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) /
      p ^ e) atTop (𝓝 δ)) : (w322081 N ω : ℝ) = δ ∧ w827764 N ω = w689577 f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hpos : ∀ᶠ e in atTop, 0 < w203314 (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) :=
    (hl.eventually_const_lt hδ).mono fun e he => by
      exact_mod_cast (div_pos_iff_of_pos_right (w946338.w654653 e)).1 he
  have hd : (w322081 N ω : ℝ) = δ := by
    refine tendsto_nhds_unique (w422891 N ω) (hl.congr' (hpos.mono fun e he => ?_))
    dsimp only
    rw [w946338.w746312 (w946338.w913718 (w946338.w464459 ω e) (hc e) he)]
  obtain ⟨F, G, hb⟩ := w946338.w831618 ω N
  have hφ := (w170236 N ω F G hb).2 (by rw [← NNReal.coe_pos, hd]; exact hδ)
  obtain ⟨e, he, hp⟩ := (hφ.and hpos).exists
  refine ⟨hd, ?_⟩
  rw [← he, w946338.w006643 (w946338.w464459 ω e) (hb e) (hc e) hp,
    w946338.w066640]
private theorem w048106 (a a' : OnePoint (ZMod p) → ℕ) (e : ℕ) :
    ∑ v ∈ N, |(a v : ℝ) / p ^ e - (a' v : ℝ) / p ^ e| =
      ((∑ v ∈ N, |(a v : ℤ) - a' v| : ℤ) : ℝ) / p ^ e := by
  push_cast
  simp_rw [Finset.sum_div, ← sub_div, abs_div, abs_of_pos (w946338.w654653 e)]
theorem w780836 : |(w322081 N ω : ℝ) - w322081 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine le_of_tendsto_of_tendsto' ((w422891 N ω).sub (w422891 N ω')).abs
    (w946338.w525971 ω ω') fun e => ?_
  simpa only [add_zero] using
    w946338.w359351 (N := N) (w946338.w464459 ω' e) (w946338.w464459 ω e) e 0
theorem w422207 (h : w827764 N ω ≠ w827764 N ω') :
    min (w322081 N ω) (w322081 N ω') = 0 ∨
      (w322081 N ω : ℝ) + w322081 N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hb⟩ := w946338.w831618 ω N
  obtain ⟨F', G', hb'⟩ := w946338.w831618 ω' N
  have ev := ((w170236 N ω F G hb).2 h1).and ((w170236 N ω' F' G' hb').2 h2)
  refine le_of_tendsto_of_tendsto ((w422891 N ω).add (w422891 N ω'))
    (w946338.w525971 ω ω') (ev.mono fun e ⟨e1, e2⟩ => ?_)
  have h3 := (w946338.w353946 (w946338.w464459 ω' e) (hb' e) (hb e).1).resolve_left
    (by rw [e1, e2]; exact h.symm)
  have h4 := (abs_le.1 (w875228 (wt p ω e) (wt p ω' e) N (F e) (G e))).2
  dsimp only
  rw [w048106, w946338.w746312 (hb e), w946338.w746312 (hb' e), ← add_div]
  refine div_le_div_of_nonneg_right ?_ (w946338.w654653 e).le
  exact_mod_cast (by linarith : w203314 (wt p ω e) N (F e) (G e) +
    w203314 (wt p ω' e) N (F' e) (G' e) ≤ ∑ v ∈ N, |(wt p ω e v : ℤ) - wt p ω' e v|)
theorem w442408 : w322081 N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hb⟩ := w946338.w831618 ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto_of_tendsto' (w422891 N ω)
    (tendsto_finsetSum N fun v _ => w946338.w730517 ω v) fun e => ?_
  rw [w946338.w746312 (hb e), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (w946338.w654653 e).le
  exact_mod_cast w946338.w210428 (wt p ω e) N (F e) (G e)
theorem w605177 : w322081 N (fun v => p * ω v) = p * w322081 N ω ∧
    (0 < w322081 N ω → w827764 N (fun v => p * ω v) = w827764 N ω) := by
  have h1 : (w322081 N (fun v => p * ω v) : ℝ) = p * w322081 N ω := by
    refine tendsto_nhds_unique (w422891 N _)
      ((((w422891 N ω).comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_)
    simp only [Function.comp_apply, w946338.w554654, pow_succ']
    rw [mul_div_assoc', mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]
  refine ⟨by exact_mod_cast h1, fun h0 => ?_⟩
  obtain ⟨F, G, hb⟩ := w946338.w831618 ω N
  have hb1 : ∀ e, w912014 (wt p (fun v => p * ω v) e) N (F (e + 1)) (G (e + 1)) := fun e => by
    rw [w946338.w554654]; exact hb (e + 1)
  have hpos : 0 < w322081 N (fun v => p * ω v) := by
    rw [← NNReal.coe_pos, h1]
    exact mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (NNReal.coe_pos.2 h0)
  obtain ⟨e, he1, w441559⟩ := (((w170236 N _ (F <| · + 1) (G <| · + 1) hb1).2 hpos).and
    ((tendsto_add_atTop_nat 1).eventually ((w170236 N ω F G hb).2 h0))).exists
  exact he1.symm.trans w441559
end Real
end w357961.w080701
