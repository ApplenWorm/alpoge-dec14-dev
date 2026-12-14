module

public import P.M34018
public import P.M90542
public import P.M40575

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w086414

def w499190 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω / 2⌋₊

theorem w700951 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : wt p (fun _ => ω) e = fun _ => w499190 p ω e := rfl

theorem w803497 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : Even (w499190 p ω e) := even_two_mul _

theorem w912113 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (w499190 p ω e : ℝ) ≤ p ^ e * ω := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [w499190]
  push_cast at h ⊢
  linarith

theorem w717484 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < w499190 p ω e + 2 := by
  have h : (((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [w499190]
  push_cast at h ⊢
  linarith

variable {p : ℕ} [Fact p.Prime]

theorem w071460 (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem w705962 (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem w206173 (ω : ℝ≥0) : Tendsto (fun e => (w499190 p ω e : ℝ) / (p : ℝ) ^ e) atTop (𝓝 ω) := by
  have w800715 : Tendsto (fun e : ℕ => (ω : ℝ) - 2 / (p : ℝ) ^ e) atTop (𝓝 ω) := by
    simpa using (w705962 (p := p) 2).const_sub (ω : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le w800715 tendsto_const_nhds (fun e => ?_) fun e => ?_
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (w071460 e)]
    linarith [w717484 p ω e]
  · rw [div_le_iff₀ (w071460 e)]
    linarith [w912113 p ω e]

variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

theorem w831618 : ∃ f g : ℕ → (ZMod p)[X], ∀ e, w912014 (fun _ => w499190 p ω e) N (f e) (g e) := by
  choose f g h using fun e => w686564 (fun _ => w499190 p ω e) (fun _ => w803497 p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩

theorem w485857 {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (w203314 (fun _ => w499190 p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (w964486 N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := w831618 N ω
  have hb : Tendsto (fun e : ℕ => b + c / (p : ℝ) ^ e) atTop (𝓝 b) := by
    simpa using (w705962 (p := p) c).const_add b
  refine le_of_tendsto_of_tendsto' (w170236 N (fun _ => ω) f g hfg).1 hb fun e => ?_
  rw [div_le_iff₀ (w071460 e), add_mul, div_mul_cancel₀ _ (w071460 e).ne']
  exact h e _ _ (hfg e).1

theorem w613601 (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (w964486 N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ v054334 N ω = id := by
  have w107972 : w689577 (1 : (ZMod p)[X]) X = id := by simpa using w901424 (p := p) 0
  rw [← w107972]
  refine w520088 N (fun _ => ω) isCoprime_one_left h ?_
  have hl := w206173 (p := p) ω
  refine (((hl.min (hl.const_sub 2)).const_mul (N.card : ℝ)).sub_const 2).congr fun e => ?_
  have hq := w071460 (p := p) e
  rw [w700951, map_one, expand_X, w551972]
  push_cast
  rw [sub_div, mul_div_assoc, ← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']

theorem w952449 : Continuous fun ω : ℝ≥0 => (w964486 N ω : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := N.card) fun x y => ?_).continuous
  simpa [Real.dist_eq, NNReal.dist_eq] using w780836 N (fun _ => x) fun _ => y

theorem w922319 {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (w964486 N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have w005232 : IsClosed {x : ℝ≥0 | (w964486 N x : ℝ) = N.card * min (x : ℝ) (2 - x) - 2} :=
    isClosed_eq (w952449 N) (by fun_prop)
  rw [← closure_Ioo huv.ne] at hω
  exact w005232.closure_subset_iff.2 (fun x hx => (w613601 N x (h x hx)).1) hω

theorem w491285 (h2 : N.card = 2) : (w964486 N ω : ℝ) = 0 := by
  refine le_antisymm (w485857 N ω (c := 0) fun e f g h => ?_) (NNReal.coe_nonneg _)
  have := w147958 (w499190 p ω e) h2 h
  simpa using this

theorem w357106 (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (w964486 N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  have hk : (2 : ℝ) ≤ N.card := h₁.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂')
  rcases hk.eq_or_lt with hk | hk
  · rw [w491285 N ω (by exact_mod_cast hk.symm)]
    rw [← hk] at h₁ ⊢
    linarith
  have w532320 : (0 : ℝ) < N.card := by linarith
  have huv : (2 / N.card : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    rwa [div_lt_one w532320]
  have hu : (2 / N.card : ℝ≥0) ≤ ω := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rwa [div_le_iff₀' w532320]
  rw [w922319 N ω huv (fun x hx => ?_) ⟨hu, h₂⟩, min_eq_left (by linarith)]
  have hx₁ : ((2 / N.card : ℝ≥0) : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < 1 := hx.2
  push_cast at hx₁
  rw [div_lt_iff₀' w532320] at hx₁
  rw [min_eq_left (by linarith)]
  linarith

theorem w355218 (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) : (w964486 N ω : ℝ) = 4 - 3 * ω := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv : (1 : ℝ≥0) < 4 / 3 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have w573381 : ω ≤ 4 / 3 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [w922319 N ω huv (fun x hx => ?_) ⟨h₁, w573381⟩, min_eq_right (by linarith), h3]
  · push_cast
    ring
  have hx₁ : (1 : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < (4 / 3 : ℝ≥0) := hx.2
  push_cast at hx₂
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith

theorem w423292 (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) {e j : ℕ}
    (hj : 2 * p ^ j < 3 * w499190 p ω e) : 4 * (p : ℝ) ^ j - 3 * w499190 p ω e ≤ 6 := by
  have hq := w071460 (p := p) e
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj' : 2 * (p : ℝ) ^ j < 3 * w499190 p ω e := by exact_mod_cast hj
  have hw := h (j - e)
  rw [zpow_sub₀ hp, zpow_natCast, zpow_natCast, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hq,
    lt_div_iff₀ hq, not_and, not_lt] at hw
  have := hw (by linarith [w912113 p ω e])
  linarith [w717484 p ω e]

theorem w922103 (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) : (w964486 N ω : ℝ) ≤ 3 * ω / 5 := by
  refine w485857 N ω (c := 6) fun e f g hfg => ?_
  have hle := w912113 p ω e
  rcases w473579 (w499190 p ω e) h3 hfg with hb | ⟨j, rfl, hj, -⟩
  · have : 5 * (w203314 (fun _ => w499190 p ω e) N f g : ℝ) ≤ 3 * w499190 p ω e := by exact_mod_cast hb
    linarith
  · have hb := (w156297 (w499190 p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have hb' : (w203314 (fun _ => w499190 p ω e) N f (f * X ^ p ^ j) : ℝ) ≤ 4 * (p : ℝ) ^ j - 3 * w499190 p ω e := by
      exact_mod_cast hb
    have h0 : 0 ≤ 3 * (ω : ℝ) / 5 * p ^ e := by positivity
    linarith [w423292 ω h hj]

theorem w876516 (h : 0 < w964486 N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < w203314 (fun _ => a) N f g ∧ w689577 f g = v054334 N ω := by
  obtain ⟨f, g, hfg⟩ := w831618 N ω
  obtain ⟨hlim, w107972⟩ := w170236 N (fun _ => ω) f g hfg
  have hpos := hlim.eventually (lt_mem_nhds (show (0 : ℝ) < w964486 N ω from h))
  obtain ⟨e, he₁, he₂⟩ := (hpos.and (w107972 h)).exists
  refine ⟨w499190 p ω e, f e, g e, w803497 p ω e, (hfg e).1, ?_, he₂⟩
  exact_mod_cast (div_pos_iff_of_pos_right (w071460 e)).1 he₁

end w357961.w080701.w086414
