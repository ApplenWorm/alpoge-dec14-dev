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
  have h := NNReal.coe_le_coe.2 (Nat.floor_le (a := (p : ℝ≥0) ^ e * ω / 2) (by positivity))
  push_cast at h
  unfold w499190
  push_cast
  linarith

theorem w717484 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < w499190 p ω e + 2 := by
  have h := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω / 2))
  push_cast at h
  unfold w499190
  push_cast
  linarith

variable {p : ℕ} [Fact p.Prime]

theorem w071460 (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem w705962 (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem w206173 (ω : ℝ≥0) : Tendsto (fun e => (w499190 p ω e : ℝ) / (p : ℝ) ^ e) atTop (𝓝 ω) := by
  have hl : Tendsto (fun e : ℕ => (ω : ℝ) - 2 / (p : ℝ) ^ e) atTop (𝓝 ω) := by
    simpa using (tendsto_const_nhds (x := (ω : ℝ))).sub (w705962 (p := p) 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun e => ?_) (fun e => ?_)
  · have hp := w071460 (p := p) e
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [w717484 p ω e]
  · rw [div_le_iff₀ (w071460 e)]
    linarith [w912113 p ω e]

variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

theorem w831618 : ∃ f g : ℕ → (ZMod p)[X], ∀ e, w912014 (fun _ => w499190 p ω e) N (f e) (g e) := by
  choose f g h using fun e => w686564 (fun _ => w499190 p ω e) (fun _ => w803497 p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩

private theorem w269365 {f g : ℕ → (ZMod p)[X]} (h : ∀ e, w912014 (fun _ => w499190 p ω e) N (f e) (g e)) :
    Tendsto (fun e => (w203314 (fun _ => w499190 p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (w964486 N ω)) ∧
      (0 < w964486 N ω → ∀ᶠ e in atTop, w689577 (f e) (g e) = v054334 N ω) := by
  simpa only [w700951] using w170236 N (fun _ => ω) f g fun e => by
    rw [w700951]
    exact h e

theorem w485857 {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (w203314 (fun _ => w499190 p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (w964486 N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := w831618 N ω
  have hu : Tendsto (fun e : ℕ => b + c / (p : ℝ) ^ e) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.add (w705962 (p := p) c)
  refine le_of_tendsto_of_tendsto' (w269365 N ω hfg).1 hu fun e => ?_
  have hp := w071460 (p := p) e
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith [h e (f e) (g e) (hfg e).1]

theorem w613601 (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (w964486 N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ v054334 N ω = id := by
  have key : ∀ e : ℕ,
      (w203314 (wt p (fun _ => ω) e) N (expand _ (p ^ e) (1 : (ZMod p)[X]))
          (expand _ (p ^ e) X) : ℝ) / p ^ e =
        N.card * min ((w499190 p ω e : ℝ) / p ^ e) (2 - (w499190 p ω e : ℝ) / p ^ e) - 2 := fun e => by
    have hp := w071460 (p := p) e
    have h2 : (2 : ℝ) - w499190 p ω e / p ^ e = (2 * p ^ e - w499190 p ω e) / p ^ e := by field_simp
    rw [w700951, map_one, expand_X, w551972, h2, min_div_div_right hp.le]
    push_cast
    field_simp
  have hl := ((((w206173 (p := p) ω).min (tendsto_const_nhds.sub (w206173 ω))).const_mul
    (N.card : ℝ)).sub_const 2).congr fun e => (key e).symm
  have := w520088 N (fun _ => ω) (f := 1) (g := X) isCoprime_one_left h hl
  exact ⟨this.1, this.2.trans (by simpa using w901424 (p := p) 0)⟩

theorem w952449 : Continuous fun ω : ℝ≥0 => (w964486 N ω : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun x y => ?_).continuous
  rw [Real.dist_eq, NNReal.dist_eq]
  simpa [Finset.sum_const, nsmul_eq_mul] using w780836 N (fun _ => x) (fun _ => y)

theorem w922319 {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (w964486 N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have heq :
      Set.EqOn (fun x : ℝ≥0 => (w964486 N x : ℝ)) (fun x => N.card * min (x : ℝ) (2 - x) - 2)
          (Set.Ioo u v) :=
    fun x hx => (w613601 N x (h x hx)).1
  have hc := heq.closure (w952449 N)
    ((continuous_const.mul
      (NNReal.continuous_coe.min (continuous_const.sub NNReal.continuous_coe))).sub continuous_const)
  rw [closure_Ioo huv.ne] at hc
  exact hc hω

theorem w491285 (h2 : N.card = 2) : (w964486 N ω : ℝ) = 0 := by
  refine le_antisymm (w485857 N ω (b := 0) (c := 0) fun e f g hfg => ?_)
      (NNReal.coe_nonneg _)
  simpa using (Int.cast_le (R := ℝ)).2 (w147958 (w499190 p ω e) h2 hfg)

theorem w357106 (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (w964486 N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  have w038838 : (0 : ℝ) ≤ ω := ω.2
  rcases Nat.lt_or_ge N.card 3 with hc | hc
  · have hc' : (N.card : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hc
    have : 2 ≤ N.card := by exact_mod_cast (show (2 : ℝ) ≤ N.card by nlinarith)
    have h2 : N.card = 2 := by omega
    rw [h2] at h₁ ⊢
    rw [w491285 N ω h2]
    push_cast at h₁ ⊢
    linarith
  · have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast hc
    have hu1 : (2 / N.card : ℝ≥0) < 1 := by
      rw [← NNReal.coe_lt_coe]; push_cast; rw [div_lt_one (by linarith)]; linarith
    have hx : ∀ x ∈ Set.Ioo (2 / N.card : ℝ≥0) 1, 0 < N.card * min (x : ℝ) (2 - x) - 2 := by
      rintro x ⟨hx1, hx2⟩
      rw [← NNReal.coe_lt_coe] at hx1 hx2
      push_cast at hx1 hx2
      rw [div_lt_iff₀ (by linarith)] at hx1
      rw [min_eq_left (by linarith)]; linarith
    have hω : ω ∈ Set.Icc (2 / N.card : ℝ≥0) 1 := by
      refine ⟨?_, h₂⟩
      rw [← NNReal.coe_le_coe]; push_cast; rw [div_le_iff₀ (by linarith)]; linarith
    rw [w922319 N ω hu1 hx hω, min_eq_left (by linarith)]

theorem w355218 (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) : (w964486 N ω : ℝ) = 4 - 3 * ω := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv : (1 : ℝ≥0) < 4 / 3 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  have hx : ∀ x ∈ Set.Ioo (1 : ℝ≥0) (4 / 3), 0 < N.card * min (x : ℝ) (2 - x) - 2 := by
    rintro x ⟨hx1, hx2⟩
    rw [← NNReal.coe_lt_coe] at hx1 hx2
    push_cast at hx1 hx2
    rw [h3, min_eq_right (by linarith)]; push_cast; linarith
  have hω : ω ∈ Set.Icc (1 : ℝ≥0) (4 / 3) := by
    refine ⟨h₁, ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [w922319 N ω huv hx hω, h3, min_eq_right (by linarith)]
  push_cast
  ring

theorem w423292 (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) {e j : ℕ}
    (hj : 2 * p ^ j < 3 * w499190 p ω e) : 4 * (p : ℝ) ^ j - 3 * w499190 p ω e ≤ 6 := by
  have hpe := w071460 (p := p) e
  have hj' : 2 * (p : ℝ) ^ j < 3 * w499190 p ω e := by exact_mod_cast hj
  have h1 := w912113 p ω e
  have h2 := w717484 p ω e
  by_contra hc
  refine h ((j : ℤ) - e) ?_
  rw [zpow_sub₀ (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne', zpow_natCast, zpow_natCast,
    ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hpe, lt_div_iff₀ hpe]
  constructor <;> nlinarith

theorem w922103 (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) : (w964486 N ω : ℝ) ≤ 3 * ω / 5 := by
  refine w485857 N ω (c := 6) fun e f g hfg => ?_
  have hL := w912113 p ω e
  have h0 : (0 : ℝ) ≤ 3 * ω / 5 * p ^ e := by positivity
  rcases w473579 (w499190 p ω e) h3 hfg with h5 | ⟨j, rfl, hj, -⟩
  · have : (5 : ℝ) * w203314 (fun _ => w499190 p ω e) N f g ≤ 3 * w499190 p ω e := by exact_mod_cast h5
    nlinarith
  · have ht :=
      (w156297 (w499190 p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have : (w203314 (fun _ => w499190 p ω e) N f (f * X ^ p ^ j) : ℝ)
        ≤ 4 * (p : ℝ) ^ j - 3 * w499190 p ω e := by
      exact_mod_cast ht
    linarith [w423292 ω h hj]

theorem w876516 (h : 0 < w964486 N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < w203314 (fun _ => a) N f g ∧ w689577 f g = v054334 N ω := by
  obtain ⟨f, g, hfg⟩ := w831618 N ω
  obtain ⟨ht, w573381⟩ := w269365 N ω hfg
  obtain ⟨e, he, w806057⟩ := ((ht.eventually_const_lt (NNReal.coe_pos.2 h)).and (w573381 h)).exists
  refine ⟨w499190 p ω e, f e, g e, w803497 p ω e, (hfg e).1, ?_, w806057⟩
  exact_mod_cast (div_pos_iff_of_pos_right (w071460 e)).1 he

end w357961.w080701.w086414
