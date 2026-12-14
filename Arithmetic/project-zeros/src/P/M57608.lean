module
public import P.M34018
public import P.M21198

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w357961 w357961.w080701 w357961.w080701.w086414

namespace w048901

theorem w580849 (a b : ℤ) : min a (2 * b - a) ≤ b := by
  rcases le_total a b with h | h
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (by linarith)

section Field

variable {k : Type} [Field k]

theorem w075030 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    w203314 a N f g ≤ ∑ v ∈ N, (a v : ℤ) - 2 * (w555703 f g : ℤ) := by
  have h : ∑ v ∈ N, w161648 (a v) v v f g ≤ ∑ v ∈ N, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => w534092 (a v) v v f g
  show ∑ v ∈ N, w161648 (a v) (id v) (id v) f g - 2 * (w555703 f g : ℤ) ≤ _
  exact sub_le_sub_right h _

theorem w761043 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) :
    ∃ f g : k[X], w912014 a N f g := by
  classical
  obtain ⟨m, ⟨f, g, hfg, rfl⟩, hm⟩ :=
    Int.exists_greatest_of_bdd (P := fun z => ∃ f g : k[X], IsCoprime f g ∧ w203314 a N f g = z)
      ⟨∑ v ∈ N, (a v : ℤ), by
        rintro z ⟨f, g, -, rfl⟩
        have h1 := w075030 a N f g
        have h2 : (0 : ℤ) ≤ (w555703 f g : ℤ) := by positivity
        linarith⟩
      ⟨_, 1, 0, isCoprime_one_left, rfl⟩
  exact ⟨f, g, hfg, fun f' g' h' => hm _ ⟨f', g', h', rfl⟩⟩

theorem w613930 (a : OnePoint k → ℕ) {N : Finset (OnePoint k)} (hN : N.Nonempty)
    {f g : k[X]} (h : IsCoprime f g) (hD : w555703 f g = 0) :
    ∃ v ∈ N, w203314 a N f g ≤ 2 * (a v : ℤ) - ∑ u ∈ N, (a u : ℤ) := by
  classical
  have w713276 : ∀ u, w465446 u f g ≠ 0 → w161648 (a u) u u f g ≤ -(a u : ℤ) := by
    intro u hu
    rw [w644978 _ _ _ hu]
    have h1 := w920478 hu (w401240 u f g) u
    have h2 : (w698702 u (w555703 f g) (w465446 u f g) : ℤ) ≤ 0 := by
      have : w698702 u (w555703 f g) (w465446 u f g) = 0 := by omega
      rw [this]; rfl
    exact min_le_of_right_le (by linarith)
  have w328243 : w203314 a N f g = ∑ u ∈ N, w161648 (a u) u u f g := by
    show ∑ u ∈ N, w161648 (a u) (id u) (id u) f g - 2 * (w555703 f g : ℤ) = _
    rw [hD]; simp
  by_cases hz : ∃ v ∈ N, w465446 v f g = 0
  · obtain ⟨v, w573381, w961853⟩ := hz
    refine ⟨v, w573381, ?_⟩
    rw [w328243]
    have hs : ∑ u ∈ N, w161648 (a u) u u f g ≤
        ∑ u ∈ N, ((if u = v then 2 * (a u : ℤ) else 0) - (a u : ℤ)) := by
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs with huv
      · have := w534092 (a u) u u f g
        linarith
      · have := w713276 u fun h0 => huv (w917921 h h0 w961853)
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos w573381] at hs
    exact hs
  · push_neg at hz
    obtain ⟨v, w573381⟩ := hN
    refine ⟨v, w573381, ?_⟩
    rw [w328243]
    have hs : ∑ u ∈ N, w161648 (a u) u u f g ≤ ∑ u ∈ N, -(a u : ℤ) :=
      Finset.sum_le_sum fun u hu => w713276 u (hz u hu)
    rw [Finset.sum_neg_distrib] at hs
    have : (0 : ℤ) ≤ a v := Int.natCast_nonneg _
    linarith

end Field

variable {p : ℕ} [Fact p.Prime]

theorem w709239 (a : OnePoint (ZMod p) → ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3)
    {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : w555703 f g ≠ 0) :
    ∃ i : ℕ, w203314 a N f g ≤ (p : ℤ) ^ i ∧ w203314 a N f g ≤ ∑ v ∈ N, (a v : ℤ) - 2 * (p : ℤ) ^ i := by
  classical
  have hl : ∀ v, w465446 v f g ≠ 0 := fun v h0 => hD (w653478 h h0)
  have w328243 : w203314 a N f g = ∑ v ∈ N, min (a v : ℤ) (2 * (w698702 v (w555703 f g) (w465446 v f g) : ℤ) - a v) -
      2 * (w555703 f g : ℤ) := by
    show ∑ v ∈ N, w161648 (a v) (id v) (id v) f g - 2 * (w555703 f g : ℤ) = _
    congr 1
    exact Finset.sum_congr rfl fun v _ => w644978 _ _ _ (hl v)
  rw [w328243]
  obtain ⟨i, f₀, g₀, rfl, rfl, hc, hW⟩ := w611715 h hD
  have w341762 : w555703 f₀ g₀ ≠ 0 := by
    intro h0; apply hD; rw [w352805, h0, mul_zero]
  refine ⟨i, ?_⟩
  simp_rw [w748946 hc w341762 i, w352805]
  have w051453 := w715205 hW N
  rw [h3] at w051453
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  simp only [Finset.sum_insert (show x ∉ ({y, z} : Finset _) by simp [hxy, hxz]),
    Finset.sum_insert (show y ∉ ({z} : Finset _) by simp [hyz]), Finset.sum_singleton] at w051453 ⊢
  push_cast
  have w190203 : (0 : ℤ) ≤ (p : ℤ) ^ i := by positivity
  generalize w698702 x (w555703 f₀ g₀) (w465446 x f₀ g₀) = o₁ at w051453 ⊢
  generalize w698702 y (w555703 f₀ g₀) (w465446 y f₀ g₀) = o₂ at w051453 ⊢
  generalize w698702 z (w555703 f₀ g₀) (w465446 z f₀ g₀) = w165681 at w051453 ⊢
  generalize w555703 f₀ g₀ = D at w051453 w341762 ⊢
  generalize (p : ℤ) ^ i = q at w190203 ⊢
  have hs : (o₁ : ℤ) + o₂ + w165681 ≤ 2 * D + 1 := by omega
  have hD1 : (1 : ℤ) ≤ D := by omega
  have hqs := mul_le_mul_of_nonneg_left hs w190203
  have w814094 := mul_le_mul_of_nonneg_left hD1 w190203
  have m₁ := w580849 (a x : ℤ) (q * o₁)
  have m₂ := w580849 (a y : ℤ) (q * o₂)
  have m₃ := w580849 (a z : ℤ) (q * w165681)
  have n₁ := min_le_left (a x : ℤ) (2 * (q * o₁) - a x)
  have n₂ := min_le_left (a y : ℤ) (2 * (q * o₂) - a y)
  have n₃ := min_le_left (a z : ℤ) (2 * (q * w165681) - a z)
  constructor <;> nlinarith

theorem w185683 {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) {ω : OnePoint (ZMod p) → ℝ≥0}
    (hsum : ∑ v ∈ N, ω v ≤ 1) (w631905 : ∀ v ∈ N, 2 * ω v ≤ ∑ u ∈ N, ω u) (e : ℕ) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) : (w203314 (wt p ω e) N f g : ℝ) ≤ 1 / p * (p : ℝ) ^ e + 6 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
  have w055743 : 0 ≤ 1 / (p : ℝ) * (p : ℝ) ^ e := by positivity
  have w591984 : ∑ v ∈ N, (ω v : ℝ) ≤ 1 := by exact_mod_cast hsum
  have w974735 : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => w912113 p (ω v) e
  have hlo : (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) + 6 := by
    have hs : ∑ v ∈ N, (p : ℝ) ^ e * (ω v : ℝ) ≤ ∑ v ∈ N, ((wt p ω e v : ℝ) + 2) :=
      Finset.sum_le_sum fun v _ => (w717484 p (ω v) e).le
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hN] at hs
    norm_num at hs
    linarith
  by_cases hD : w555703 f g = 0
  · obtain ⟨v, w573381, hle⟩ :=
      w613930 (wt p ω e) (Finset.card_pos.mp (by rw [hN]; norm_num)) h hD
    have w001909 : (w203314 (wt p ω e) N f g : ℝ) ≤ 2 * (wt p ω e v : ℝ) - ∑ u ∈ N, (wt p ω e u : ℝ) := by
      exact_mod_cast hle
    have hv1 : (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ω v := w912113 p (ω v) e
    have ht : 2 * (ω v : ℝ) ≤ ∑ u ∈ N, (ω u : ℝ) := by exact_mod_cast w631905 v w573381
    have ht' := mul_le_mul_of_nonneg_left ht hpe.le
    linarith
  · obtain ⟨i, h1, h2⟩ := w709239 (wt p ω e) hN h hD
    have w993560 : (w203314 (wt p ω e) N f g : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast h1
    have w132534 : (w203314 (wt p ω e) N f g : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) - 2 * (p : ℝ) ^ i := by
      exact_mod_cast h2
    rcases lt_or_ge i e with hi | hi
    · have hpi : (p : ℝ) ^ i * p ≤ (p : ℝ) ^ e := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
      have h3 : (p : ℝ) ^ i ≤ 1 / p * (p : ℝ) ^ e := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]; linarith
      linarith
    · have hpi : (p : ℝ) ^ e ≤ (p : ℝ) ^ i := pow_le_pow_right₀ hp1 hi
      have h3 := mul_le_mul_of_nonneg_left w591984 hpe.le
      linarith

end w048901

open w048901

variable {p : ℕ} [Fact p.Prime]

theorem w571074 (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    {ω : OnePoint (ZMod p) → ℝ≥0} (hsum : ∑ v ∈ N, ω v ≤ 1) (w631905 : ∀ v ∈ N, 2 * ω v ≤ ∑ u ∈ N, ω u) :
    (w322081 N ω : ℝ) ≤ 1 / p := by
  have w113067 : ∀ e, ∃ f g : (ZMod p)[X], w912014 (wt p ω e) N f g := fun e => w761043 _ N
  choose f g hfg using w113067
  have hlim := (w170236 N ω f g hfg).1
  have hR : Tendsto (fun e : ℕ => 1 / (p : ℝ) + 6 / (p : ℝ) ^ e) atTop (𝓝 (1 / (p : ℝ))) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => 1 / (p : ℝ)) atTop (𝓝 (1 / (p : ℝ)))).add
      (w705962 (p := p) 6)
    rwa [add_zero] at this
  refine le_of_tendsto_of_tendsto' hlim hR fun e => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
  have hb := w185683 hN hsum w631905 e (hfg e).1
  rw [div_le_iff₀ hpe, add_mul, div_mul_cancel₀ (6 : ℝ) hpe.ne']
  linarith

end w920300.Filter
