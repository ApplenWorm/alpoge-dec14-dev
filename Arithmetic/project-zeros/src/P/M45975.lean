module
public import P.M49675

@[expose] public section

open Polynomial Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w883580.v589840
open w357961 w357961.w080701

variable {p : ℕ} [Fact p.Prime]

def w387250 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  ∑ v ∈ N, (2 * min (ω v : ℝ) 1 - ω v) - 2

theorem w123757 : w555703 (1 : (ZMod p)[X]) X = 1 := by
  simp [w555703]

theorem w340998 (v : OnePoint (ZMod p)) : w698702 v 1 (w465446 v (1 : (ZMod p)[X]) X) = 1 := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe c => simp [rootMultiplicity_X_sub_C_self]

theorem w572880 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (e : ℕ) :
    w203314 a N (1 ^ p ^ e) (X ^ p ^ e) = ∑ v ∈ N, min (a v : ℤ) (2 * p ^ e - a v) - 2 * p ^ e := by
  have hc : IsCoprime (1 : (ZMod p)[X]) X := isCoprime_one_left
  have hD : w555703 (1 : (ZMod p)[X]) X ≠ 0 := by rw [w123757]; exact one_ne_zero
  have w795580 : w555703 ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) = p ^ e := by
    rw [w086414.w352805, w123757, mul_one]
  have hl : ∀ v : OnePoint (ZMod p), w465446 v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) ≠ 0 := by
    intro v h0
    have := w086414.w653478 (hc.pow (m := p ^ e) (n := p ^ e)) h0
    rw [w795580] at this
    exact pow_ne_zero e (Fact.out : p.Prime).ne_zero this
  have w472461 : ∀ v : OnePoint (ZMod p),
      w698702 v (p ^ e) (w465446 v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e)) = p ^ e := by
    intro v
    have h := w086414.w748946 hc hD e v
    rw [w795580, w123757, w340998, mul_one] at h
    exact h
  simp only [w203314, w057002, id]
  rw [Finset.sum_congr rfl fun v _ => w086414.w644978 (a v) v v (hl v)]
  rw [w795580]
  simp only [w472461]
  push_cast
  ring

theorem w891175 (w : ℝ) : min w (2 - w) = 2 * min w 1 - w := by
  rcases le_total w 1 with h | h
  · rw [min_eq_left (by linarith), min_eq_left h]; ring
  · rw [min_eq_right (by linarith), min_eq_right h]; ring

variable (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)

theorem w489562 :
    Tendsto (fun e => (w203314 (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) atTop
      (𝓝 (w387250 N ω)) := by
  have w990265 : (fun e => (w203314 (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) =
      fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2 := by
    funext e
    have hq : (0 : ℝ) < (p : ℝ) ^ e := w946338.w654653 e
    rw [map_one, expand_X, ← one_pow (p ^ e), w572880]
    push_cast
    rw [sub_div, Finset.sum_div, mul_div_cancel_right₀ _ hq.ne']
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']
  rw [w990265]
  have h : Tendsto (fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2) atTop
      (𝓝 (∑ v ∈ N, min (ω v : ℝ) (2 - ω v) - 2)) :=
    (tendsto_finsetSum _ fun v _ =>
      (w946338.w730517 ω v).min (tendsto_const_nhds.sub (w946338.w730517 ω v))).sub_const 2
  simpa only [w387250, w891175] using h

theorem w372636 (h : 0 < w387250 N ω) : (w322081 N ω : ℝ) = w387250 N ω ∧ w827764 N ω = id := by
  obtain ⟨h1, h2⟩ := w520088 N ω (isCoprime_one_left : IsCoprime (1 : (ZMod p)[X]) X) h
    (w489562 N ω)
  refine ⟨h1, ?_⟩
  rw [h2]
  simpa using (w086414.w901424 (p := p) 0)

theorem w707304 : max (w387250 N ω) 0 ≤ w322081 N ω := by
  by_cases h : 0 < w387250 N ω
  · rw [max_eq_left h.le]
    exact (w372636 N ω h).1.symm.le
  · exact max_le (le_trans (not_lt.1 h) (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _)

open Classical in
theorem w816037 (h : 0 < w322081 N ω) :
    (w322081 N ω : ℝ) ≤ ∑ v ∈ N with w827764 N ω v = v, (ω v : ℝ) - ∑ v ∈ N with w827764 N ω v ≠ v, (ω v : ℝ) := by
  obtain ⟨F, G, hFG⟩ := w946338.w831618 ω N
  obtain ⟨hlim, w000881⟩ := w170236 N ω F G hFG
  have hR : Tendsto (fun e => ∑ v ∈ N with w827764 N ω v = v, (wt p ω e v : ℝ) / p ^ e -
      ∑ v ∈ N with w827764 N ω v ≠ v, (wt p ω e v : ℝ) / p ^ e) atTop
      (𝓝 (∑ v ∈ N with w827764 N ω v = v, (ω v : ℝ) - ∑ v ∈ N with w827764 N ω v ≠ v, (ω v : ℝ))) :=
    (tendsto_finsetSum _ fun v _ => w946338.w730517 ω v).sub
      (tendsto_finsetSum _ fun v _ => w946338.w730517 ω v)
  refine le_of_tendsto_of_tendsto hlim hR ?_
  filter_upwards [w000881 h] with e he
  have hq : (0 : ℝ) < (p : ℝ) ^ e := w946338.w654653 e
  have hle := w529419 (wt p ω e) N (hFG e).1
  rw [he] at hle
  have w512847 : w203314 (wt p ω e) N (F e) (G e) ≤
      ∑ v ∈ N with w827764 N ω v = v, (wt p ω e v : ℤ) - ∑ v ∈ N with w827764 N ω v ≠ v, (wt p ω e v : ℤ) := by
    have h0 : (0 : ℤ) ≤ 2 * w555703 (F e) (G e) := by positivity
    linarith
  have hle' : (w203314 (wt p ω e) N (F e) (G e) : ℝ) ≤
      ∑ v ∈ N with w827764 N ω v = v, (wt p ω e v : ℝ) - ∑ v ∈ N with w827764 N ω v ≠ v, (wt p ω e v : ℝ) := by
    exact_mod_cast w512847
  rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div]
  exact div_le_div_of_nonneg_right hle' hq.le

open Classical in
theorem w941304 (h : 0 < w322081 N ω) :
    ∑ v ∈ N, (ω v : ℝ) ≤ 2 * ∑ v ∈ N with w827764 N ω v = v, (ω v : ℝ) := by
  have h1 := w816037 N ω h
  have h2 := Finset.sum_filter_add_sum_filter_not N (fun v => w827764 N ω v = v) fun v => (ω v : ℝ)
  have h3 : (0 : ℝ) < w322081 N ω := h
  linarith

open Classical in
theorem w527945 :
    w322081 Finset.univ (fun v => if v ∈ N then ω v else 0) = w322081 N ω ∧
      (0 < w322081 N ω → w827764 Finset.univ (fun v => if v ∈ N then ω v else 0) = w827764 N ω) := by
  set ω' : OnePoint (ZMod p) → ℝ≥0 := fun v => if v ∈ N then ω v else 0 with w399353
  have w328243 : ∀ e (f g : (ZMod p)[X]), w203314 (wt p ω' e) Finset.univ f g = w203314 (wt p ω e) N f g := by
    intro e f g
    simp only [w203314, w057002, id]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ N)]
    · refine Finset.sum_congr rfl fun v w573381 => ?_
      simp [w399353, wt, w573381]
    · intro v _ w573381
      have h0 : wt p ω' e v = 0 := by simp [w399353, wt, w573381]
      rw [h0, w161648]
      split_ifs
      · simp
      · simp only [Nat.cast_zero, sub_zero]
        exact min_eq_left (by positivity)
  have w113067 : ∀ e (f g : (ZMod p)[X]), w912014 (wt p ω' e) Finset.univ f g ↔ w912014 (wt p ω e) N f g := by
    intro e f g
    simp only [w912014, w328243]
  obtain ⟨F, G, hFG⟩ := w946338.w831618 ω N
  have w259076 : ∀ e, w912014 (wt p ω' e) Finset.univ (F e) (G e) := fun e => (w113067 e _ _).2 (hFG e)
  obtain ⟨hl, w573381⟩ := w170236 N ω F G hFG
  obtain ⟨hl', hv'⟩ := w170236 Finset.univ ω' F G w259076
  simp only [w328243] at hl'
  have heq : w322081 Finset.univ ω' = w322081 N ω := NNReal.coe_injective (tendsto_nhds_unique hl' hl)
  refine ⟨heq, fun h => ?_⟩
  obtain ⟨e, he, w681963⟩ := ((w573381 h).and (hv' (by rw [heq]; exact h))).exists
  exact w681963.symm.trans he

open Classical in
theorem w545431 (w976298 : ∑ v ∈ N, (ω v : ℝ) ≤ 2 * p) {x : ℝ} (hx : 0 < x)
    (hδ : max x (max ((N.card : ℝ) / p) (w387250 N ω)) < w322081 N ω) :
    ((Finset.univ.filter fun v => w827764 N ω v = v).card : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) + 1 := by
  obtain ⟨F, G, hFG⟩ := w946338.w831618 ω N
  obtain ⟨hlim, w000881⟩ := w170236 N ω F G hFG
  obtain ⟨hx', w220781⟩ := max_lt_iff.1 hδ
  obtain ⟨hk', w759487⟩ := max_lt_iff.1 w220781
  have w082940 : 0 < w322081 N ω := NNReal.coe_pos.1 (hx.trans hx')
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e1 := hlim.eventually (lt_mem_nhds hx')
  have e2 := hlim.eventually (lt_mem_nhds hk')
  have hT : Tendsto (fun e : ℕ => w387250 N ω + 2 * (N.card : ℝ) / (p : ℝ) ^ e) atTop (𝓝 (w387250 N ω)) := by
    simpa using tendsto_const_nhds.add (w946338.w705962 (p := p) (2 * (N.card : ℝ)))
  have w694113 := (hlim.sub hT).eventually (lt_mem_nhds (sub_pos.2 w759487))
  obtain ⟨e, h1, h2, h3, h4⟩ := (e1.and (e2.and (w694113.and (w000881 w082940)))).exists
  rw [← h4]
  have w977972 := sub_pos.1 h3
  have hc := (hFG e).1
  have hq : (0 : ℝ) < (p : ℝ) ^ e := w946338.w654653 e
  have w328243 : (0 : ℝ) < w203314 (wt p ω e) N (F e) (G e) := (div_pos_iff_of_pos_right hq).1 (hx.trans h1)
  have w286259 : 0 ≤ ∑ v ∈ N, (ω v : ℝ) := Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  have hsum : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := w946338.w569586 ω e v
    rw [div_le_iff₀ hq] at this
    linarith
  have w221876 : 0 ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) := by positivity
  by_cases hD : w555703 (F e) (G e) = 0
  · have hfix := w135793 Finset.univ hc (w166091 hc hD)
    rw [hD] at hfix
    have : ((Finset.univ.filter fun v => w689577 (F e) (G e) v = v).card : ℝ) ≤ 1 := by exact_mod_cast hfix
    linarith
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, w341762, -, w107972, -⟩ := w676938 hc hD
  have c1 := w919084 (wt p ω e) N (r := r) hc₀ hW
  have c2 := w174224 (wt p ω e) N r f₀ g₀
  rw [← hf, ← hg] at c1 c2
  have w306810 : (w203314 (wt p ω e) N (F e) (G e) : ℝ) ≤ ((N.card : ℝ) - 2) * (p : ℝ) ^ r := by exact_mod_cast c1
  have w895170 : (w203314 (wt p ω e) N (F e) (G e) : ℝ) ≤
      ∑ v ∈ N, (wt p ω e v : ℝ) - 2 * (p : ℝ) ^ r * w555703 f₀ g₀ := by exact_mod_cast c2
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rw [w107972]
  by_cases hX : g₀ = f₀ * X
  · exfalso
    have hc1 : IsCoprime f₀ (f₀ * X ^ 1) := by rw [pow_one, ← hX]; exact hc₀
    have hD1 : w555703 f₀ g₀ = 1 := by
      have := w086414.w178488 hc1
      rw [pow_one, ← hX] at this
      exact this
    rw [hD1, Nat.cast_one, mul_one] at w895170
    have hmul : (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ (p : ℝ) ^ e * (2 * p) := mul_le_mul_of_nonneg_left w976298 hq.le
    have hr1 : (p : ℝ) ^ r < (p : ℝ) ^ (e + 1) := by rw [pow_succ]; linarith
    have w326280 : p ^ r < p ^ (e + 1) := by exact_mod_cast hr1
    have w640889 : r ≤ e := by
      by_contra hlt
      exact absurd w326280 (not_lt.2 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show e + 1 ≤ r by omega)))
    have w053627 : (0 : ℝ) < N.card := by
      by_contra w532320
      have w037248 : (N.card : ℝ) ≤ 0 := not_lt.1 w532320
      nlinarith [hpr, w037248, w306810, w328243]
    have hA : (N.card : ℝ) / p * (p : ℝ) ^ e < w203314 (wt p ω e) N (F e) (G e) := (lt_div_iff₀ hq).1 h2
    have hB : (N.card : ℝ) * (p : ℝ) ^ e < (N.card : ℝ) * ((p : ℝ) ^ r * p) := by
      have h5 : (N.card : ℝ) / p * (p : ℝ) ^ e * p = (N.card : ℝ) * (p : ℝ) ^ e := by
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hp0.ne']
      have w911673 := mul_lt_mul_of_pos_right (hA.trans_le w306810) hp0
      nlinarith [h5, w911673, mul_pos hpr hp0]
    have w841737 : (p : ℝ) ^ e < (p : ℝ) ^ (r + 1) := by rw [pow_succ]; exact lt_of_mul_lt_mul_left hB w053627.le
    have w469278 : p ^ e < p ^ (r + 1) := by exact_mod_cast w841737
    have w584730 : e ≤ r := by
      by_contra hlt
      exact absurd w469278 (not_lt.2 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show r + 1 ≤ e by omega)))
    have w795422 : r = e := le_antisymm w640889 w584730
    have w915672 := w170188 (wt p ω e) N r hc₀ hD1
    rw [← hf, ← hg, w795422] at w915672
    have w688658 : (w203314 (wt p ω e) N (F e) (G e) : ℝ) ≤
        ∑ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) - 2 * (p : ℝ) ^ e := by exact_mod_cast w915672
    have hlip : ∀ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) ≤
        min ((p : ℝ) ^ e * ω v) (2 * (p : ℝ) ^ e - (p : ℝ) ^ e * ω v) + 2 := by
      intro v _
      have hu := w946338.w569586 ω e v
      have hl := w946338.w937049 ω e v
      rw [div_le_iff₀ hq] at hu
      rw [le_div_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne'] at hl
      rw [← min_add_add_right]
      exact le_min (le_trans (min_le_left _ _) (by linarith)) (le_trans (min_le_right _ _) (by linarith))
    have w604826 : (p : ℝ) ^ e * w387250 N ω =
        ∑ v ∈ N, min ((p : ℝ) ^ e * ω v) (2 * (p : ℝ) ^ e - (p : ℝ) ^ e * ω v) - 2 * (p : ℝ) ^ e := by
      rw [w387250, mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [← w891175, mul_min_of_nonneg _ _ hq.le]
        ring_nf
      · ring
    have w721173 := Finset.sum_le_sum hlip
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at w721173
    have w824128 : (p : ℝ) ^ e * w387250 N ω + 2 * N.card < w203314 (wt p ω e) N (F e) (G e) := by
      have := (lt_div_iff₀ hq).1 w977972
      rw [add_mul, div_mul_cancel₀ _ hq.ne'] at this
      linarith
    linarith
  · have hfix := w135793 Finset.univ hc₀ hX
    have w774790 : ((Finset.univ.filter fun v => w689577 f₀ g₀ v = v).card : ℝ) ≤ w555703 f₀ g₀ + 1 := by
      exact_mod_cast hfix
    have hA : 2 * (p : ℝ) ^ r * w555703 f₀ g₀ < (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by linarith
    have hB : x * (p : ℝ) ^ e < (N.card : ℝ) * (p : ℝ) ^ r := by
      have := (lt_div_iff₀ hq).1 h1
      nlinarith
    have hA' : x * (2 * (p : ℝ) ^ r * w555703 f₀ g₀) < x * ((p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ)) :=
      mul_lt_mul_of_pos_left hA hx
    have hB' : x * (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ (N.card : ℝ) * (p : ℝ) ^ r * ∑ v ∈ N, (ω v : ℝ) :=
      mul_le_mul_of_nonneg_right hB.le w286259
    have hC : (p : ℝ) ^ r * (2 * x * w555703 f₀ g₀) < (p : ℝ) ^ r * ((∑ v ∈ N, (ω v : ℝ)) * N.card) := by
      nlinarith
    have hD' := lt_of_mul_lt_mul_left hC hpr.le
    have hle : (w555703 f₀ g₀ : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith

theorem w930313 (hk : 2 ≤ N.card) (w : ℝ≥0) :
    (w964486 N w : ℝ) ≤ max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have w053627 : (2 : ℝ) ≤ N.card := by exact_mod_cast hk
  refine w086414.w485857 N w (c := 0) fun e f g hc => ?_
  rw [add_zero]
  have hq : (0 : ℝ) < (p : ℝ) ^ e := w946338.w654653 e
  have hm0 : 0 ≤ max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) :=
    le_max_of_le_right (div_nonneg (by linarith) hp0.le)
  by_cases hD : w555703 f g = 0
  · have h0 := w086414.w680902 (w086414.w499190 p w e) N hc hD
    have w918091 : (w203314 (fun _ => w086414.w499190 p w e) N f g : ℝ) ≤ ((2 : ℝ) - N.card) * w086414.w499190 p w e := by exact_mod_cast h0
    have h1 : ((2 : ℝ) - N.card) * w086414.w499190 p w e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    nlinarith [mul_nonneg hm0 hq.le]
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, w341762, -, -, -⟩ := w676938 hc hD
  subst hf hg
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rcases le_or_gt e r with w270717 | w270717
  · have c2 := w174224 (fun _ => w086414.w499190 p w e) N r f₀ g₀
    simp only [Finset.sum_const, nsmul_eq_mul] at c2
    have w895170 : (w203314 (fun _ => w086414.w499190 p w e) N (f₀ ^ p ^ r) (g₀ ^ p ^ r) : ℝ) ≤
        N.card * (w086414.w499190 p w e : ℝ) - 2 * (p : ℝ) ^ r * w555703 f₀ g₀ := by exact_mod_cast c2
    have hl := w086414.w912113 p w e
    have hA : (N.card : ℝ) * w086414.w499190 p w e ≤ N.card * ((p : ℝ) ^ e * w) :=
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    have hB : (p : ℝ) ^ e ≤ (p : ℝ) ^ r * w555703 f₀ g₀ := by
      calc (p : ℝ) ^ e ≤ (p : ℝ) ^ r := pow_le_pow_right₀ hp1 w270717
        _ = (p : ℝ) ^ r * 1 := (mul_one _).symm
        _ ≤ (p : ℝ) ^ r * w555703 f₀ g₀ := mul_le_mul_of_nonneg_left (by exact_mod_cast w341762) hpr.le
    have hC : (N.card * (w : ℝ) - 2) * (p : ℝ) ^ e ≤
        max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le
    nlinarith
  · have c1 := w919084 (fun _ => w086414.w499190 p w e) N (r := r) hc₀ hW
    have w306810 : (w203314 (fun _ => w086414.w499190 p w e) N (f₀ ^ p ^ r) (g₀ ^ p ^ r) : ℝ) ≤ ((N.card : ℝ) - 2) * (p : ℝ) ^ r := by
      exact_mod_cast c1
    have hpe : (p : ℝ) ^ r * p ≤ (p : ℝ) ^ e := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 w270717
    have hE : ((N.card : ℝ) - 2) * (p : ℝ) ^ r = ((N.card : ℝ) - 2) / p * ((p : ℝ) ^ r * p) := by
      rw [div_mul_eq_mul_div, eq_div_iff hp0.ne']; ring
    have hF : ((N.card : ℝ) - 2) / p * ((p : ℝ) ^ r * p) ≤ ((N.card : ℝ) - 2) / p * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_left hpe (div_nonneg (by linarith) hp0.le)
    have hG : ((N.card : ℝ) - 2) / p * (p : ℝ) ^ e ≤
        max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le
    linarith

theorem w604435 (hk : 3 ≤ N.card) {w : ℝ≥0} (hw : N.card * (w : ℝ) ≤ 2) :
    (w964486 N w : ℝ) ≤ N.card / p := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine (w930313 N (by omega) w).trans (max_le ?_ ?_)
  · have : (0 : ℝ) ≤ N.card / p := div_nonneg (Nat.cast_nonneg _) hp0
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) hp0

end w883580.v589840
