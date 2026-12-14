module

public import P.M82583
public import P.M01728

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology NumberField


theorem w926859 {S : ℝ → ℝ} {L : NNReal} {𝒬 : Set ℕ} {A σ : ℝ}
    (hS : LipschitzOnWith L S (Set.Ici 0)) (w384668 : w812585 𝒬) (hA : 0 < A) (hσ : 0 < σ)
    (w424931 : ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S (t + Real.log q) - S t| ≤ C * rexp (-σ * t))
    {η : ℝ} (hη : 0 < η) (w387727 : η ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ in atTop,
      (∃ p' : ℝ, 2 * p ≤ p' ∧ p' ≤ 2 * p + 1 ∧ |S p' - S p| ≤ K * rexp (-(σ / 4) * p)) ∧
        ∀ s : ℝ, p ≤ s → s ≤ 2 * p + 1 → |S s - S p| ≤ K * rexp (-(σ / 4) * p) + L * η := by
  obtain ⟨B, hB⟩ := w020698 w384668 (by positivity : 0 < 3 * A) hη (by positivity : 0 < σ / 2)
  obtain ⟨C, hC⟩ := w424931 B
  obtain ⟨T, hT⟩ := eventually_atTop.1 hC
  set C₀ := max C 0 with hC₀
  have w279872 : 0 ≤ C₀ := le_max_right _ _
  refine ⟨2 * C₀, by positivity, ?_⟩
  have w740289 : ∀ᶠ p : ℝ in atTop, (p + 2) * rexp (-(σ / 4) * p) ≤ 1 := by
    have hlim := (w762032 (by positivity : 0 < σ / 4)).add
      ((w522067 (by positivity : 0 < σ / 4)).const_mul 2)
    rw [mul_zero, add_zero] at hlim
    exact (hlim.congr fun p => by ring).eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [hB, w740289, eventually_ge_atTop (max T 3)]
    with p ⟨q, hq, q', hq', h1, h2, h3, h4, h5, w911673⟩ w387345 hp
  have hpT : T ≤ p := (le_max_left _ _).trans hp
  have hp3 : 3 ≤ p := (le_max_right _ _).trans hp
  have hp0 : 0 < p := by linarith
  set d := Real.log ((q' : ℝ) / q) with hd
  have w579870 : 0 < d := lt_of_lt_of_le (Real.exp_pos _) h5
  have w110546 : d ≤ 1 := w911673.trans w387727
  have w190203 : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) h1
  have w944487 : (0 : ℝ) < q' := lt_of_lt_of_le (Real.exp_pos _) h3
  have w877104 : d + Real.log q = Real.log q' := by
    rw [hd, Real.log_div w944487.ne' w190203.ne']
    ring
  have w789047 : 3 * A ≤ B := by
    have := Real.exp_le_exp.mp (h1.trans h2)
    nlinarith
  have hB0 : 0 ≤ B := by linarith
  have hadm : ∀ s : ℝ, p ≤ s → s ≤ 3 * p → ∀ r : ℕ, r ∈ 𝒬 → rexp (3 * A * p) ≤ r →
      (r : ℝ) ≤ rexp (B * p) → |S (s + Real.log r) - S s| ≤ C₀ * rexp (-σ * s) := by
    intro s hs1 w344415 r hr hr1 w367731
    have e1 : rexp (A * s) ≤ r := (Real.exp_le_exp.mpr (by nlinarith)).trans hr1
    have e2 : (r : ℝ) ≤ rexp (B * s) := w367731.trans (Real.exp_le_exp.mpr (by nlinarith))
    exact (hT s (hpT.trans hs1) r hr e1 e2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have w313712 : ∀ s : ℝ, p ≤ s → s ≤ 2 * p + 2 →
      |S (s + d) - S s| ≤ 2 * C₀ * rexp (-σ * p) := by
    intro s hs1 w344415
    have a1 := hadm (s + d) (by linarith) (by linarith) q hq h1 h2
    have a2 := hadm s hs1 (by linarith) q' hq' h3 h4
    rw [add_assoc, w877104] at a1
    have w747348 : C₀ * rexp (-σ * (s + d)) ≤ C₀ * rexp (-σ * p) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) w279872
    have w583709 : C₀ * rexp (-σ * s) ≤ C₀ * rexp (-σ * p) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) w279872
    calc |S (s + d) - S s| = |(S (s + d) - S (s + Real.log q')) + (S (s + Real.log q') - S s)| := by
          ring_nf
      _ ≤ |S (s + d) - S (s + Real.log q')| + |S (s + Real.log q') - S s| := abs_add_le _ _
      _ = |S (s + Real.log q') - S (s + d)| + |S (s + Real.log q') - S s| := by rw [abs_sub_comm]
      _ ≤ 2 * C₀ * rexp (-σ * p) := by linarith
  have w338499 : ∀ j : ℕ, p + j * d ≤ 2 * p + 2 →
      |S (p + j * d) - S p| ≤ j * (2 * C₀ * rexp (-σ * p)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      push_cast at hj ⊢
      have hj' : p + j * d ≤ 2 * p + 2 := by nlinarith
      have hj0 : (0 : ℝ) ≤ j * d := by positivity
      have e := w313712 (p + j * d) (by linarith) hj'
      have e' := ih hj'
      rw [show p + j * d + d = p + (j + 1) * d by ring] at e
      calc |S (p + (j + 1) * d) - S p|
          = |(S (p + (j + 1) * d) - S (p + j * d)) + (S (p + j * d) - S p)| := by ring_nf
        _ ≤ |S (p + (j + 1) * d) - S (p + j * d)| + |S (p + j * d) - S p| := abs_add_le _ _
        _ ≤ (j + 1) * (2 * C₀ * rexp (-σ * p)) := by linarith
  have w531335 : 1 / d ≤ rexp ((σ / 2) * p) := by
    rw [one_div_le w579870 (Real.exp_pos _), one_div, ← Real.exp_neg]
    rw [show -(σ / 2 * p) = -(σ / 2) * p by ring]
    exact h5
  have w725415 : ∀ j : ℕ, (j : ℝ) ≤ (p + 2) / d →
      j * (2 * C₀ * rexp (-σ * p)) ≤ 2 * C₀ * rexp (-(σ / 4) * p) := by
    intro j hj
    have w354342 : rexp ((σ / 2) * p) * rexp (-σ * p) =
        rexp (-(σ / 4) * p) * rexp (-(σ / 4) * p) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    calc j * (2 * C₀ * rexp (-σ * p)) ≤ (p + 2) / d * (2 * C₀ * rexp (-σ * p)) :=
          mul_le_mul_of_nonneg_right hj (by positivity)
      _ ≤ (p + 2) * rexp ((σ / 2) * p) * (2 * C₀ * rexp (-σ * p)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left w531335 (by linarith)
      _ = 2 * C₀ * ((p + 2) * rexp (-(σ / 4) * p)) * rexp (-(σ / 4) * p) := by
          linear_combination (2 * C₀ * (p + 2)) * w354342
      _ ≤ 2 * C₀ * 1 * rexp (-(σ / 4) * p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w387345 (by positivity))
            (Real.exp_pos _).le
      _ = 2 * C₀ * rexp (-(σ / 4) * p) := by ring
  have w682118 : p / d + 1 ≤ (p + 2) / d := by
    rw [add_div, show (2 : ℝ) / d = 2 * (1 / d) by ring]
    have : 1 ≤ 1 / d := by rw [le_div_iff₀ w579870]; linarith
    linarith
  refine ⟨⟨p + ⌈p / d⌉₊ * d, ?_, ?_, ?_⟩, ?_⟩
  · have := Nat.le_ceil (p / d)
    have : p ≤ ⌈p / d⌉₊ * d := by rwa [div_le_iff₀ w579870] at this
    linarith
  · have := Nat.ceil_lt_add_one (div_nonneg hp0.le w579870.le)
    have : (⌈p / d⌉₊ : ℝ) * d < p + d := by
      have h' := mul_lt_mul_of_pos_right this w579870
      rw [add_mul, div_mul_cancel₀ _ w579870.ne', one_mul] at h'
      exact h'
    linarith
  · have hlt := Nat.ceil_lt_add_one (div_nonneg hp0.le w579870.le)
    have hN : (⌈p / d⌉₊ : ℝ) ≤ (p + 2) / d := by linarith
    have w070265 : (⌈p / d⌉₊ : ℝ) * d ≤ p + 2 := by rwa [le_div_iff₀ w579870] at hN
    exact (w338499 _ (by linarith)).trans (w725415 _ hN)
  · intro s hs1 w344415
    set j := ⌊(s - p) / d⌋₊ with hj
    have w217862 : 0 ≤ (s - p) / d := div_nonneg (by linarith) w579870.le
    have hj1 : (j : ℝ) ≤ (s - p) / d := Nat.floor_le w217862
    have hj2 : (s - p) / d < j + 1 := Nat.lt_floor_add_one _
    have w080892 : (j : ℝ) * d ≤ s - p := by rwa [le_div_iff₀ w579870] at hj1
    have w959299 : s - p < (j + 1) * d := by rwa [div_lt_iff₀ w579870] at hj2
    have hj0 : (0 : ℝ) ≤ j * d := by positivity
    have hjc : (j : ℝ) ≤ (p + 2) / d :=
      hj1.trans (div_le_div_of_nonneg_right (by linarith) w579870.le)
    have w := (w338499 j (by linarith)).trans (w725415 j hjc)
    have hl : dist (S s) (S (p + j * d)) ≤ L * dist s (p + j * d) :=
      hS.dist_le_mul s (Set.mem_Ici.mpr (by linarith)) (p + j * d)
        (Set.mem_Ici.mpr (by linarith))
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ s - (p + j * d))] at hl
    have hl' : L * (s - (p + j * d)) ≤ L * η :=
      mul_le_mul_of_nonneg_left (by nlinarith) L.coe_nonneg
    calc |S s - S p| = |(S s - S (p + j * d)) + (S (p + j * d) - S p)| := by ring_nf
      _ ≤ |S s - S (p + j * d)| + |S (p + j * d) - S p| := abs_add_le _ _
      _ ≤ 2 * C₀ * rexp (-(σ / 4) * p) + L * η := by linarith

theorem w071328 {S : ℝ → ℝ} {L : NNReal} {𝒬 : Set ℕ} {A σ : ℝ}
    (hS : LipschitzOnWith L S (Set.Ici 0)) (w384668 : w812585 𝒬) (hA : 0 < A) (hσ : 0 < σ)
    (w424931 : ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S (t + Real.log q) - S t| ≤ C * rexp (-σ * t)) :
    ∃ ℓ C : ℝ, Tendsto S atTop (𝓝 ℓ) ∧ ∀ᶠ t : ℝ in atTop, |S t - ℓ| ≤ C * rexp (-σ * t) := by
  have w892588 : CauchySeq S := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    set η := min 1 (ε / (2 * ((L : ℝ) + 1))) with w978582
    have w262360 : (0 : ℝ) ≤ L := L.coe_nonneg
    have w458178 : 0 < η := lt_min one_pos (by positivity)
    have w387727 : η ≤ 1 := min_le_left _ _
    have w218792 : (L : ℝ) * η < ε / 2 := by
      have w527560 : η ≤ ε / (2 * ((L : ℝ) + 1)) := min_le_right _ _
      calc (L : ℝ) * η ≤ L * (ε / (2 * ((L : ℝ) + 1))) := mul_le_mul_of_nonneg_left w527560 w262360
        _ < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
    obtain ⟨K, hK0, w455862⟩ := w926859 hS w384668 hA hσ w424931 w458178 w387727
    obtain ⟨T, hT⟩ := eventually_atTop.1 w455862
    have hr : ∀ᶠ t : ℝ in atTop, rexp (-(σ / 4) * t) ≤ 1 / 2 ∧
        K * (2 * rexp (-(σ / 4) * t)) < ε / 2 := by
      have h1 := w522067 (by positivity : 0 < σ / 4)
      have h2 := (h1.const_mul 2).const_mul K
      rw [mul_zero, mul_zero] at h2
      exact (h1.eventually (ge_mem_nhds (by norm_num))).and
        (h2.eventually (gt_mem_nhds (by positivity)))
    obtain ⟨t, ⟨hr1, w367731⟩, htT⟩ := (hr.and (eventually_ge_atTop (max T 1))).exists
    have w415140 : T ≤ t := (le_max_left _ _).trans htT
    have w038255 : 1 ≤ t := (le_max_right _ _).trans htT
    set r := rexp (-(σ / 4) * t) with w350856
    have hr0 : 0 < r := Real.exp_pos _
    choose! w733626 w107586 w430552 w917343 using fun p (hp : T ≤ p) => (hT p hp).1
    set P : ℕ → ℝ := fun k => w733626^[k] t with hP
    have hPs : ∀ k : ℕ, P (k + 1) = w733626 (P k) := fun k => Function.iterate_succ_apply' w733626 k t
    have w219070 : ∀ k : ℕ, t + k * t ≤ P k := by
      intro k
      induction k with
      | zero => simp [hP]
      | succ k ih =>
        rw [hPs]
        push_cast
        have w532320 : (0 : ℝ) ≤ k * t := by positivity
        have := w107586 (P k) (w415140.trans (by linarith))
        linarith
    have w462405 : ∀ k : ℕ, t ≤ P k := fun k => by
      have := w219070 k
      have w532320 : (0 : ℝ) ≤ k * t := by positivity
      linarith
    have w680851 : ∀ k : ℕ, rexp (-(σ / 4) * P k) ≤ r ^ (k + 1) := by
      intro k
      rw [w350856, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (w219070 k) (by positivity : (0 : ℝ) ≤ σ / 4)
      push_cast
      nlinarith
    have w702938 : ∀ n : ℕ, ∑ j ∈ Finset.range n, r ^ (j + 1) ≤ 2 * r := by
      intro n
      have e := geom_sum_mul r n
      have hsum : ∑ j ∈ Finset.range n, r ^ (j + 1) = r * ∑ j ∈ Finset.range n, r ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have w741666 : 0 ≤ ∑ j ∈ Finset.range n, r ^ j :=
        Finset.sum_nonneg fun j _ => pow_nonneg hr0.le j
      have hg : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) ≤ 1 := by
        have := pow_nonneg hr0.le n
        linarith
      have hg' : ∑ j ∈ Finset.range n, r ^ j ≤ 2 := by
        nlinarith [mul_nonneg w741666 (by linarith : (0 : ℝ) ≤ 1 / 2 - r)]
      rw [hsum]
      nlinarith
    have hinv : ∀ k : ℕ, |S (P k) - S t| ≤ K * ∑ j ∈ Finset.range k, r ^ (j + 1) ∧
        ∀ s : ℝ, t ≤ s → s ≤ P k →
          |S s - S t| ≤ K * ∑ j ∈ Finset.range k, r ^ (j + 1) + L * η := by
      intro k
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
        refine ⟨by simp [hP], fun s hs1 w344415 => ?_⟩
        have hst : s = t := le_antisymm (by simpa [hP] using w344415) hs1
        rw [hst, sub_self, abs_zero]
        positivity
      | succ k ih =>
        obtain ⟨ih1, ih2⟩ := ih
        have w630199 : T ≤ P k := w415140.trans (w462405 k)
        obtain ⟨-, w150941⟩ := hT (P k) w630199
        have w225218 : |S (P (k + 1)) - S (P k)| ≤ K * r ^ (k + 1) := by
          rw [hPs]
          exact (w917343 _ w630199).trans (mul_le_mul_of_nonneg_left (w680851 k) hK0)
        have hpos : 0 ≤ K * r ^ (k + 1) := by positivity
        rw [Finset.sum_range_succ, mul_add]
        refine ⟨?_, fun s hs1 w344415 => ?_⟩
        · calc |S (P (k + 1)) - S t| ≤ |S (P (k + 1)) - S (P k)| + |S (P k) - S t| :=
                abs_sub_le _ _ _
            _ ≤ _ := by linarith
        · rcases le_total s (P k) with hs | hs
          · have := ih2 s hs1 hs
            linarith
          · have w088121 : s ≤ 2 * P k + 1 := by
              rw [hPs] at w344415
              linarith [w430552 _ w630199]
            have hb := w150941 s hs w088121
            have hb' : K * rexp (-(σ / 4) * P k) ≤ K * r ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (w680851 k) hK0
            calc |S s - S t| ≤ |S s - S (P k)| + |S (P k) - S t| := abs_sub_le _ _ _
              _ ≤ _ := by linarith
    refine ⟨t, fun n hn => ?_⟩
    rw [Real.dist_eq]
    obtain ⟨-, h2⟩ := hinv ⌈n⌉₊
    have w683593 : n ≤ P ⌈n⌉₊ := by
      have h3 := w219070 ⌈n⌉₊
      have h4 := Nat.le_ceil n
      have h5 : (0 : ℝ) ≤ ((⌈n⌉₊ : ℕ) : ℝ) * (t - 1) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
    have w911673 := h2 n hn w683593
    have h7 := mul_le_mul_of_nonneg_left (w702938 ⌈n⌉₊) hK0
    linarith
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete w892588
  obtain ⟨B₀, hB₀⟩ := w384668.v707234 hA
  obtain ⟨C, hC⟩ := w424931 B₀
  have w015207 : ∀ᶠ t : ℝ in atTop, ∃ t' ≥ t + 1, |S t' - S t| ≤ C * rexp (-σ * t) := by
    filter_upwards [hB₀, hC, eventually_ge_atTop (1 / A)] with t ⟨q, hq, h1, h2⟩ w039145 ht
    refine ⟨t + Real.log q, ?_, w039145 q hq h1 h2⟩
    have w463900 : A * t ≤ Real.log q := by
      rw [← Real.log_exp (A * t)]
      exact Real.log_le_log (Real.exp_pos _) h1
    have w552858 : 1 ≤ A * t := by
      rw [div_le_iff₀ hA] at ht
      linarith
    linarith
  obtain ⟨C₁, hC₁⟩ := w001227 hσ one_pos hℓ
    (w015207.mono fun t ⟨t', ht', h⟩ => ⟨t', ht', (le_abs_self _).trans h⟩)
  obtain ⟨C₂, hC₂⟩ := w001227 (G := fun t => -S t) hσ one_pos hℓ.neg
    (w015207.mono fun t ⟨t', ht', h⟩ => ⟨t', ht', by
      show -S t' - -S t ≤ _
      rw [abs_sub_comm] at h
      linarith [le_abs_self (S t - S t')]⟩)
  refine ⟨ℓ, |C₁| + |C₂|, hℓ, ?_⟩
  filter_upwards [hC₁, hC₂] with t h1 h2
  have he := (Real.exp_pos (-σ * t)).le
  have e1 : C₁ * rexp (-σ * t) ≤ (|C₁| + |C₂|) * rexp (-σ * t) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₁, abs_nonneg C₂]) he
  have e2 : C₂ * rexp (-σ * t) ≤ (|C₁| + |C₂|) * rexp (-σ * t) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₂, abs_nonneg C₁]) he
  rw [abs_le]
  constructor <;> linarith

end w883580
