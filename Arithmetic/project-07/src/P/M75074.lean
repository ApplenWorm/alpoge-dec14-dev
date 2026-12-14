module
public import P.M83298

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v131027
open Filter w439130.V.w564828

namespace w625208

theorem w176202 (w683356 : w110534) (N : ℝ) (w : Option Nat.Primes) :
    w542240 (v485645 w) N = w.elim N fun _ => 1 := by
  obtain ⟨w107972, hna, -⟩ := w683356
  cases w with
  | some q => simp [w542240, hna q]
  | none =>
    unfold w542240
    split_ifs with h
    · have h2 := h 1 1
      simp only [w107972, w440787, Option.elim] at h2
      norm_num at h2
    · rfl

theorem w389382 (𝒮 : w192698) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 < bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_pos]

theorem w155355 (𝒮 : w192698) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) :
    Real.log (bound 𝒮 μ i w) = w.elim (-μ * 𝒮.J i) fun _ => 0 := by
  cases w <;> simp [bound]

theorem w959417 (w683356 : w110534) (𝒮 : w192698) (a a' : Option Nat.Primes → ℝ) (μ N : ℝ) (n : ℕ)
    (i : ℕ) (z : ℚ) (hz : z ≠ 0) (ha : (Function.support fun w => Real.log (a w)).Finite)
    (ha' : (Function.support fun w => Real.log (a' w)).Finite)
    (h : ∀ w, 0 < a w ∧ 0 < a' w ∧ w440787 w z * a w ≤ w542240 (v485645 w) N * bound 𝒮 μ i w ^ n * a' w) :
    ∑ᶠ w, Real.log (a w) ≤ Real.log N + n * (-μ * 𝒮.J i) + ∑ᶠ w, Real.log (a' w) := by
  have w309070 := w683356
  obtain ⟨w107972, -, w728137⟩ := w683356
  obtain ⟨w922698, hz2, -⟩ := w728137 z hz
  classical
  set S : Finset (Option Nat.Primes) := insert none (ha.toFinset ∪ ha'.toFinset ∪ w922698.toFinset) with hS
  have sub : ∀ {g : Option Nat.Primes → ℝ} (hg : (Function.support g).Finite),
      (Function.support g) ⊆ ↑(hg.toFinset) := fun hg w hw => by simpa using hw
  have s1 : ha.toFinset ⊆ S :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have s2 : ha'.toFinset ⊆ S :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have w624511 : w922698.toFinset ⊆ S := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have e1 : ∑ᶠ w, Real.log (a w) = ∑ w ∈ S, Real.log (a w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha).trans (Finset.coe_subset.2 s1))
  have e2 : ∑ᶠ w, Real.log (a' w) = ∑ w ∈ S, Real.log (a' w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha').trans (Finset.coe_subset.2 s2))
  have w694113 : ∑ w ∈ S, Real.log (w440787 w z) = 0 := by
    rw [← hz2]; exact (finsum_eq_sum_of_support_subset _ ((sub w922698).trans (Finset.coe_subset.2 w624511))).symm
  have hnone : none ∈ S := Finset.mem_insert_self _ _
  have w033666 : ∑ w ∈ S, Real.log (w542240 (v485645 w) N) = Real.log N := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [w176202 w309070]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [w176202 w309070]
  have w574061 : ∑ w ∈ S, (n : ℝ) * Real.log (bound 𝒮 μ i w) = n * (-μ * 𝒮.J i) := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [w155355]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [w155355]
  have loc : ∀ w, Real.log (w440787 w z) + Real.log (a w) ≤
      Real.log (w542240 (v485645 w) N) + n * Real.log (bound 𝒮 μ i w) + Real.log (a' w) := by
    intro w
    obtain ⟨h1, h2, h3⟩ := h w
    have hy : 0 < w440787 w z := by rw [← w107972]; exact (v485645 w).pos hz
    have hb := w389382 𝒮 μ i w
    have hl : 0 < w440787 w z * a w := mul_pos hy h1
    have hr := lt_of_lt_of_le hl h3
    have hs : w542240 (v485645 w) N ≠ 0 := by
      intro h0; rw [h0] at hr; simp at hr
    have := Real.log_le_log hl h3
    rw [Real.log_mul hy.ne' h1.ne', Real.log_mul (mul_ne_zero hs (pow_ne_zero _ hb.ne')) h2.ne',
      Real.log_mul hs (pow_ne_zero _ hb.ne'), Real.log_pow] at this
    exact this
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ S) => loc w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, w694113, w033666, w574061] at hsum
  rw [e1, e2]
  linarith

end w625208

open w625208 in
theorem w457019 : w955727 := by
  intro values w683356 𝒮 a a' x x' μ N n y hy hloc ha ha'
  have w713276 := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.1 y hy
  have w513829 : ∀ᶠ i in (𝒮.U : Filter ℕ), 0 < 𝒮.J i := 𝒮.tendsto.eventually_gt_atTop 0
  have key : ∀ᶠ i in (𝒮.U : Filter ℕ), (∑ᶠ w, Real.log (a i w)) / 𝒮.J i ≤
      Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i := by
    filter_upwards [hloc, w713276, w513829] with i ⟨h1, h2, h3⟩ hi hJi
    have := w959417 w683356 𝒮 (a i) (a' i) μ N n i _ hi h1 h2 h3
    have e : Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i =
        (Real.log N + n * (-μ * 𝒮.J i) + ∑ᶠ w, Real.log (a' i w)) / 𝒮.J i := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right this hJi.le
  have hlim : Tendsto (fun i => Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i)
      (𝒮.U : Filter ℕ) (nhds (0 - n * μ + x')) :=
    ((tendsto_const_nhds.div_atTop 𝒮.tendsto).sub tendsto_const_nhds).add ha'
  have := le_of_tendsto_of_tendsto ha hlim key
  linarith

end w439130.V.w564828.v131027
