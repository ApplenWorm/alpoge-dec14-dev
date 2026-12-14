module
public import P.M12791
import P.M75074

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v131027
open w439130.V.w564828 w439130.V.w564828.v131027

private theorem w584292 (Λ : ℝ) (w : Option Nat.Primes) : 0 < bound Λ w := by
  cases w <;> simp [bound, Real.exp_pos]

private theorem w181590 (Λ : ℝ) (w : Option Nat.Primes) :
    Real.log (bound Λ w) = w.elim Λ fun _ => 0 := by
  cases w <;> simp [bound]

private theorem w643335 (w683356 : w110534) (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ)
    (z : ℚ) (hz : z ≠ 0) (ha : (Function.support fun w => Real.log (a w)).Finite)
    (ha' : (Function.support fun w => Real.log (a' w)).Finite)
    (h : ∀ w, 0 < a w ∧ 0 < a' w ∧
      w440787 w z * a w ≤ w542240 (v485645 w) N * bound Λ w ^ n * a' w) :
    ∑ᶠ w, Real.log (a w) ≤ Real.log N + n * Λ + ∑ᶠ w, Real.log (a' w) := by
  have w309070 := w683356
  obtain ⟨w107972, -, w728137⟩ := w683356
  obtain ⟨w922698, hz2, -⟩ := w728137 z hz
  classical
  set S : Finset (Option Nat.Primes) :=
    insert none (ha.toFinset ∪ ha'.toFinset ∪ w922698.toFinset) with hS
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
    rw [← hz2]
    exact (finsum_eq_sum_of_support_subset _ ((sub w922698).trans (Finset.coe_subset.2 w624511))).symm
  have hnone : none ∈ S := Finset.mem_insert_self _ _
  have w033666 : ∑ w ∈ S, Real.log (w542240 (v485645 w) N) = Real.log N := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [w625208.w176202 w309070]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [w625208.w176202 w309070]
  have w574061 : ∑ w ∈ S, (n : ℝ) * Real.log (bound Λ w) = n * Λ := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [w181590]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [w181590]
  have loc : ∀ w, Real.log (w440787 w z) + Real.log (a w) ≤
      Real.log (w542240 (v485645 w) N) + n * Real.log (bound Λ w) + Real.log (a' w) := by
    intro w
    obtain ⟨h1, h2, h3⟩ := h w
    have hy : 0 < w440787 w z := by rw [← w107972]; exact (v485645 w).pos hz
    have hb := w584292 Λ w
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

theorem w474624 : w955727 := by
  intro w683356 a a' Λ N n y hy ha ha' h
  have key := w643335 w683356 a a' Λ N n y hy ha ha' h
  have hN : 0 < N := by
    obtain ⟨h1, h2, h3⟩ := h none
    have hy0 : 0 < w440787 none y := by rw [← w683356.1]; exact (v485645 none).pos hy
    have hr := lt_of_lt_of_le (mul_pos hy0 h1) h3
    rw [w625208.w176202 w683356] at hr
    have hb := w584292 Λ none
    by_contra hN
    replace hN := not_lt.mp hN
    have : N * bound Λ none ^ n * a' none ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hN (pow_pos hb n).le) h2.le
    simp only [Option.elim] at hr
    linarith
  have w463900 := Real.log_le_sub_one_of_pos hN
  linarith

end w439130.V.w214750.v131027
