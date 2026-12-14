import P.M45419
import P.M16563
import P.M41531

noncomputable section

open MvPolynomial Finset

namespace w439130.w772194

namespace w564641

theorem v900073 {d : ℕ} (hd : 0 < d) {x ρ : ℝ} (c : ℕ → ℝ) (hρ : 0 ≤ ρ)
    (hc : ∀ r, 0 ≤ c r) (h : x ^ d ≤ ∑ r ∈ range d, c r * ρ ^ (d - r) * x ^ r) :
    x ≤ (1 + ∑ r ∈ range d, c r) * ρ := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hsum : 0 ≤ ∑ r ∈ range d, c r := sum_nonneg fun r _ => hc r
  have w992962 : ρ ≤ x := by nlinarith
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hlt
  have key : ∀ r ∈ range d, c r * ρ ^ (d - r) * x ^ r ≤ c r * ρ * x ^ (d - 1) := by
    intro r hr
    have hr' : r < d := mem_range.mp hr
    obtain ⟨s, hs⟩ : ∃ s, d - r = s + 1 := ⟨d - r - 1, by omega⟩
    have w110546 : d - 1 = s + r := by omega
    rw [hs, w110546, pow_succ, pow_add, mul_assoc, mul_assoc, mul_assoc]
    gcongr (c r) * ?_
    · exact hc r
    rw [← mul_assoc, mul_comm (ρ ^ s) ρ, mul_assoc]
    gcongr
  have h2 : ∑ r ∈ range d, c r * ρ ^ (d - r) * x ^ r ≤ (∑ r ∈ range d, c r) * ρ * x ^ (d - 1) := by
    rw [sum_mul, sum_mul]
    exact sum_le_sum key
  have h3 : (∑ r ∈ range d, c r) * ρ < x := by nlinarith
  have h4 : (∑ r ∈ range d, c r) * ρ * x ^ (d - 1) < x * x ^ (d - 1) :=
    mul_lt_mul_of_pos_right h3 (pow_pos hx0 _)
  have h5 : x * x ^ (d - 1) = x ^ d := by
    rw [← pow_succ']
    congr 1
    omega
  linarith

variable {k κ : Type} [Field k] [Algebra k ℂ]

def w681076 (H : MvPolynomial κ k) : ℝ := ∑ m ∈ H.support, ‖algebraMap k ℂ (H.coeff m)‖

theorem w270201 (H : MvPolynomial κ k) : 0 ≤ w681076 H :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem w694409 [Finite κ] {H : MvPolynomial κ k} {e : ℕ} (hH : H.IsHomogeneous e)
    (y : κ → ℂ) {ρ : ℝ} (hy : ∀ j, ‖y j‖ ≤ ρ) : ‖aeval y H‖ ≤ w681076 H * ρ ^ e := by
  have := Fintype.ofFinite κ
  rw [aeval_def, eval₂_eq', w681076, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  have w795580 : ∑ i, m i = e := by
    have := hH (mem_support_iff.mp hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp
    · simp
  calc ∏ i, ‖y i ^ m i‖ ≤ ∏ i, ρ ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _
    _ = ρ ^ e := by rw [prod_pow_eq_pow_sum, w795580]

end w564641

open w564641 in
theorem w418225 : w393268 := by
  intro _ k K κ _ _ _ _ _ n ξ t Δ Z F G w512847 hdom
  obtain ⟨d, H, hd, hH, heq⟩ := hdom.w854409
  set c : ℕ → ℝ := fun r => w681076 (H r)
  refine ⟨((1 + ∑ r ∈ range d, c r)) ^ 2, fun p hp => ?_⟩
  set y : κ → ℂ := fun j => w021680 (w379750 (G j)) p
  set x : ℂ := w021680 (w379750 F) p
  set S : Polynomial (MvPolynomial (Fin n) k) := F ^ d + ∑ r ∈ range d, aeval G (H r) * F ^ r
  have w107972 : w288685 ξ t S = 0 := by
    have hcomp : ∀ r, w288685 ξ t (aeval G (H r)) = aeval (fun j => w492717 ξ t (G j)) (H r) := by
      intro r
      rw [aeval_def, aeval_def, eval₂_comp_left]
      congr 1
      ext a
      simp [w288685]
    simp only [S, map_add, map_sum, map_mul, map_pow, hcomp, w916771]
    exact heq
  have w167635 : w765188 p S = 0 := w512847.w134505 w107972 hp
  have w993353 : ∀ r, w765188 p (aeval G (H r)) = aeval y (H r) := by
    intro r
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    · ext a
      simp [w765188]
    · funext j
      exact w426176 p (G j)
  have w566814 : x ^ d + ∑ r ∈ range d, aeval y (H r) * x ^ r = 0 := by
    simpa only [S, map_add, map_sum, map_mul, map_pow, w993353, w426176] using w167635
  set ρ : ℝ := Real.sqrt (w142498 y)
  have w401770 : 0 ≤ ρ := Real.sqrt_nonneg _
  have w654061 : 0 ≤ w142498 y := sum_nonneg fun _ _ => by positivity
  have hy : ∀ j, ‖y j‖ ≤ ρ := by
    intro j
    apply Real.le_sqrt_of_sq_le
    exact single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun _ _ => by positivity) (mem_univ j)
  have hbound : ‖x‖ ^ d ≤ ∑ r ∈ range d, c r * ρ ^ (d - r) * ‖x‖ ^ r := by
    have : x ^ d = -∑ r ∈ range d, aeval y (H r) * x ^ r := eq_neg_of_add_eq_zero_left w566814
    rw [← norm_pow, this, norm_neg]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    exact w694409 (hH r) y hy
  have w432456 := v900073 hd c w401770 (fun r => w270201 _) hbound
  calc ‖x‖ ^ 2 ≤ ((1 + ∑ r ∈ range d, c r) * ρ) ^ 2 := by gcongr
    _ = (1 + ∑ r ∈ range d, c r) ^ 2 * w142498 y := by rw [mul_pow, Real.sq_sqrt w654061]

end w439130.w772194
