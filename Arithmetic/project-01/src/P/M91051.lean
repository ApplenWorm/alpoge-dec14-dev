module
public import P.M18663

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex Filter Topology

variable {g : ℕ}

theorem w257676 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    ∃ z : Fin g → ℂ, w909634 0 τ 0 z ≠ 0 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨δ, hδ, hY⟩ := hτ.w396860
  set Y := τ.map Complex.im with w850221
  have w220495 : ∀ (M : ℕ) (k : Fin g → ℤ),
      ‖w223043 0 (fun j => (0 : Fin g → ℝ) j + (M : ℝ) * (k j : ℝ)) *
        w745677 τ 0 (fun j => (0 : Fin g → ℝ) j + (M : ℝ) * (k j : ℝ))‖ =
      Real.exp (-Real.pi * ((M : ℝ) ^ 2 * ((fun j => (k j : ℝ)) ⬝ᵥ Y *ᵥ fun j => (k j : ℝ)))) := by
    intro M k
    have hu : (fun j => (0 : Fin g → ℝ) j + (M : ℝ) * (k j : ℝ)) = (M : ℝ) • fun j => (k j : ℝ) := by
      funext j
      simp
    have hm : w223043 0 ((M : ℝ) • fun j => (k j : ℝ)) = 1 := by simp [w223043]
    have h0 : ((M : ℝ) • fun j => (k j : ℝ)) ⬝ᵥ (fun j => ((0 : Fin g → ℂ) j).im) = 0 := by
      simp [dotProduct]
    rw [hu, norm_mul, hm, norm_one, one_mul, w632444, h0, mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    ring
  have hQ : ∀ k : Fin g → ℤ, 0 ≤ (fun j => (k j : ℝ)) ⬝ᵥ Y *ᵥ fun j => (k j : ℝ) := fun k =>
    le_trans (mul_nonneg hδ.le (Finset.sum_nonneg fun j _ => sq_nonneg _)) (hY _)
  have hpos : ∀ k : Fin g → ℤ, k ≠ 0 → 0 < (fun j => (k j : ℝ)) ⬝ᵥ Y *ᵥ fun j => (k j : ℝ) := by
    intro k hk
    obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hk (funext h')
    have hj' : ((k j : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hj
    have hsq : 0 < ∑ i, ((fun i => (k i : ℝ)) i) ^ 2 :=
      lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj')))
        (Finset.single_le_sum (f := fun i => ((fun i => (k i : ℝ)) i) ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ j))
    exact lt_of_lt_of_le (mul_pos hδ hsq) (hY _)
  have hlim : Tendsto (fun M : ℕ => w844450 0 M τ 0 0) atTop (𝓝 1) := by
    have h1 : (∑' k : Fin g → ℤ, if k = 0 then (1 : ℂ) else 0) = 1 := tsum_ite_eq 0 1
    have key := tendsto_tsum_of_dominated_convergence
      (f := fun (M : ℕ) (k : Fin g → ℤ) => w223043 0 (fun j => (0 : Fin g → ℝ) j + (M : ℝ) * (k j : ℝ)) *
        w745677 τ 0 (fun j => (0 : Fin g → ℝ) j + (M : ℝ) * (k j : ℝ)))
      (g := fun k : Fin g → ℤ => if k = 0 then (1 : ℂ) else 0) (𝓕 := atTop)
      (bound := fun k => Real.exp (-Real.pi * ((fun j => (k j : ℝ)) ⬝ᵥ Y *ᵥ fun j => (k j : ℝ))))
      ((w038766 0 one_pos hτ 0 0).congr fun k => by
        rw [w220495]
        simp)
      (fun k => by
        by_cases hk : k = 0
        · subst hk
          simp only [↓reduceIte]
          refine tendsto_const_nhds.congr fun M => ?_
          simp [w745677, w223043]
        · simp only [hk, ↓reduceIte]
          rw [tendsto_zero_iff_norm_tendsto_zero]
          simp_rw [w220495]
          have h2 : Tendsto (fun M : ℕ => (M : ℝ) ^ 2 * ((fun j => (k j : ℝ)) ⬝ᵥ Y *ᵥ fun j => (k j : ℝ)))
              atTop atTop :=
            ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).atTop_mul_const (hpos k hk)
          exact Real.tendsto_exp_atBot.comp (h2.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos)))
      (Filter.eventually_atTop.2 ⟨1, fun M hM k => by
        rw [w220495]
        refine Real.exp_le_exp.2 ?_
        have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
        have := mul_nonneg (mul_nonneg Real.pi_pos.le (hQ k)) (sub_nonneg.2 hM2)
        nlinarith⟩)
    rw [h1] at key
    exact key
  obtain ⟨M, w713276, hM⟩ := ((hlim.eventually_ne one_ne_zero).and (Filter.eventually_ge_atTop 1)).exists
  apply w713276
  rw [w014514 0 (by omega : 0 < M) hτ]
  simp [h]

theorem w396181 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (a a' : Fin g → ℝ)
    (z : Fin g → ℂ) :
    w909634 0 τ (a + a') z = w745677 τ z a' * w909634 0 τ a (z + τ *ᵥ fun j => (a' j : ℂ)) := by
  unfold w909634
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [w223043, Multiset.map_zero, Multiset.prod_zero, one_mul, w745677]
  rw [← Complex.exp_add]
  congr 1
  set v : Fin g → ℂ := fun j => (((n j : ℝ) + a j : ℝ) : ℂ) with w826706
  set w : Fin g → ℂ := fun j => (a' j : ℂ) with w381514
  have w573381 : (fun j => (((n j : ℝ) + (a + a') j : ℝ) : ℂ)) = v + w := by
    funext j
    simp only [w826706, w381514, Pi.add_apply]
    push_cast
    ring
  have hsym : w ⬝ᵥ τ *ᵥ v = v ⬝ᵥ τ *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  rw [w573381]
  simp only [add_dotProduct, dotProduct_add, mulVec_add]
  rw [hsym]
  ring

end w439130.w611278
