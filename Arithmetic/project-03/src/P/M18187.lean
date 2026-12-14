module
public import P.M61271
public import P.M35996
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 Fintype Matrix
open scoped Nat

theorem w901813 {σ κ : Type} [Fintype σ] (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ x : σ → ℂ, ∃ j, aeval x (f j) ≠ 0) : (1 : MvPolynomial σ ℚ) ∈ w021699 ℚ f := by
  have hz : zeroLocus ℂ (w021699 ℚ f) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨j, hj⟩ := hf x
    apply hj
    have := hx (w110843 ℚ (f j)) (Ideal.subset_span ⟨j, rfl⟩)
    rwa [w110843, ← algebraMap_int_eq, aeval_map_algebraMap] at this
  have h1 : (1 : MvPolynomial σ ℚ) ∈ (w021699 ℚ f).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hz]
    simp
  rw [Ideal.radical_eq_top.mp ((Ideal.eq_top_iff_one _).mpr h1)]
  exact Submodule.mem_top

theorem w424560 : w647658 := by
  intro G G' hL hS g σ κ _ _ f hcard hb hf
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp (w901813 f hf)
  let A : Matrix (Fin 1) κ (MvPolynomial σ ℤ) := Matrix.of fun _ j => f j
  let b : Fin 1 → MvPolynomial σ ℤ := fun _ => 1
  have w740289 : v721114 (g + 1) A := ⟨by simp; omega, fun _ j => (w951798 σ σ g (g + 1) (f j) 0).1 (Nat.le_succ g) (hb j)⟩
  have w050337 : ∃ x, A.map (w110843 ℚ) *ᵥ x = w110843 ℚ ∘ b := by
    refine ⟨c, funext fun _ => ?_⟩
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, A, b, Function.comp_apply, map_one]
    rw [← hc]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨N, x, hN, w729139, -, hx⟩ := hS (g + 1) σ (Fin 1) κ A b w740289 (fun _ => by simpa using (w951798 σ σ (g + 1) (g + 1) 0 0).2.2.2.1 1 Nat.one_le_two_pow) w050337
  have hmem : ((N : ℕ) : MvPolynomial σ ℤ) ∈ Ideal.span (Set.range f) := by
    have h0 := congrFun hx 0
    simp only [mulVec, dotProduct, Matrix.of_apply, A, b, Pi.smul_apply, nsmul_eq_mul, mul_one] at h0
    rw [← h0]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hle : N ≤ G' g := by
    refine hL.le (i := 2) ?_ (by norm_num)
    exact w729139.trans (hL.1.v073861 (i := 1) (hL.1.w877084 1 g))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hle
  rw [hk, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hmem

end w439130.w364882
