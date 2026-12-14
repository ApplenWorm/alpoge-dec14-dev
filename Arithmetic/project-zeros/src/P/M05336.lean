module

public import P.M39422

@[expose] public section

namespace w920300.w124839.w058878

open MeasureTheory

theorem w575027 {η β a Δ : ℝ} (hη : 0 < η) (w333829 : η ≤ β) (w291315 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (w774950 : ∀ k, 0 ≤ ψ k)
    (w936800 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) (u : ℝ) (hu1 : a + β ≤ u) (hu2 : u ≤ a + Δ - β - η) :
    (1 - β) * w901869 η β ψ ≤ w596893 η β a Δ ψ u := by
  have w814361 : 0 < β := lt_of_lt_of_le hη w333829
  have hu0 : 0 ≤ u := by linarith
  set m := ⌊u / η⌋₊ with hm
  have hm1 : (m : ℝ) * η ≤ u := by
    have h := Nat.floor_le (div_nonneg hu0 hη.le)
    rw [← hm] at h
    calc (m : ℝ) * η ≤ u / η * η := mul_le_mul_of_nonneg_right h hη.le
      _ = u := div_mul_cancel₀ u hη.ne'
  have w304552 : u < ((m : ℝ) + 1) * η := by
    have h := Nat.lt_floor_add_one (u / η)
    rw [← hm] at h
    calc u = u / η * η := (div_mul_cancel₀ u hη.ne').symm
      _ < ((m : ℝ) + 1) * η := mul_lt_mul_of_pos_right h hη
  set K := (Finset.range (⌊β / η⌋₊ + 1)).filter (fun k => ψ k ≠ 0) with hK
  have w284538 : ∀ k ∈ K, ((k : ℝ) + 1) * η ≤ β := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    by_contra h
    exact hk' (w936800 k (lt_of_not_ge h))
  have w815056 : ∀ k ∈ K, k < m := by
    intro k hk
    have h1 : ((k : ℝ) + 1) * η < ((m : ℝ) + 1) * η := by linarith [w284538 k hk]
    have h2 := lt_of_mul_lt_mul_right h1 hη.le
    have h3 : (k : ℝ) < m := by linarith
    exact_mod_cast h3
  have hcast : ∀ k ∈ K, ((m - k : ℕ) : ℝ) = m - k := fun k hk => Nat.cast_sub (w815056 k hk).le
  have w800715 : ∀ k ∈ K, (k : ℝ) * η ≤ u - ((m - k : ℕ) : ℝ) * η := by
    intro k hk
    rw [hcast k hk]
    have : ((m : ℝ) - k) * η = m * η - k * η := by ring
    linarith
  have w974735 : ∀ k ∈ K, u - ((m - k : ℕ) : ℝ) * η < ((k : ℝ) + 1) * η := by
    intro k hk
    rw [hcast k hk]
    have : ((m : ℝ) - k) * η = m * η - k * η := by ring
    have : ((m : ℝ) + 1) * η = m * η + η := by ring
    have : ((k : ℝ) + 1) * η = k * η + η := by ring
    linarith
  have hcol : ∀ k ∈ K, w697876 η ψ (m - k) u = ψ k := by
    intro k hk
    have w532320 : (0 : ℝ) ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη.le
    unfold w697876
    rw [if_pos (by linarith [w800715 k hk])]
    congr 1
    rw [Nat.floor_eq_iff (div_nonneg (by linarith [w800715 k hk]) hη.le), le_div_iff₀ hη,
      div_lt_iff₀ hη]
    exact ⟨w800715 k hk, w974735 k hk⟩
  have hmem : ∀ k ∈ K, m - k ∈ w341811 η β a Δ := by
    intro k hk
    have w428549 : ((m - k : ℕ) : ℝ) * η ≤ u := by
      have := w800715 k hk
      have : (0 : ℝ) ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη.le
      linarith
    unfold w341811
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, by linarith⟩
    · have h1 : m ≤ ⌊(a + Δ) / η⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hη.le)
      have h2 := Nat.floor_le_ceil ((a + Δ) / η)
      omega
    · linarith [w974735 k hk, w284538 k hk]
  have hinj : Set.InjOn (fun k => m - k) (K : Set ℕ) := by
    intro w456038 w578897 w475049 w053627 h
    have := w815056 w456038 w578897
    have := w815056 w475049 w053627
    simp only at h
    omega
  have hsub : K.image (fun k => m - k) ⊆ w341811 η β a Δ := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
    exact hmem k hk
  have w201631 : ∀ s ∈ w341811 η β a Δ, s ∉ K.image (fun k => m - k) →
      0 ≤ Real.exp ((s : ℝ) * η / 2) * w697876 η ψ s u := by
    intro s _ _
    refine mul_nonneg (Real.exp_pos _).le ?_
    unfold w697876
    split_ifs
    · exact w774950 _
    · exact le_rfl
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub w201631
  rw [Finset.sum_image hinj] at hsum
  have w378092 : w901869 η β ψ = ∑ k ∈ K, ψ k := by
    rw [w901869, hK, Finset.sum_filter_ne_zero]
  unfold w596893
  calc (1 - β) * w901869 η β ψ = ∑ k ∈ K, (1 - β) * ψ k := by rw [w378092, Finset.mul_sum]
    _ ≤ ∑ k ∈ K, Real.exp (-(u / 2)) *
          (Real.exp (((m - k : ℕ) : ℝ) * η / 2) * w697876 η ψ (m - k) u) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [hcol k hk, ← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right ?_ (w774950 k)
        have h1 := Real.add_one_le_exp (-(u / 2) + ((m - k : ℕ) : ℝ) * η / 2)
        have h2 := w974735 k hk
        have h3 := w284538 k hk
        linarith
    _ = Real.exp (-(u / 2)) * ∑ k ∈ K,
          Real.exp (((m - k : ℕ) : ℝ) * η / 2) * w697876 η ψ (m - k) u := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-(u / 2)) * ∑ s ∈ w341811 η β a Δ,
          Real.exp ((s : ℝ) * η / 2) * w697876 η ψ s u :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

end w920300.w124839.w058878
