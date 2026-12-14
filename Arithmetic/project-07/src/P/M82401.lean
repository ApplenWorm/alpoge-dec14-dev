module

public import P.M54864
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Cast.Field

@[expose] public section

open Matrix

theorem Matrix.w053085 {κ ι : Type*} [Fintype ι]
    (C : Matrix κ ι ℚ) {w : ι → ℝ} (hw : (C.map ((↑) : ℚ → ℝ)) *ᵥ w = 0) (hw0 : 0 ≤ w)
    {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (a : ι → ℤ), 0 < N ∧ C *ᵥ (fun i => (a i : ℚ)) = 0 ∧
      ∀ i, |(a i : ℝ) / N - w i| ≤ η * w i := by
  classical
  set s : Finset ι := Finset.univ.filter (fun i => 0 < w i) with hs
  have hoff : ∀ i, i ∉ s → w i = 0 := by
    intro i hi
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hw0 i)
  obtain ⟨ε, hε, w638862⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ η * w i := by
    by_cases w713276 : s.Nonempty
    · obtain ⟨j, hj, w159613⟩ := s.exists_min_image w w713276
      have hj' : 0 < w j := by simpa [hs] using hj
      exact ⟨η * w j, mul_pos hη hj', fun i hi => mul_le_mul_of_nonneg_left (w159613 i hi) hη.le⟩
    · exact ⟨1, one_pos, fun i hi => absurd ⟨i, hi⟩ w713276⟩
  set C' : Matrix κ s ℚ := C.submatrix id (fun i : s => (i : ι)) with hC'
  have hw' : (C'.map ((↑) : ℚ → ℝ)) *ᵥ (fun i : s => w i) = 0 := by
    funext r
    have hr := congrFun hw r
    simp only [mulVec, dotProduct, map_apply, Pi.zero_apply] at hr ⊢
    rw [← hr, hC']
    simp only [submatrix_apply, id_eq]
    rw [Finset.sum_coe_sort s (fun i => (C r i : ℝ) * w i), hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [hoff i (by simpa [hs] using h), mul_zero]
  obtain ⟨v, w573381, hvw⟩ := Matrix.w299480 C' hw' hε
  set u : ι → ℚ := fun i => if h : i ∈ s then v ⟨i, h⟩ else 0 with hu
  have w792005 : C *ᵥ u = 0 := by
    funext r
    have hr := congrFun w573381 r
    simp only [mulVec, dotProduct, Pi.zero_apply, hC', submatrix_apply, id_eq] at hr ⊢
    refine Eq.trans ?_ hr
    calc ∑ x, C r x * u x = ∑ x ∈ s, C r x * u x :=
          (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [hu, hi]).symm
      _ = ∑ x : s, C r x * u x := (Finset.sum_coe_sort s _).symm
      _ = ∑ x : s, C r x * v x := Finset.sum_congr rfl fun i _ => by simp [hu, i.2]
  have hbound : ∀ i, |(u i : ℝ) - w i| ≤ η * w i := by
    intro i
    by_cases hi : i ∈ s
    · have hui : (u i : ℝ) = (v ⟨i, hi⟩ : ℝ) := by simp [hu, hi]
      rw [hui]
      exact ((hvw ⟨i, hi⟩).trans_le (w638862 i hi)).le
    · have hui : u i = 0 := by simp [hu, hi]
      rw [hui, hoff i hi]
      simp
  set N : ℕ := ∏ i, (u i).den with hN
  have w595136 : 0 < N := Finset.prod_pos fun i _ => (u i).den_pos
  have hdvd : ∀ i, (u i).den ∣ N := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  set a : ι → ℤ := fun i => (u i).num * ((N / (u i).den : ℕ) : ℤ) with ha
  have hau : ∀ i, (a i : ℚ) = u i * N := by
    intro i
    have hd : ((u i).den : ℚ) ≠ 0 := by exact_mod_cast (u i).den_nz
    simp only [ha, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div (hdvd i) hd]
    conv_rhs => rw [← Rat.num_div_den (u i)]
    field_simp
  refine ⟨N, a, w595136, ?_, fun i => ?_⟩
  · have : (fun i => (a i : ℚ)) = (N : ℚ) • u := by
      funext i
      rw [hau i, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [this, Matrix.mulVec_smul, w792005, smul_zero]
  · have w271105 : (0 : ℝ) < N := by exact_mod_cast w595136
    have hcast : (a i : ℝ) / N = (u   i : ℝ) := by
      have : (a i : ℝ) = ((u i * N    : ℚ) : ℝ) := by rw [← hau i, Rat.cast_intCast]
      rw [this, Rat.cast_mul, Rat.cast_natCast]
      field_simp
    rw [hcast]
    exact hbound i
