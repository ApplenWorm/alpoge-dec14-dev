module
public import Mathlib

@[expose] public section

noncomputable section

namespace w387988.w607049

private theorem w267259 {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) {y : K} (hy : y ∈ A) {x : K}
    (hx : x ∈ Algebra.adjoin ℚ (insert y⁻¹ (A : Set K))) :
    ∃ k : ℕ, y ^ k * x ∈ A := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · refine ⟨1, ?_⟩
      by_cases h0 : y = 0 <;> simp [h0]
    · exact ⟨0, by simpa using hx⟩
  | algebraMap r => exact ⟨0, by simpa using A.algebraMap_mem r⟩
  | add x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    rw [show y ^ (k + l) * (x + z) = y ^ l * (y ^ k * x) + y ^ k * (y ^ l * z) by ring]
    exact A.add_mem (A.mul_mem (A.pow_mem hy l) hk) (A.mul_mem (A.pow_mem hy k) hl)
  | mul x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    rw [show y ^ (k + l) * (x * z) = (y ^ k * x) * (y ^ l * z) by ring]
    exact A.mul_mem hk hl

private theorem w795625 {K : Type} [Field K] [CharZero K] (A : Subalgebra ℚ K) {y : K}
    (hy : y ∈ A) {x : K} {k l : ℕ} (w794563 : k ≤ l) (hk : y ^ k * x ∈ A) : y ^ l * x ∈ A := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le w794563
  rw [show y ^ (k + j) * x = y ^ j * (y ^ k * x) by ring]
  exact A.mul_mem (A.pow_mem hy j) hk

theorem w895747 {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) {y : K} (hy : y ∈ A) (s : K)
    (h : IsIntegral (Algebra.adjoin ℚ (insert y⁻¹ (A : Set K))) s⁻¹) :
    ∃ N : ℕ, 0 < N ∧ IsIntegral A (y ^ N / s) := by
  classical
  obtain ⟨p, w527694, hp⟩ := h
  have hB : ∀ x : K, x ∈ Algebra.adjoin ℚ (insert y⁻¹ (A : Set K)) → ∃ k : ℕ, y ^ k * x ∈ A :=
    fun x hx => w267259 A hy hx
  choose! kf hkf using hB
  let f : Polynomial K := p.map (algebraMap _ K)
  have hfm : f.Monic := w527694.map _
  have w639332 : ∀ i, f.coeff i ∈ Algebra.adjoin ℚ (insert y⁻¹ (A : Set K)) := fun i => by
    simp only [f, Polynomial.coeff_map]
    exact (p.coeff i).2
  have w029106 : f.eval s⁻¹ = 0 := by
    simp only [f, ← Polynomial.eval₂_eq_eval_map]
    exact hp
  let k₀ := ∑ i ∈ Finset.range f.natDegree, kf (f.coeff i)
  let g := f.scaleRoots (y ^ k₀)
  have hgm : g.Monic := (Polynomial.monic_scaleRoots_iff _).2 hfm
  have hgA : ∀ i, g.coeff i ∈ A := by
    intro i
    simp only [g, Polynomial.coeff_scaleRoots]
    rcases lt_or_ge i f.natDegree with hi | hi
    · rw [← pow_mul, mul_comm]
      refine w795625 A hy ?_ (hkf _ (w639332 i))
      calc kf (f.coeff i) ≤ k₀ :=
            Finset.single_le_sum (f := fun j => kf (f.coeff j)) (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.2 hi)
        _ ≤ k₀ * (f.natDegree - i) := Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hi)
    · rw [Nat.sub_eq_zero_of_le hi, pow_zero, mul_one]
      rcases hi.eq_or_lt with hi | hi
      · rw [← hi, hfm.coeff_natDegree]
        exact A.one_mem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi]
        exact A.zero_mem
  have hlift : g ∈ Polynomial.lifts (algebraMap A K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun i => ⟨⟨_, hgA i⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hgm
  have hint : IsIntegral A (y ^ k₀ * s⁻¹) := by
    refine ⟨q, hqm, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hq, Polynomial.scaleRoots_eval_mul, w029106, mul_zero]
  have w110784 : IsIntegral A y := isIntegral_algebraMap (x := (⟨y, hy⟩ : A))
  refine ⟨k₀ + 1, Nat.succ_pos _, ?_⟩
  rw [show y ^ (k₀ + 1) / s = y * (y ^ k₀ * s⁻¹) by ring]
  exact w110784.mul hint

end w387988.w607049
