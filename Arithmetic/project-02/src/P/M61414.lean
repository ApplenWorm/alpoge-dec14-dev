module
public import P.M95356

@[expose] public section

noncomputable section
namespace w387988.w430892.w687076
open MvPolynomial w316152

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : w725540 law V)

theorem w018496 (w795580 : w603568) {W : Type} [AddCommGroup W] (φ : W →+ V) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : ℕ) (α : V →+ V), 0 < D → w550705 c α D → ∀ t₀ ∈ Set.range φ, α t₀ = 0 →
      C * D ^ dim c (Set.range φ) < addOrderOf t₀ → dim c (α '' Set.range φ) < dim c (Set.range φ) := by
  classical
  obtain ⟨C', hC'⟩ := w558616 c w795580 (Set.range φ)
  refine ⟨C' + 1, Nat.succ_pos _, ?_⟩
  rintro D α hD hα _ ⟨w₀, rfl⟩ hα₀ hlt
  by_contra w112245
  push Not at w112245
  set t₀ := φ w₀
  let Θ : Finset V := (Finset.range (addOrderOf t₀)).image fun j => j • t₀
  have hΘ : Θ.card = addOrderOf t₀ := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact nsmul_injOn_Iio_addOrderOf (Finset.mem_range.1 (Finset.mem_coe.1 hi))
      (Finset.mem_range.1 (Finset.mem_coe.1 hj)) hij
  have hle := hC' D α hD hα w112245 Θ
    (by
      intro t ht
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨⟨j • w₀, map_nsmul φ j w₀⟩, by rw [map_nsmul, hα₀, smul_zero]⟩)
    (by
      rintro _ ⟨w', rfl⟩ t ht
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨w' + j • w₀, by rw [map_add, map_nsmul]⟩)
  rw [hΘ] at hle
  have hpos : 0 < D ^ dim c (Set.range φ) := pow_pos hD _
  have : C' * D ^ dim c (Set.range φ) < (C' + 1) * D ^ dim c (Set.range φ) :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos
  omega

omit [Field κ] in
theorem w003761 {W : Type} [AddCommGroup W] (φ : W →+ V) (w537724 : ∀ w : W, IsOfFinAddOrder w)
    (w713276 : ∃ w, φ w ≠ 0) : ∃ (l b : ℕ) (w₀ : W), l.Prime ∧ l ^ b • w₀ = 0 ∧ φ w₀ ≠ 0 ∧
      ∀ (k : ℕ) (w : W), l ^ k • w = w₀ → l ^ k < addOrderOf (φ w) := by
  obtain ⟨w, hw⟩ := w713276
  have hN := (w537724 w).addOrderOf_pos
  have hu1 : addOrderOf (φ w) ≠ 1 := fun h => hw (AddMonoid.addOrderOf_eq_one_iff.1 h)
  obtain ⟨l, hl, hlu⟩ := Nat.exists_prime_and_dvd hu1
  obtain ⟨b, m₁, hm₁, hN'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' l hl.ne_one
  have w557862 : l ^ b • (m₁ • w) = 0 := by rw [smul_smul, ← hN', addOrderOf_nsmul_eq_zero]
  have w991573 : φ (m₁ • w) ≠ 0 := by
    intro h0
    rw [map_nsmul] at h0
    exact hm₁ (hlu.trans (addOrderOf_dvd_of_nsmul_eq_zero h0))
  refine ⟨l, b, m₁ • w, hl, w557862, w991573, fun k w788783 hwk => ?_⟩
  have hdvd : addOrderOf (φ w788783) ∣ l ^ (k + b) := by
    refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    rw [← map_nsmul, pow_add, mul_comm, ← smul_smul, hwk, w557862, map_zero]
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hl).1 hdvd
  rw [ha]
  by_contra hle
  push Not at hle
  apply w991573
  rw [← hwk, map_nsmul]
  have hak : a ≤ k := by
    by_contra h
    push Not at h
    exact absurd hle (not_le.2 (Nat.pow_lt_pow_right hl.one_lt h))
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (ha ▸ Nat.pow_dvd_pow l hak)

end w387988.w430892.w687076
