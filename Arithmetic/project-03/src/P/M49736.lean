module
public import P.M82179

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

private theorem w289091 {L D H : ℕ} {C' : Fin L → Fin D → ℤ} {M : ℤ}
    (w646646 : M ≠ 0)
    (hM : ∀ (v : Fin L → ℤ) (V : ℕ), (∀ r, |v r| ≤ V) →
        (∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d) →
          ∃ y : Fin D → ℤ, (∀ r, ∑ d, C' r d * y d = M * v r) ∧
            ∀ d, |y d| ≤ L * w776621 L H * V)
    (u : Fin L → ℤ) (V : ℕ) (hu : ∀ r, |u r| ≤ V) (hdvd : ∀ r, M ∣ u r)
    (t : Fin D → ℚ) (ht : ∀ r, (u r : ℚ) = ∑ d, (C' r d : ℚ) * t d) :
    ∃ y : Fin D → ℤ, (∀ r, ∑ d, C' r d * y d = u r) ∧
      ∀ d, |y d| ≤ L * w776621 L H * V := by
  obtain ⟨v, huv⟩ : ∃ v : Fin L → ℤ, ∀ r, u r = M * v r :=
    ⟨fun r => u r / M, fun r => (Int.mul_ediv_cancel' (hdvd r)).symm⟩
  have w012497 : ∀ r, |v r| ≤ V := by
    intro r
    refine le_trans ?_ (hu r)
    rw [huv r, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs w646646)
  have hMq : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr w646646
  have hvt : ∃ s : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * s d := by
    refine ⟨fun d => t d / M, fun r => ?_⟩
    have h := ht r
    rw [huv r, Int.cast_mul] at h
    calc (v r : ℚ) = (M : ℚ) * v r / M := (mul_div_cancel_left₀ _ hMq).symm
      _ = (∑ d, (C' r d : ℚ) * t d) / M := by rw [h]
      _ = ∑ d, (C' r d : ℚ) * (t d / M) := by
        rw [Finset.sum_div]
        simp_rw [mul_div_assoc]
  obtain ⟨y, hy, hyb⟩ := hM v V w012497 hvt
  exact ⟨y, fun r => by rw [hy r, ← huv r], hyb⟩

theorem w129970 : w527533 := by
  intro w006444 hCF L D H C' hC
  obtain ⟨M, w646646, w269173, hM⟩ := w006444 L D H C' hC
  obtain ⟨f, w369937, hf⟩ := hCF L D H C' hC
  refine ⟨M, f, w646646, w269173, w369937, fun w => ⟨?_, ?_⟩, fun w W hw hz => ?_⟩
  · rintro ⟨z, hz⟩
    refine ⟨(hf w).mpr ⟨fun d => (z d : ℚ), fun r => ?_⟩, z, fun r => by simp [hz r]⟩
    rw [← hz r]
    push_cast
    rfl
  · rintro ⟨w365541, z₀, hz₀⟩
    obtain ⟨t, ht⟩ := (hf w).mp w365541
    obtain ⟨u, hu⟩ : ∃ u : Fin L → ℤ, ∀ r, u r = w r - ∑ d, C' r d * z₀ d := ⟨_, fun _ => rfl⟩
    have huV : ∀ r, |u r| ≤ ((∑ r, (u r).natAbs : ℕ) : ℤ) := fun r => by
      rw [← Int.natCast_natAbs]
      exact_mod_cast Finset.single_le_sum (f := fun r => (u r).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have hut : ∀ r, (u r : ℚ) = ∑ d, (C' r d : ℚ) * (t d - z₀ d) := fun r => by
      rw [hu r]
      push_cast
      rw [ht r, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    obtain ⟨y, hy, -⟩ := w289091 w646646 hM u _ huV
      (fun r => by rw [hu r]; exact hz₀ r) _ hut
    refine ⟨z₀ + y, fun r => ?_⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy r, hu r]
    ring
  · obtain ⟨z, hz⟩ := hz
    obtain ⟨z₀, k, w579332, hz₀⟩ : ∃ z₀ k : Fin D → ℤ, (∀ d, z d = z₀ d + M * k d) ∧
        ∀ d, |z₀ d| ≤ w776621 L H :=
      ⟨fun d => z d % M, fun d => z d / M, fun d => by simp only [Int.emod_def]; ring, fun d => by
        rw [abs_of_nonneg (Int.emod_nonneg _ w646646)]
        exact ((Int.emod_lt_abs _ w646646).trans_le w269173).le⟩
    obtain ⟨u, hu⟩ : ∃ u : Fin L → ℤ, ∀ r, u r = w r - ∑ d, C' r d * z₀ d := ⟨_, fun _ => rfl⟩
    have w450696 : ∀ r, u r = M * ∑ d, C' r d * k d := fun r => by
      rw [hu r, ← hz r, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [w579332 d]
      ring
    have hut : ∀ r, (u r : ℚ) = ∑ d, (C' r d : ℚ) * ((M : ℚ) * k d) := fun r => by
      rw [w450696 r]
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    have huV : ∀ r, |u r| ≤ ((W + D * (H + 1) * w776621 L H : ℕ) : ℤ) := fun r => by
      have hs : |∑ d, C' r d * z₀ d| ≤ ∑ _d : Fin D, ((H : ℤ) + 1) * w776621 L H := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [abs_mul]
        exact mul_le_mul ((hC r d).trans (by linarith)) (hz₀ d) (abs_nonneg _) (by positivity)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      have hw' := hw r
      have hsub : |u r| ≤ |w r| + |∑ d, C' r d * z₀ d| := by
        rw [hu r]
        exact abs_sub _ _
      push_cast
      nlinarith
    obtain ⟨y, hy, hyb⟩ := w289091 w646646 hM u _ huV
      (fun r => by rw [w450696 r]; exact dvd_mul_right M _) _ hut
    refine ⟨z₀ + y, fun r => ?_, fun d => ?_⟩
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy r, hu r]
      ring
    · have hy' := hyb d
      push_cast at hy'
      exact (abs_add_le _ _).trans (add_le_add (hz₀ d) hy')

end w439130.v447140.v804606
