import P.M69025

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w148133 {R ι : Type*} [CommRing R] (s : Finset ι) (p : ι → R[X]) (w : ι → ℕ)
    (h : ∀ i, (p i).natDegree ≤ w i) : (∏ i ∈ s, p i).natDegree ≤ ∑ i ∈ s, w i ∧
      (∏ i ∈ s, p i).coeff (∑ i ∈ s, w i) = ∏ i ∈ s, (p i).coeff (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨natDegree_mul_le_of_le (h a) ih.1, by rw [coeff_mul_add_eq_of_natDegree_le (h a) ih.1, ih.2]⟩

theorem w249007 {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (E : Matrix ι ι R[X])
    (u v : ι → ℕ) (h : ∀ a a', (E a a').natDegree ≤ u a + v a') : E.det.natDegree ≤ ∑ a, u a + ∑ a, v a ∧
      E.det.coeff (∑ a, u a + ∑ a, v a) = (Matrix.of fun a a' => (E a a').coeff (u a + v a')).det := by
  have hσ : ∀ σ : Equiv.Perm ι, (∏ i, E (σ i) i).natDegree ≤ ∑ a, u a + ∑ a, v a ∧
      (∏ i, E (σ i) i).coeff (∑ a, u a + ∑ a, v a) = ∏ i, (E (σ i) i).coeff (u (σ i) + v i) := fun σ => by
    rw [← Equiv.sum_comp σ u, ← Finset.sum_add_distrib]
    exact w148133 _ _ _ fun i => h _ _
  rw [Matrix.det_apply, Matrix.det_apply, finsetSum_coeff]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans (hσ σ).1,
    Finset.sum_congr rfl fun σ _ => ?_⟩
  rw [coeff_smul, (hσ σ).2]
  rfl

theorem w240582 {k : ℕ} (n : ℕ) (hk : 0 < k) :
    ∃ σ : Equiv.Perm (Fin k), ∀ a a' : Fin k, k ∣ n + a + a' ↔ σ a = a' := by
  have huniq : ∀ a b c : Fin k, k ∣ n + a + b → k ∣ n + a + c → b = c := fun a b c hb hc =>
    Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' (n + a)
      ((Nat.modEq_zero_iff_dvd.2 hb).trans (Nat.modEq_zero_iff_dvd.2 hc).symm)) b.2 c.2)
  have hex : ∀ a : Fin k, ∃ b : Fin k, k ∣ n + a + b := fun a => by
    refine ⟨⟨(n + a) * (k - 1) % k, Nat.mod_lt _ hk⟩, Nat.modEq_zero_iff_dvd.1 ?_⟩
    refine ((Nat.mod_modEq _ k).add_left _).trans (Nat.modEq_zero_iff_dvd.2 ⟨n + a, ?_⟩)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.succ_sub_one, Nat.succ_mul]
    ring
  choose τ hτ using hex
  have hinv : Function.Involutive τ := fun a => huniq _ _ _ (hτ _) (add_right_comm n a (τ a) ▸ hτ a)
  exact ⟨hinv.toPerm, fun a a' => ⟨huniq _ _ _ (hτ a), fun h => h ▸ hτ a⟩⟩

theorem w419851 (k m : ℕ) (hk : 0 < k) : ∃ c ≠ (0 : ℤ), ∀ G : Matrix (Fin k) (Fin k) ℂ[X],
    (∀ (a a' : Fin k) (e : ℕ), 2 * m + a + a' < e * k → (G a a').coeff e = 0) →
    (∀ (a a' : Fin k) (e : ℕ), 2 * m + a + a' = e * k → (G a a').coeff e = k) →
    ∃ D : ℂ[X], D.Monic ∧ D.natDegree + 1 = 2 * m + k ∧ G.det = C (c : ℂ) * D := by
  obtain ⟨σ, hσ⟩ := w240582 (2 * m) hk
  refine ⟨(k : ℤ) ^ k * Equiv.Perm.sign σ, mul_ne_zero (pow_ne_zero _ (by omega)) (Units.ne_zero _), ?_⟩
  intro G h₁ h₂
  have hs : ∑ a : Fin k, (m + a) + ∑ a : Fin k, (m + a) = (2 * m + k - 1) * k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have h := Finset.sum_range_id_mul_two (j + 1)
    rw [Finset.sum_range fun i => i] at h
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.succ_eq_add_one, Nat.add_sub_cancel, ← add_assoc] at h ⊢
    linarith
  obtain ⟨w795580, hc⟩ := w249007 ((expand ℂ k).toRingHom.mapMatrix G) (fun a => m + a)
    (fun a => m + a) fun a a' => natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
      change (expand ℂ k (G a a')).coeff n = 0
      rw [coeff_expand hk]
      split_ifs with h
      · exact h₁ _ _ _ (by rw [Nat.div_mul_cancel h]; omega)
      · rfl
  have hL : (Matrix.of fun a a' : Fin k => ((expand ℂ k).toRingHom.mapMatrix G a a').coeff (m + a + (m + a'))) =
      (k : ℂ) • σ.permMatrix ℂ := by
    ext a a'
    change (expand ℂ k (G a a')).coeff _ = _
    rw [coeff_expand hk, show m + a + (m + a') = 2 * m + a + a' by omega]
    by_cases h : k ∣ 2 * m + a + a'
    · rw [ite_eq_left h, h₂ _ _ _ (Nat.div_mul_cancel h).symm]
      simp [(hσ a a').1 h]
    · rw [ite_eq_right h]
      simp [mt (hσ a a').2 h]
  rw [hs, ← RingHom.map_det] at w795580 hc
  rw [hL, Matrix.det_smul, Matrix.det_permutation, Fintype.card_fin] at hc
  replace hc := (coeff_expand_mul hk G.det _).symm.trans hc
  replace w795580 := Nat.le_of_mul_le_mul_right ((natDegree_expand k G.det).symm.trans_le w795580) hk
  generalize hc' : (((k : ℤ) ^ k * Equiv.Perm.sign σ : ℤ) : ℂ) = c
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← hc] at hc'
  have hc0 : c ≠ 0 := by
    rw [← hc', hc]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hk.ne')) (Int.cast_ne_zero.2 (Units.ne_zero _))
  have hd := (natDegree_C_mul_le c⁻¹ G.det).trans w795580
  have h1 : (C c⁻¹ * G.det).coeff (2 * m + k - 1) = 1 := by rw [coeff_C_mul, hc', inv_mul_cancel₀ hc0]
  refine ⟨C c⁻¹ * G.det, monic_of_natDegree_le_of_coeff_eq_one _ hd h1, ?_, ?_⟩
  · rw [natDegree_eq_of_le_of_coeff_ne_zero hd (h1 ▸ one_ne_zero)]
    omega
  · rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]

end w439130.w705092.w742786
