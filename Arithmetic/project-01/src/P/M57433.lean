import P.M99403
import P.M07651

set_option autoImplicit false

noncomputable section

open Module

namespace w341306.w618655

lemma w391934.v791119 (m : ℕ) (c : ℝ) (hcb : c ≤ (6 * m + 13) ^ m) :
    1 + 12 * c + 6 * m * c ≤ (6 * ((m + 1 : ℕ) : ℝ) + 13) ^ (m + 1) := by
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (1 : ℝ) ≤ (6 * m + 13) ^ m := one_le_pow₀ (by linarith)
  have h2 : ((6 : ℝ) * m + 13) ^ (m + 1) ≤ (6 * ((m + 1 : ℕ) : ℝ) + 13) ^ (m + 1) :=
    pow_le_pow_left₀ (by linarith) (by push_cast; linarith) _
  have h3 : (12 + 6 * m) * c ≤ (12 + 6 * m) * (6 * m + 13) ^ m := mul_le_mul_of_nonneg_left hcb (by linarith)
  rw [pow_succ] at h2
  nlinarith

lemma w391934.v044035 (m : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ c ≤ (6 * m + 13) ^ m ∧ ∀ (M V : Type) [AddCommGroup M] [Module.Finite ℤ M] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (Q : M →+ V), finrank ℤ M = m → (∀ x, x ≠ 0 → 1 ≤ ‖Q x‖) → ∃ v : Fin m → M,
      (∀ x, ∃ a : Fin m → ℤ, ∑ i, a i • v i = x) ∧ ∀ (a : Fin m → ℤ) j, |(a j : ℝ)| ≤ c * ‖Q (∑ i, a i • v i)‖ := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, by simp, fun M V _ _ _ _ Q hr h1 => ⟨Fin.elim0, fun x => ⟨Fin.elim0, ?_⟩, fun a j => j.elim0⟩⟩
    obtain ⟨a, ha, hx⟩ := Module.finrank_eq_zero_iff.1 hr x
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    by_contra h
    exact ha (w811975.w589363 Q h1 a x hx (Ne.symm h))
  | succ m ih =>
    obtain ⟨c, hc, hcb, ih⟩ := ih
    refine ⟨1 + 12 * c + 6 * m * c, by positivity, w391934.v791119 m c hcb, fun M V _ _ _ _ Q hr h1 => ?_⟩
    have w713276 : ∃ x : M, x ≠ 0 := by
      by_contra h
      have h0 : finrank ℤ M = 0 := Module.finrank_eq_zero_iff.2 fun x =>
        ⟨1, one_ne_zero, by rw [one_smul]; exact not_not.1 fun hx => h ⟨x, hx⟩⟩
      omega
    obtain ⟨x, hx, w159613⟩ := w811975.v576431 (fun y => ‖Q y‖) h1 w713276
    have hu := h1 x hx
    obtain ⟨t, w038255, ht⟩ := w811975.v379014 (Q x) (by linarith)
    obtain ⟨P, hP⟩ : ∃ P : M →+ V, ∀ y, P y = (6 : ℝ) • (Q y - t (Q y) • Q x) :=
      ⟨AddMonoidHom.mk' (fun y => (6 : ℝ) • (Q y - t (Q y) • Q x)) fun y z => by
        simp only [map_add]
        module, fun _ => rfl⟩
    have hN : ∀ y, ‖P y‖ = 6 * ‖Q y - t (Q y) • Q x‖ := fun y => by
      rw [hP, norm_smul, Real.norm_of_nonneg (by norm_num)]
    obtain ⟨M', _, π, Q', hs, hk, hQ⟩ := w811975.v687809 x P (by rw [hP, w038255, one_smul, sub_self, smul_zero])
    have : Module.Finite ℤ M' := Module.Finite.of_surjective π.toIntLinearMap hs
    have hr' := w811975.v301926 x π hs hk fun a ha => w811975.w589363 Q h1 a x ha hx
    have hlift : ∀ y', ∃ w, π w = y' ∧ |t (Q w)| ≤ 1 / 2 := fun y' => by
      obtain ⟨y, rfl⟩ := hs y'
      refine ⟨y - round (t (Q y)) • x, ?_, ?_⟩
      · rw [map_sub, (hk _).2 ⟨_, rfl⟩, sub_zero]
      · simp only [map_sub, map_zsmul, w038255, zsmul_eq_mul, mul_one]
        exact abs_sub_round _
    have w860464 : ∀ y', y' ≠ 0 → 1 ≤ ‖Q' y'‖ := fun y' hy => by
      obtain ⟨w, rfl, hw⟩ := hlift y'
      have h2 : ‖Q x‖ ≤ 3 / 2 * ‖Q w‖ := w159613 w fun h => hy (by rw [h, map_zero])
      have h3 := norm_add_le (Q w - t (Q w) • Q x) (t (Q w) • Q x)
      rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at h3
      have h4 := mul_le_mul_of_nonneg_right hw (norm_nonneg (Q x))
      rw [hQ, hN]
      linarith
    have hle : ∀ y, ‖Q' (π y)‖ ≤ 12 * ‖Q y‖ := fun y => by
      have h3 := norm_sub_le (Q y) (t (Q y) • Q x)
      rw [norm_smul, Real.norm_eq_abs] at h3
      rw [hQ, hN]
      linarith [ht (Q y)]
    obtain ⟨v, w573381, hb⟩ := ih M' V Q' (by omega) w860464
    choose w hw hw' using fun i => hlift (v i)
    have hπ : ∀ a : Fin m → ℤ, π (∑ i, a i • w i) = ∑ i, a i • v i := fun a => by
      simp only [map_sum, map_zsmul, hw]
    refine ⟨Fin.cons x w, fun y => ?_, fun a j => ?_⟩
    · obtain ⟨a, ha⟩ := w573381 (π y)
      obtain ⟨k, hk'⟩ := (hk (y - ∑ i, a i • w i)).1 (by rw [map_sub, hπ, ha, sub_self])
      refine ⟨Fin.cons k a, ?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [hk', sub_add_cancel]
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      generalize hy : a 0 • x + ∑ i, a (Fin.succ i) • w i = y
      have h0 := norm_nonneg (Q y)
      have w924030 := mul_nonneg hc h0
      have h2 : ∀ i, |(a (Fin.succ i) : ℝ)| ≤ 12 * (c * ‖Q y‖) := fun i => by
        have h3 := hb (fun i => a (Fin.succ i)) i
        have h4 : π y = ∑ i, a (Fin.succ i) • v i := by
          rw [← hy, map_add, (hk _).2 ⟨_, rfl⟩, zero_add, hπ]
        rw [← h4] at h3
        linarith [mul_le_mul_of_nonneg_left (hle y) hc]
      refine Fin.cases ?_ (fun i => ?_) j
      · have h3 : (a 0 : ℝ) = t (Q y) - ∑ i, (a (Fin.succ i) : ℝ) * t (Q (w i)) := by
          simp only [← hy, map_add, map_sum, map_zsmul, w038255, zsmul_eq_mul, mul_one, add_sub_cancel_right]
        have h4 : |∑ i, (a (Fin.succ i) : ℝ) * t (Q (w i))| ≤ m * (6 * (c * ‖Q y‖)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have h5 := Finset.sum_le_card_nsmul Finset.univ (fun i => |(a (Fin.succ i) : ℝ) * t (Q (w i))|)
            (6 * (c * ‖Q y‖)) fun i _ => by
              rw [abs_mul]
              linarith [mul_le_mul (h2 i) (hw' i) (abs_nonneg _) (by positivity)]
          simpa using h5
        have h5 : |t (Q y)| ≤ ‖Q y‖ := le_trans (le_mul_of_one_le_right (abs_nonneg _) hu) (ht _)
        have w911673 := abs_sub (t (Q y)) (∑ i, (a (Fin.succ i) : ℝ) * t (Q (w i)))
        rw [h3]
        linarith
      · have h3 : 0 ≤ (m : ℝ) * (c * ‖Q y‖) := by positivity
        linarith [h2 i]

theorem w573391 : w032391 := fun m M V _ _ _ _ _ Q hr h1 => by
  obtain ⟨c, -, hc, h⟩ := w391934.v044035 m
  obtain ⟨v, w573381, hb⟩ := h M V Q hr h1
  exact w811975.v469795 (fun x => (6 * m + 13) ^ m * ‖Q x‖) (by simp) v w573381 fun a j =>
    (hb a j).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

end w341306.w618655
