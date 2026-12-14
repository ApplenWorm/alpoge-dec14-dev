module
public import P.M95341
public import P.M03760
public import P.M53315

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w351061 w439130.V.w618655 w387988.w233111 w387988.w897473

private theorem w999110 {W H M K : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hK : 1 ≤ K)
    (h : W - 1 ≤ (405 * H + 400 * W + 450) / (10 ^ 4 * K + 1) + M) : W ≤ H / K + 2 * M + 10 := by
  have hK0 : 0 < K := by linarith
  have hD : 0 < 10 ^ 4 * K + 1 := by positivity
  rw [div_add' _ _ _ hD.ne', le_div_iff₀ hD] at h
  set U := H / K with hU
  have w107961 : H = U * K := by rw [hU, div_mul_cancel₀ _ hK0.ne']
  have w416294 : 0 ≤ U := div_nonneg hH hK0.le
  rw [w107961] at h
  have hpos : 0 < 10 ^ 4 * K - 399 := by linarith
  refine le_of_mul_le_mul_right ?_ hpos
  nlinarith [mul_nonneg w416294 (sub_nonneg.2 hK), mul_nonneg hM (sub_nonneg.2 hK)]

theorem w493569 : w737514 := by
  intro hloc _ w376021 N Q err w423081 k F _ _ a b c T hQ hc hΔ hT hcard
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = 10 ^ 4 * (k + 1) := ⟨_, rfl⟩
  rw [← hg] at hQ hcard
  set T' : Set ((Unit ⊕ Fin 4 → F) × (Unit → Unit ⊕ Fin 4 → F)) :=
    (fun p : F × F => (w772291 a p.1 p.2, w431041 a p.1 p.2)) ''
      {p ∈ T | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 3 * p.1 ^ 2 + a ≠ 0 ∧ p.1 + 1 ≠ 0 ∧ p.2 + 1 ≠ 0} with hT'
  have w363338 : ∀ q ∈ T', w768047 w738072 (w407154 a b c) q.1 q.2 := by
    rintro _ ⟨p, ⟨hpT, -, hy, -⟩, rfl⟩
    exact w849824 c (hT p hpT).1 hy
  have w692779 : v527894 (N g) T' := by
    intro H hH w795580
    obtain ⟨P, hP0, hPdeg, w830181⟩ := w287431 H hH
    have hle : ((2 * P.natDegree + 20 : ℕ) : ℕ∞) ≤ ((2 * N g + 20 : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : 2 * P.natDegree + 20 ≤ 2 * N g + 20)
    obtain ⟨p, hpT, hPp, hx, hy, hdy, hx1, hy1⟩ :=
      w244927 hP0 (fun p hp => (hT p hp).1) (hle.trans_lt hcard)
    refine ⟨_, ⟨p, ⟨hpT, hx, hy, hdy, hx1, hy1⟩, rfl⟩, ?_⟩
    have hcomp : w772291 a p.1 p.2 ∘ Sum.inl = fun _ => p.1 := rfl
    rw [hcomp, ← w830181]
    exact hPp
  have w227511 : Fintype.card (Fin 5 ⊕ Unit ⊕ Fin 4) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, hg]
    omega
  obtain ⟨q, w330425, w740289⟩ := w423081 g (Fin 5) Unit (Fin 4) w738072 w227511
    (w124496 (by omega)) F hQ (w407154 a b c) T' w363338 w692779
  obtain ⟨p, ⟨hpT, hx, hy, hdy, hx1, hy1⟩, rfl⟩ := w330425
  refine ⟨p, hpT, ?_⟩
  have w459568 := (hT p hpT).1
  have w291673 := w866929 hloc hc hΔ w459568 hx hy hdy hx1 hy1
    (fun w w911673 w351557 ha hb hD => (hT p hpT).2 w w911673 w351557 ha hb hD) w740289
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have w579870 : (0 : ℝ) < finrank ℚ F := by linarith
  have hl : ∀ z : F, logHeight₁ z = finrank ℚ F * ht z := fun z => by
    rw [ht, mul_div_cancel₀ _ w579870.ne']
  have hnn : ∀ z : F, 0 ≤ ht z := fun z => div_nonneg (zero_le_logHeight₁ z) w579870.le
  have hsum := w534072 a b c p.1 p.2
  have hxy := (w376021 F a b p.1 p.2 w459568 hΔ).1
  simp only [hl, ← Finset.mul_sum] at w291673
  set S := ∑ j, ht (w407154 a b c j) + ∑ l, ht (w772291 a p.1 p.2 l) with hS
  set e := err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) with he
  set M := max 0 e with hM
  have w646646 : 0 ≤ M := le_max_left _ _
  have hed : e / finrank ℚ F ≤ M := (div_le_div_of_nonneg_right (le_max_right 0 e) w579870.le).trans
    (div_le_self w646646 w110546)
  have hE : (1 / ((g : ℝ) + 1) * (finrank ℚ F * ∑ j, ht (w407154 a b c j) +
      finrank ℚ F * ∑ l, ht (w772291 a p.1 p.2 l)) + e) / finrank ℚ F = S / ((g : ℝ) + 1) + e / finrank ℚ F := by
    rw [hS]
    field_simp
  rw [hE] at w291673
  have w333139 : (g : ℝ) + 1 = 10 ^ 4 * ((k : ℝ) + 1) + 1 := by
    rw [hg]
    push_cast
    ring
  have w886785 : S ≤ 405 * (ht a + ht b + ht c) + 400 * w557612 a b p.1 + 450 := by
    nlinarith [hnn a, hnn b, hnn c, hnn p.1, hnn p.2]
  have w453817 : 0 < (g : ℝ) + 1 := by positivity
  have w137697 : w557612 a b p.1 - 1 ≤
      (405 * (ht a + ht b + ht c) + 400 * w557612 a b p.1 + 450) / (10 ^ 4 * ((k : ℝ) + 1) + 1) + M := by
    rw [← w333139]
    calc w557612 a b p.1 - 1 ≤ S / ((g : ℝ) + 1) + e / finrank ℚ F := w291673
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right w886785 w453817.le) hed
  have hfin := w999110 (add_nonneg (add_nonneg (hnn a) (hnn b)) (hnn c)) w646646
    (by have := k.cast_nonneg (α := ℝ); linarith) w137697
  rwa [hM, he, hg] at hfin

end w387988.Integral
