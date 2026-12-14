import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M15334

noncomputable section

namespace w439130.w705092.w374723

open NumberField Height Module w439130.V w439130.V.w618655 v746865
open NumberField Height Module w439130.V w439130.V.w618655 v746865

namespace w203581

theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (hx : w536890 e t) : w536890 e' t := by
  obtain ⟨H, h0, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, h0, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, h3⟩

theorem w773384 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 4 * b + 3 ≤ G b := by
  have h1 := hG.2 b
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem w016201 {G : ℕ → ℕ} (hG : w767388 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((w773384 hG _).trans' (by omega))

theorem v312080 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (w016201 hG k b)

theorem w427178 (g s : ℕ) (hs : 4 * g + 3 ≤ s) :
    1 ≤ (1 + 1 / ((g : ℝ) + 1)) * (1 - 2 / ((s : ℝ) + 1)) := by
  have hs' : (4 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
  have ha : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have e : (1 + 1 / ((g : ℝ) + 1)) * (1 - 2 / ((s : ℝ) + 1)) =
      (((g : ℝ) + 2) * ((s : ℝ) - 1)) / (((g : ℝ) + 1) * ((s : ℝ) + 1)) := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity)]
  have hg0 : (0 : ℝ) ≤ g := by positivity
  nlinarith

end w203581

theorem w203581 : w378288 := by
  intro w903181 norm G G₁ G' hG hlift hdesc w432456 g d w375690 F _ _ y hy
  have hr0 : 0 < finrank ℚ F := Module.finrank_pos
  have hr : (1 : ℝ) ≤ (finrank ℚ F : ℝ) := by exact_mod_cast hr0
  have w967578 : (0 : ℝ) < (finrank ℚ F : ℝ) := by linarith
  have hL : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h1
  have hP : 0 ≤ w563039 (w079489 y) := (w903181.1 F (w079489 y) (w079489 y)).1
  have ht : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have := Real.log_nonneg hr
    linarith
  have hε : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  have w316566 : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g := by positivity
    linarith
  have hB0 : (0 : ℝ) ≤ (G' g : ℝ) := by positivity
  have w573381 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ) :=
    Real.one_le_rpow ht hB0
  have hA : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) :=
    div_nonneg hL w967578.le
  rcases norm F d y hy with h0 | ⟨d', y', rfl, hy', w918091, w860464, w005232, hdiff⟩
  · rw [h0, zero_div]
    refine add_nonneg (mul_nonneg (by linarith) (div_nonneg hP w967578.le)) (mul_nonneg hB0 ?_)
    linarith
  obtain ⟨s, X, hs, hsG, w887369, hspec, w647923⟩ := hdesc (4 * g + 3) d' F y' (by omega) hy' w918091 w860464
  have w391614 : G s ≤ G^[9] s := w203581.v312080 hG (i := 1) (by norm_num) s
  rcases w432456 s d' X w887369 F y' hy' hspec with hE | hineq
  · exact absurd (w203581.w211533 w391614 hE) w647923
  simp only [] at hineq
  rw [w005232] at hineq
  have hG₁ := hlift.1
  have w083233 : 2 * G s + 1 ≤ G' g := by
    have a1 : G s ≤ G₁ (4 * g + 3) := w391614.trans hsG
    have a2 : G₁ (4 * g + 3) ≤ G₁ (G₁ g) :=
      hG₁.1 (w203581.w773384 hG₁ g)
    have a3 : 2 * G₁ (G₁ g) + 1 ≤ G₁ (G₁ (G₁ g)) := by
      have := w203581.w773384 hG₁ (G₁ (G₁ g))
      omega
    have w560602 : G₁^[3] g ≤ G₁^[99] g := w203581.v312080 hG₁ (by norm_num) g
    have w531508 := hlift.2 g
    have w142267 : G₁^[3] g = G₁ (G₁ (G₁ g)) := rfl
    omega
  have w555264 : 2 * (G s : ℝ) + 1 ≤ (G' g : ℝ) := by exact_mod_cast w083233
  have w241985 : (0 : ℝ) ≤ (G s : ℝ) := by positivity
  have hu1 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ (G s) := one_le_pow₀ ht
  have huv : (1 + Real.log (finrank ℚ F)) ^ (G s) ≤
      (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have w767044 : 0 ≤ logHeight y' / (finrank ℚ F : ℝ) := div_nonneg (logHeight_nonneg y') w967578.le
  have w036682 := w203581.w427178 g s hs
  have hc0 : 0 ≤ 1 - 2 / ((s : ℝ) + 1) := by
    have : (4 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
    rw [sub_nonneg, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g := by positivity
    linarith
  have hd : w266979 y / (finrank ℚ F : ℝ) ≤ logHeight y' / (finrank ℚ F : ℝ) + 1 := by
    rw [div_add_one w967578.ne', div_le_div_iff_of_pos_right w967578]
    exact hdiff
  set h := logHeight y' / (finrank ℚ F : ℝ)
  set Q := w563039 (w079489 y) / (finrank ℚ F : ℝ)
  set A := Real.log |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ)
  set u := (1 + Real.log (finrank ℚ F)) ^ (G s)
  set v := (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ)
  set ε := 1 / ((g : ℝ) + 1)
  set c := 1 - 2 / ((s : ℝ) + 1)
  have hQ : 0 ≤ Q := div_nonneg hP w967578.le
  have w076856 : 0 ≤ (G s : ℝ) * (A + u) := mul_nonneg w241985 (by linarith)
  have h1 : h ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) := by
    calc h ≤ h * ((1 + ε) * c) := le_mul_of_one_le_right w767044 w036682
      _ = (1 + ε) * (c * h) := by ring
      _ ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) :=
          mul_le_mul_of_nonneg_left hineq (by linarith)
  have h2 : (1 + ε) * ((G s : ℝ) * (A + u)) + 1 ≤ (G' g : ℝ) * (A + v) := by
    have w747348 : (1 + ε) * ((G s : ℝ) * (A + u)) ≤ 2 * ((G s : ℝ) * (A + v)) := by
      apply mul_le_mul (by linarith) _ w076856 (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith) w241985
    have w583709 : (2 * (G s : ℝ) + 1) * (A + v) ≤ (G' g : ℝ) * (A + v) :=
      mul_le_mul_of_nonneg_right w555264 (by linarith)
    nlinarith
  calc w266979 y / (finrank ℚ F : ℝ) ≤ h + 1 := hd
    _ ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) + 1 := by linarith
    _ = (1 + ε) * Q + ((1 + ε) * ((G s : ℝ) * (A + u)) + 1) := by ring
    _ ≤ (1 + ε) * Q + (G' g : ℝ) * (A + v) := by linarith

end w439130.w705092.w374723
