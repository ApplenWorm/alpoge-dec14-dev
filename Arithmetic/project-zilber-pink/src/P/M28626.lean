import P.M39453

set_option autoImplicit false
noncomputable section
namespace w581521.w643685.w125289
export w581521.w643685 (w134706 v413262 w577144 v441415 w943200 w243048 w015360 w433464 w007594 w194740 w809348 v514832 w328365 w457180 w852311 w600750 w449764 w889322 w056619 w212028 w867876 w873392)
open Matrix Complex
theorem w091516 {m : ℕ} {A : w427199 m ℝ} {U : Set (w427199 m ℤ)} (h3 : A ^ 3 = -A) (s : A ∈ Submodule.span ℝ (w810138.w163463 '' U))
    (c : ∀ u ∈ U, ∀ u' ∈ U, u * u' = u' * u) {B : ℝ} {d : ℕ} {i j} (h : W.w134706 B (d * (I * A i j))) (l : (3 ^ m ^ 2 : ℕ) ≤ B) :
    w134706 B (d * (I * A i j)) := by
  classical
  obtain ⟨T, t1, t2⟩ := w069397 m ((Int.castRingHom ℂ).mapMatrix '' U) (by
    rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
    rw [← map_mul, ← map_mul, c u a v b])
  obtain ⟨L, l1, -, w079641⟩ := w236984.w059429 ext h.1.tower_top (T.image fun X => d * X i j) (y := B) (le_trans (Nat.cast_le.2
    (Finset.card_image_le.trans t1)) (by linarith [w720762 B])) fun σ _ => by
      let f := (σ.toRingHom.comp ofRealHom).mapMatrix (m := Fin m)
      refine Finset.mem_image.2 ⟨σ I • f A, t2 _ (Submodule.smul_mem _ _ ?_) ?_, by simp [f]⟩
      · refine Submodule.span_induction (p := fun X _ => f X ∈ _) ?_ (by simp) (fun _ _ _ _ a b => map_add f _ _ ▸ add_mem a b)
          (fun t X _ a => ?_) s
        · rintro _ ⟨u, a, rfl⟩
          exact Submodule.subset_span ⟨u, a, Matrix.ext fun i j => by simp [f, w810138.w163463]⟩
        · rw [show f (t • X) = σ t • f X from Matrix.ext fun i j => by simp [f]]
          exact Submodule.smul_mem _ _ a
      · rw [smul_pow, ← map_pow, ← map_pow, h3, I_pow_three, map_neg, map_neg, neg_smul_neg]
  exact .v376620 h l1 w079641 (by linarith [w720762 B])
theorem w223069 (h : w926680.w194740) : w194740 := fun m => by
  obtain ⟨c, h⟩ := h m
  refine ⟨c + 2 * 3 ^ m ^ 2, fun Q A U B q a s u => (h Q A U B q a s u).imp fun d e => ⟨e.1, e.2.1.trans
    (Nat.pow_le_pow_right (by omega) (by omega)), fun i j => ⟨?_, (e.2.2 i j).2⟩⟩⟩
  have l : Real.log 2 ≤ Real.log (B + 2) := Real.log_le_log two_pos (le_add_of_nonneg_left B.cast_nonneg)
  have w079641 := Real.log_two_gt_d9
  have c0 : (0 : ℝ) ≤ c * Real.log (B + 2) := mul_nonneg c.cast_nonneg (by linarith)
  have c1 : (3 : ℝ) ^ m ^ 2 ≤ 2 * 3 ^ m ^ 2 * Real.log (B + 2) := by nlinarith [show (0 : ℝ) < 3 ^ m ^ 2 by positivity]
  have c2 : (0 : ℝ) < 3 ^ m ^ 2 := by positivity
  exact w091516 a s (fun v b => (u v b).2.1) (W.w249835.mono (e.2.2 i j).1 (by push_cast; linarith)) (by push_cast; linarith)

end w581521.w643685.w125289
