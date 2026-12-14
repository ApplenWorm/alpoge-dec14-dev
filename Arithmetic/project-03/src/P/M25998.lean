module
public import P.M41089
public import P.M83791
public import P.M49944

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061

section Bounds

private lemma w022825 : Monotone w627449 := fun a b h => by
  unfold w627449
  exact Nat.pow_le_pow_left (by omega) 4

private lemma w818855 (x : ℕ) : x + 1 ≤ w627449 x := by
  unfold w627449
  calc x + 1 ≤ 4 * (x + 1) := by omega
    _ = (4 * (x + 1)) ^ 1 := (pow_one _).symm
    _ ≤ (4 * (x + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

private lemma w545485 (g : ℕ) :
    w826187 g (w023100 g) ≤ w627449^[4] (g + 1) := by
  have h4 : w627449^[4] (g + 1) =
      w627449 (w627449 (w627449 (w627449 (g + 1)))) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  obtain ⟨R, hR⟩ : ∃ R, R = w627449 (w627449 (g + 1)) := ⟨_, rfl⟩
  rw [h4, ← hR]
  have hs1 : w627449 g ≤ w627449 (g + 1) := w022825 (by omega)
  have w048101 : w627449 g ≤ R := by
    rw [hR]
    exact hs1.trans ((Nat.le_succ _).trans (w818855 _))
  have hrR : w627449 (w627449 g) ≤ R := by
    rw [hR]
    exact w022825 hs1
  have w939040 : g + 2 ≤ R := by
    rw [hR]
    exact (w818855 (g + 1)).trans ((Nat.le_succ _).trans (w818855 _))
  have hR1 : 1 ≤ R := by omega
  have w870891 : R ≤ R ^ 3 := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ 3 := Nat.pow_le_pow_right hR1 (by norm_num)
  have hc : w023100 g ≤ R ^ 3 := by
    unfold w023100
    calc w627449 (w627449 g) * w627449 g * (g + 2) ≤ R * R * R :=
          Nat.mul_le_mul (Nat.mul_le_mul hrR w048101) w939040
      _ = R ^ 3 := by ring
  unfold w826187
  have hx : g + w023100 g + 1 ≤ 3 * R ^ 3 := by omega
  have w462571 : (R : ℕ) ^ 15 ≤ (R + 1) ^ 16 :=
    (Nat.pow_le_pow_left (Nat.le_succ R) 15).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  calc 100 * (g + w023100 g + 1) ^ 5 ≤ 100 * (3 * R ^ 3) ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hx 5)
    _ = 24300 * R ^ 15 := by ring
    _ ≤ 4 ^ 20 * (R + 1) ^ 16 := Nat.mul_le_mul (by norm_num) w462571
    _ = (4 * (4 * (R + 1)) ^ 4) ^ 4 := by ring
    _ ≤ (4 * ((4 * (R + 1)) ^ 4 + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = w627449 (w627449 R) := by unfold w627449; ring

end Bounds

section w991617
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma w645148 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : v208099 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, w259668.trans hg,
    fun i j => (w318764 i j).trans hH, fun j => (w081617 j).trans hH, he⟩

private lemma w079567 (P : F[X][X]) : 0 ≤ v319926 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

end w991617

theorem w483875 : w668120 := by
  intro hinv F K _ _ _ _ P t y f D g H hP hD w795580 hH hf m
  have w152520 : 0 ≤ H := (w079567 P).trans hH
  have w571671 := w826315 hD w152520 hf (w935378 hinv hP hD w795580 hH) m
  have hle := w545485 g
  refine w645148 w571671 (Nat.mul_le_mul_right _ hle) ?_
  have w463900 : 0 ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  have hle' : (w826187 g (w023100 g) : ℝ) ≤ (w627449^[4] (g + 1) : ℕ) := by
    exact_mod_cast hle
  gcongr

end w387988.w897473
