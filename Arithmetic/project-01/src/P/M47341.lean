import P.M86570
import P.M60607
import P.M79515
import P.M70743

namespace w595962.v240081

open w242173.K w242173.K.w561525 Height Module w123946

open private w316035 from P.M79515

namespace w011453

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {a : V (Fin g)} {L : Type} [Field L] [NumberField L]
  {i : L →+* ℂ} {y : ℕ → w529675 (Fin g) N → L}

theorem w390703 (h : w421579 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N)
    (hy : ∀ j, v760179 i (y j) (v779970 N Ω (j • a))) : ∃ C : ℝ, ∀ m n, n ≤ m →
      logHeight (y (m + n)) + logHeight (y (m - n)) ≤ 2 * logHeight (y m) + 2 * logHeight (y n) + C := by
  obtain ⟨w, hw, rel⟩ := w316035 h N₀ hN
  choose κ w568087 hκ using hy
  have val (j b) : v779970 N Ω (j • a) b = κ j * i (y j b) := congrFun (hκ j) b
  have ne (j) : y j ≠ 0 := fun e => w971493 h (even_iff_two_dvd.2 (.trans (by decide) hN)) N₀ (j • a)
    (funext fun b => by rw [val, e, Pi.zero_apply, map_zero, mul_zero, Pi.zero_apply])
  have zero (b) : v779970 N Ω 0 b = κ 0 * i (y 0 b) := by rw [← val, zero_smul]
  let z : w529675 (Fin g) N → L := fun b => y 0 (w b)
  have z₀ (b) : z b ≠ 0 := fun e => hw b (by rw [zero, show y 0 (w b) = 0 from e, map_zero, mul_zero])
  have cancel (j) : y j * z * z⁻¹ = y j := funext fun b => mul_inv_cancel_right₀ (z₀ b) _
  have ne' (j) : y j * z ≠ 0 := fun e => ne j (by rw [← cancel, e, zero_mul])
  have pair (j) : (fun t : w529675 (Fin g) N × w529675 (Fin g) N => y j t.1 * y j t.2) ≠ 0 :=
    (Function.ne_iff.1 (ne j)).elim fun b hb => Function.ne_iff.2 ⟨(b, b), mul_ne_zero hb hb⟩
  refine ⟨2 * logHeight z⁻¹ + Fintype.card (w529675 (Fin g) 2) * finrank ℚ L, fun m n hnm => ?_⟩
  have k := w446921 (δ := w529675 (Fin g) 2) i
    (X := fun b : w529675 (Fin g) N × w529675 (Fin g) N => (y (m + n) * z) b.1 * (y (m - n) * z) b.2)
    (Y := fun t : (w529675 (Fin g) N × w529675 (Fin g) N) × w529675 (Fin g) N × w529675 (Fin g) N =>
      y n t.1.1 * y n t.1.2 * (y m t.2.1 * y m t.2.2))
    ((Function.ne_iff.1 (pair n)).elim fun s hs => (Function.ne_iff.1 (pair m)).elim fun t ht =>
      Function.ne_iff.2 ⟨(s, t), mul_ne_zero hs ht⟩)
    (c := 2 ^ g * (κ (m + n) * κ 0 * (κ (m - n) * κ 0)) / (κ n * κ n * (κ m * κ m)))
    (by simp [w568087]) fun b => by
      obtain ⟨u, t, hu, e⟩ := rel (m • a) (n • a) b
      rw [← add_smul, sub_eq_iff_eq_add.2 (by rw [← add_smul, Nat.sub_add_cancel hnm] :
        m • a = (m - n) • a + n • a)] at e
      simp only [val, zero] at e
      refine ⟨u, t, hu, ?_⟩
      rw [div_mul_eq_mul_div, div_eq_iff (by simp [w568087]), Finset.sum_mul]
      simp only [Pi.mul_apply, map_mul, z]
      exact Eq.trans (by ring) (e.trans (Finset.sum_congr rfl fun d _ => by ring))
  rw [logHeight_fun_mul_eq (ne' _) (ne' _), logHeight_fun_mul_eq (pair n) (pair m),
    logHeight_fun_mul_eq (ne _) (ne _), logHeight_fun_mul_eq (ne _) (ne _)] at k
  have k₁ (j) : logHeight (y j) ≤ logHeight (y j * z) + logHeight z⁻¹ :=
    (congrArg _ (cancel j).symm).trans_le (logHeight_mul_le _ _)
  linarith [k₁ (m + n), k₁ (m - n)]

end w011453

theorem w807302 : w011453 := by
  intro g N Ω a L _ _ i y h N₀ hN hy
  obtain ⟨C, par⟩ := w011453.w390703 h N₀ hN hy
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) hN)
  exact w011453.w426526 (C := C) (D := 3 * logHeight (y 0) + 4 ^ g * finrank ℚ L) par fun j =>
    by linarith [w816176 h N₀ even (hy j) (mul_smul 2 j a ▸ hy (2 * j)) (zero_smul ℕ a ▸ hy 0)]

end w595962.v240081
