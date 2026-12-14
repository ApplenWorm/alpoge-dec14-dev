module
public import P.M98327
import P.M75433
import P.M10793
import P.M08182

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w351061 w439130.V.w618655 w387988.w233111 w387988.w897473

private lemma w865587 (x y : ℤ) (i : Fin 4) :
    w848329 x y ((![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) i) =
      ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) := by
  fin_cases i <;> simp [w848329]

private lemma w460040 (n : ℕ) (φ : ℤ[X]) (x y : ℤ)
    (w412930 : ((w011551 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0) (i : Fin 4) :
    w015344 (w848329 x y) (w509647 n φ x y)
        (fun _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) i) =
      1 / ((w011551 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) *
        ![((w011551 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / x, -((w011551 (n - 1) (derivative φ) x y : ℤ) : ℚ) / y,
      ((w011551 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / (x + 1),
      -((w011551 (n - 1) (derivative φ) x y : ℤ) : ℚ) / (y + 1)] i := by
  fin_cases i <;> simp [w015344, Matrix.det_unique, w848329, w509647] at w412930 ⊢ <;> field_simp

theorem w600731 {n : ℕ} (hn : 1 ≤ n) {φ : ℤ[X]} {m x y R : ℤ} {B E : ℝ} (hm : m ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (heq : w011551 n φ x y = m)
    (w412930 : w011551 (n - 1) (n • φ - X * derivative φ) x y ≠ 0) (hR : R ≠ 0)
    (w157548 : ∀ q : ℤ, q ∣ w011551 (n - 1) (derivative φ) x y → q ∣ w011551 (n - 1) (n • φ - X * derivative φ) x y → q ∣ R)
    (w564680 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |((w011551 (n - 1) (derivative φ) x y : ℤ) : ℝ)|
      |((w011551 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℝ)|)
    (w740289 : w092658 (w223173 n φ m) (w848329 x y) (w509647 n φ x y) E) :
    ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤ E := by
  classical
  have w280543 : x * w011551 (n - 1) (derivative φ) x y + y * w011551 (n - 1) (n • φ - X * derivative φ) x y =
      (n : ℤ) * m := by
    rw [w130852 hn, heq]
  obtain ⟨a, b, ha, hb, hunit, hle⟩ := w498073 hn hx hy hR w280543 w157548 w564680
  have w623089 : ((w011551 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := by exact_mod_cast w412930
  have hc : 1 / ((w011551 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) ≠ 0 := one_div_ne_zero w623089
  have w513829 := w740289 (fun v _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (a v))
    (fun w _ => (![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (b w))
    (fun v => by rw [w460040 n φ x y w623089]; exact mul_ne_zero hc (ha v))
    (fun w => by rw [w460040 n φ x y w623089]; exact mul_ne_zero hc (hb w))
  have hfin : ∀ w : FinitePlace ℚ, ¬ ((∀ j, w223173 n φ m j ≠ 0 → w (w223173 n φ m j) = 1) ∧
      ∃ _ : Unit, w (w848329 x y ((![.inl (), .inr 0, .inr 1, .inr 2] : Fin 4 → Unit ⊕ Fin 3) (b w))) ≠ 1) := by
    rintro w ⟨w264725, -, hs⟩
    apply hs
    rw [w865587]
    refine hunit w ?_
    have hm1 : w (m : ℚ) = 1 := by simpa [w223173] using w264725 (.inr 0) (by simpa [w223173] using hm)
    have hn1 : w (n : ℚ) = 1 := by
      simpa [w223173] using w264725 (.inr 1) (by simp [w223173]; omega)
    push_cast
    rw [map_mul, hn1, hm1, one_mul]
  simp only [hfin, w460040 n φ x y w623089, ite_false, sub_zero] at w513829
  have hrange : (Set.range fun w : FinitePlace ℚ => ![((w011551 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / x, -((w011551 (n - 1) (derivative φ) x y : ℤ) : ℚ) / y,
      ((w011551 (n - 1) (n • φ - X * derivative φ) x y : ℤ) : ℚ) / (x + 1),
      -((w011551 (n - 1) (derivative φ) x y : ℤ) : ℚ) / (y + 1)] (b w)).Finite :=
    (Set.finite_range _).subset (by rintro _ ⟨w, rfl⟩; exact ⟨b w, rfl⟩)
  have hsum := w409170 hc _ _ ha hb hrange
  rw [w556843, Module.finrank_self, Nat.cast_one, div_one] at hsum
  linarith

end w387988.Integral
