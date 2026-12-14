module
public import P.M41487
public import P.M24841

@[expose] public section

namespace w387988.w206840

open NumberField Polynomial w351061 w439130.V.w618655

variable {F : Type} [Field F] [NumberField F]

private theorem w372799 (g : ℕ) : w499515 g (0 : F[X]) :=
  ⟨by simp, fun _ => by simp⟩

private theorem w433941 (g : ℕ) : w499515 g (1 : F[X]) :=
  ⟨by simp, fun k => by rw [coeff_one]; split_ifs <;> simp⟩

private theorem w476869 {K : Type} [Field K] {A B : K[X]} {g : ℕ}
    (hA : A.natDegree ≤ g) (hB : B.natDegree ≤ g) (h : IsCoprime A B) :
    ∃ u v : K[X], u.natDegree ≤ g ∧ v.natDegree ≤ g ∧ u * A + v * B = 1 := by
  have hmax := max_le hA hB
  rcases Nat.eq_zero_or_pos (max A.natDegree B.natDegree) with h0 | hn
  · have w671926 : A.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_left _ _)
    have hB0 : B.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_right _ _)
    obtain ⟨u₀, v₀, huv⟩ := h
    rw [eq_C_of_natDegree_eq_zero w671926, eq_C_of_natDegree_eq_zero hB0] at huv ⊢
    refine ⟨C (u₀.coeff 0), C (v₀.coeff 0), by simp, by simp, ?_⟩
    have h₀ := congr_arg (coeff · 0) huv
    simp only [coeff_add, coeff_mul_C, coeff_one_zero] at h₀
    rw [← C_mul, ← C_mul, ← C_add, h₀, C_1]
  · obtain ⟨u, v, huv, hu, w573381⟩ := w387988.w533159.w030788 K A B _ h hn rfl
    exact ⟨u, v, hu.trans (by omega), w573381.trans (by omega), huv⟩

theorem w479185 : w944590 := by
  intro G G' hL hC
  have hG (g : ℕ) : G g ≤ G' g := hL.le (i := 1) le_rfl (by norm_num)
  refine ⟨fun g F _ _ A B hA hB hAB => ?_, fun g F _ _ A q w671926 hA w665042 => ?_⟩
  · obtain ⟨u₀, v₀, w407711, hv₀, h₀⟩ := w476869 hA.1 hB.1 hAB
    obtain ⟨u, v, -, -, hu, w573381, h⟩ :=
      hC g g F A B 1 le_rfl hA hB (w433941 g) ⟨u₀, v₀, w407711, hv₀, h₀⟩
    exact ⟨u, v, hu.mono (hG g), w573381.mono (hG g), h⟩
  · have hq : q.natDegree ≤ g := by
      rcases eq_or_ne q 0 with rfl | w190203
      · simp
      · have := w665042.1
        rw [natDegree_mul w671926 w190203] at this
        omega
    obtain ⟨u, v, -, -, hu, -, h⟩ := hC g q.natDegree F A 0 (A * q) hq hA (w372799 g) w665042
      ⟨q, 0, le_rfl, by simp, by ring⟩
    rw [mul_zero, add_zero, mul_comm] at h
    obtain rfl := mul_left_cancel₀ w671926 h
    exact hu.mono (hG g)

end w387988.w206840
