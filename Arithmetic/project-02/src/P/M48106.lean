import P.M06702

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w435915

theorem w346928 (A : v166225) {k : ℕ} (E : A.B.w494126 k) (e : ℕ) : A.B.tow058570.v968609 (E.w915440 e) :=
  (E.w686196 (fun v => (E.fin v).2) e e).2

theorem w024237 (F : Type) [Field F] (e : ℕ) : w837720 F (w645948.ev 0 e) = w781849 ((0 : F), 1) e := by
  ext k i
  simp [w781849]

theorem w907311 (F : Type) [Field F] (e : ℕ) : w837720 F (w645948.w995356 e) = w271316 (1 : F) 0 e := by
  ext i j
  simp [w271316]

theorem w014545 (A : v166225) {k : ℕ} (E : A.B.w494126 k) (h₀ : E.w932892 (0, 1)) (e : ℕ) :
    E.w915440 (e + 1) ⊓ (⊥ : A.M.Sub Unit).v663963 (w837720 A.F (w645948.ev 0 (e + 1))) =
      (E.w915440 e).map (w837720 A.F (w645948.w995356 e)) := by
  have off : E.w932892 (0, -1) := ⟨by simp, fun v => by simpa [v999155.v957874] using h₀.2 v⟩
  rw [w024237, w907311, w599708 (by simp), neg_zero, ← E.w933833 off e, v747052.Sub.v116500,
    inf_comm]

theorem w701257 (A : v166225) {k : ℕ} (E : A.B.w494126 k) (h₀ : E.w932892 (0, 1)) (e : ℕ) :
    (E.w915440 (e + 1)).map (w837720 A.F (w645948.ev 0 (e + 1))) = (E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e) := by
  have hidx : E.v498322 ((E.w492462 : ℝ) - e) = e + 1 := by
    show ((E.w492462 : ℤ) - ⌈(E.w492462 : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.w492462 : ℝ) - e⌉ = (E.w492462 : ℤ) - e := by
      rw [show (E.w492462 : ℝ) - e = (((E.w492462 : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.w542641 h₀, hidx, w024237]

end w435915

open w435915 in
theorem w989515 : ∀ (_ : w296078) (_ : w436776), w435915 := by
  intro w537813 hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.w546686 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1))).toReal * Real.log ℓ ≤
      A.B.v918804 (w645948.ev 0 (e + 1)) (E.w915440 (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (w645948.ev 0 (e + 1)) _ (w346928 A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := w537813 A _ (w346928 A E (e + 1))
  have h₂ := hMul A _ (w346928 A E e)
  rw [w014545 A E h₀, w701257 A E h₀] at h₁
  have h₄ : w894435 (e + 1 + 1) ≤ w894435 (2 * e + 2) := w818903 (by omega)
  have h₅ : w894435 (2 * e + 1) ≤ w894435 (2 * e + 2) := w818903 (by omega)
  unfold v166225.v957260
  linarith

end w439130.w906888.v602443.w237942
