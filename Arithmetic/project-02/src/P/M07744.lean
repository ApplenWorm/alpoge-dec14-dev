import P.M47030

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w895838

theorem w346928 (A : v166225) {k : ℕ} (E : A.B.w494126 k) (e : ℕ) : A.B.tow058570.v968609 (E.w915440 e) :=
  (E.w686196 (fun v => (E.fin v).2) e e).2

theorem w811523 (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    w837720 F (w781849 p e) = w781849 ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [w781849, w837720]

theorem w926740 (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    w837720 F (w271316 α β e) = w271316 (α : F) (β : F) e := by
  ext i j
  simp [w271316, w837720]

theorem w378426 (A : v166225) {k : ℕ} (E : A.B.w494126 k) {p : ℤ × ℤ} (hp : E.w932892 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    E.w915440 (j + 1) ⊓ v747052.Sub.v663963 (w837720 A.F (w781849 p (j + 1))) (⊥ : A.M.Sub Unit) =
      (E.w915440 j).map (w837720 A.F (w271316 p.2 (-p.1) j)) := by
  have off : E.w932892 (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have w573381 := hp.2 v
      simp only [v999155.v957874] at h w573381
      exact w573381 (by linear_combination -h)
  rw [w811523, w599708 hp.1, w926740, Int.cast_neg, ← E.w933833 off j,
    v747052.Sub.v116500, inf_comm]

theorem w785389 (A : v166225) {k : ℕ} (E : A.B.w494126 k) {p : ℤ × ℤ} (hp : E.w932892 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    (E.w915440 (j + 1)).map (w837720 A.F (w781849 p (j + 1))) =
      (E.v892529 ((p.1 : A.F), (p.2 : A.F))).step ((E.w492462 : ℝ) - j) := by
  have hidx : E.v498322 ((E.w492462 : ℝ) - j) = j + 1 := by
    show ((E.w492462 : ℤ) - ⌈(E.w492462 : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.w492462 : ℝ) - j⌉ = (E.w492462 : ℤ) - j := by
      rw [show (E.w492462 : ℝ) - j = (((E.w492462 : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.w542641 hp, hidx, w811523]

theorem w423985 (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.tow058570.v968609 S) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * (A.B.w546686 ℓ t S).toReal ≤ A.B.v918804 t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

end w895838

open w895838 in
theorem w373841 : ∀ (_ : w011423) (_ : w164430), w895838 := by
  intro hDiv w961347 A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.w915440 j) hc (w346928 A E j)
  have tau := w423985 A (w781849 p (j + 1)) (w346928 A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (w961347 A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [w785389 A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).v463997) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (w615795 E v p) * Real.log ℓ) *
      w322504.w553964 ((E.v892529 ((p.1 : A.F), (p.2 : A.F))).step ((E.w492462 : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).v463997) * padicValInt ℓ (w615795 E v p) *
        w322504.w553964 ((E.v892529 ((p.1 : A.F), (p.2 : A.F))).step ((E.w492462 : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold v542752 v166225.v957260
  rw [w378426 A E hp, w785389 A E hp]
  linarith

end w439130.w906888.v602443.w237942
