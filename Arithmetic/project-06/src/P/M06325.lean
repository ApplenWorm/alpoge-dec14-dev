import P.M12227

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w245957

variable (A : v166225)

theorem w464003 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    w223589 A.F e * w223589 A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [w223589, Ne.symm hk])
    (by simp)]
  simp [w223589, Matrix.one_apply, eq_comm]

theorem w496296 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    (⊤ : A.M.Sub ι).map (w223589 A.F e) = ⊤ :=
  v747052.Sub.v554012 (w464003 A e)

theorem w768397 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← w496296 A e, A.dg.reindex e ⊤ (v747052.v968609.top ι)]

theorem w116205 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← v747052.Sub.w898956, A.dg.w530411 _ _ (v747052.v968609.top ι) (v747052.v968609.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.w379882
  rw [unit, add_zero]

theorem w839877 (n : ℕ) : A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← w116205, w768397 A (Equiv.emptySum (Fin 0) Unit)]
    exact A.w379882
  | succ n ih =>
    rw [← w768397 A ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm),
      w116205, ih]

theorem w379882 (ι : Type) [Fintype ι] : A.dg.deg (⊤ : A.M.Sub ι) = 0 := by
  classical
  rw [w768397 A (Fintype.equivFin ι), w839877]

theorem w337974 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.tow058570.v968609 S) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.w546686 ℓ t S).toReal :=
  (ENNReal.summable_toReal (A.dg.summable t S hS)).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem w055645 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {t : Matrix κ ι ℤ} {N : ℕ}
    (hN : 1 ≤ N) (ht : v232916 t ≤ N) (k : κ) (j : ι ⊕ κ) : (w982506.v388986 t k j).natAbs ≤ N := by
  rcases j with i | j
  · exact (Finset.le_sup (f := fun p : κ × ι => (t p.1 p.2).natAbs) (Finset.mem_univ (k, i))).trans ht
  · by_cases h : k = j
    · simpa [w982506.v388986, Matrix.one_apply, h] using hN
    · simp [w982506.v388986, h]

end w245957

open w245957 in
theorem w531234 (volume : w538283) (graph : w986043) : w245957 := by
  intro A ι κ _ _ _ _ t Λ N s hΛ hN ht
  have hS : A.B.tow058570.v968609 ((⊤ : A.M.Sub ι).w530411 Λ) := v747052.v968609.w530411 (v747052.v968609.top ι) hΛ
  have w907786 := volume A (w982506.v388986 t) _ N hS (by omega) (w055645 hN ht)
  have cut := graph A t Λ hΛ
  have ker : ((⊤ : A.M.Sub ι).w530411 Λ) ⊓ v747052.Sub.v663963 (w837720 A.F (w982506.v388986 t)) ⊥ =
      w982506.v076777 (w837720 A.F t) Λ := by
    rw [w982506.w464356]
  have split : A.dg.deg ((⊤ : A.M.Sub ι).w530411 Λ) = A.dg.deg Λ := by
    rw [A.dg.w530411 _ _ (v747052.v968609.top ι) hΛ, w379882, zero_add]
  have rank : w322504.w553964 (((⊤ : A.M.Sub ι).w530411 Λ).map (w837720 A.F (w982506.v388986 t))) ≤ Fintype.card κ :=
    (w322504.w168669 le_top).trans_eq (by rw [w322504.w038050, A.v296260, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N))
  have tau : ∑ ℓ ∈ s, Real.log ℓ * (A.B.w546686 ℓ (w982506.v388986 t) ((⊤ : A.M.Sub ι).w530411 Λ)).toReal ≤
      A.B.v918804 (w982506.v388986 t) ((⊤ : A.M.Sub ι).w530411 Λ) :=
    (w337974 A _ hS).sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have sizes : Fintype.card (ι ⊕ κ) + Fintype.card κ = Fintype.card ι + 2 * Fintype.card κ := by
    rw [Fintype.card_sum]; ring
  have mono : w894435 (Fintype.card ι + Fintype.card κ) ≤ w894435 (Fintype.card ι + 2 * Fintype.card κ) := w818903 (by omega)
  rw [ker, split, sizes] at w907786
  linarith

end w439130.w906888.v602443.w514021
