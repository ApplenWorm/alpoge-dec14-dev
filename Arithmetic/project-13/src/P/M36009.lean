import P.M56708

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

variable {A : v166225} {k : ℕ} (E : A.B.w494126 k)

private theorem w621608 : A.B.tow058570.v968609 (w982506.lam E.z E.R) := by
  rw [w982506.lam, w264436, ← Finset.inf_univ_eq_iInf]
  exact v747052.v968609.v592613 _ fun i _ => ((E.fin i.1).2 _).comap _

private theorem w639017 (v : Fin k) (i j : Fin 2) : |E.w858857 v i j| ≤ E.H := by
  have le : (E.w858857 v i j).natAbs ≤ v232916 (E.w858857 v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.w858857 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

private theorem w587268 (hR : 1 ≤ E.w492462) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.w858857 v = 0 := by
    ext i j
    simpa [h] using w639017 E v i j
  simpa [zero] using E.one v

private theorem w784986 (e : ℕ) : v232916 (w982506.co E.w858857 E.R e) ≤ (2 * E.H) ^ (e - 1) := by
  refine Finset.sup_le fun ⟨⟨v, i⟩, j⟩ _ => ?_
  have adj : ∀ a b, |(E.w858857 v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using w639017 E v _ _
  have int : |w982506.co E.w858857 E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [w982506.co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using w982506.w924381 adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  zify
  simpa using int

theorem w848605 (comap : w245957) (lam : w018014) : w359073 := by
  intro A k E e s hR he
  have hH := w587268 E hR
  have hN : 1 ≤ (2 * E.H) ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
  have law := comap A (w982506.co E.w858857 E.R e) (w982506.lam E.z E.R) ((2 * E.H) ^ (e - 1)) s
    (w621608 E) hN (w784986 E e)
  rw [lam A E, ← w982506.w344192 E.tov999155 E.cast E.one e, Fintype.card_fin, w982506.w160833,
    ← w904492.v999155.w492462] at law
  have w373349 := A.dg.nonpos _ (v747052.v968609.map (w837720 A.F (w982506.v388986 (w982506.co E.w858857 E.R e)))
    (v747052.v968609.w530411 (v747052.v968609.top _) (w621608 E)))
  have w467459 := w982506.w716618 (e := e) (R := E.w492462) (H := E.H) (m := E.w492462) (by omega) le_rfl hR hH
  rw [w982506.w194281, Real.log_pow] at w467459
  push_cast at law w467459
  rw [Real.log_pow] at law
  linarith

end w439130.w906888.v602443.w514021
