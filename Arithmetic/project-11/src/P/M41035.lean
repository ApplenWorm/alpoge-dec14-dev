import P.M46214
import P.M81211
import P.M04901

namespace w403962.w233010.w854193
open w439130
open MvPolynomial w357961.w560388.w846893

private theorem w485024 (r : ℕ) (v : Fin 3) :
    (v748800 r v).totalDegree ≤ r ^ 2 + 1 := by
  have w365541 : (v489398 r v).totalDegree ≤ 1 := by
    fin_cases v <;> simp only [v489398, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (totalDegree_X _).le
    · exact (totalDegree_X _).le
    · exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  have w728137 : (∏ e : Fin r, (X (.inr (.inr (v, e))) : MvPolynomial (w937576 r) ℤ) ^
      ((e : ℕ) + 1)).totalDegree
      ≤ r ^ 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ e : Fin r, ((X (.inr (.inr (v, e))) : MvPolynomial (w937576 r) ℤ) ^
        ((e : ℕ) + 1)).totalDegree
        ≤ ∑ _e : Fin r, r := Finset.sum_le_sum fun e _ => by
          rw [totalDegree_X_pow]
          exact e.2
      _ = r ^ 2 := by simp [sq]
  refine (totalDegree_sub _ _).trans (max_le (w365541.trans (by omega)) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  omega

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

private theorem w753978 {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (w317477 p (fun _ : ι => m + 1) K i) :=
  (w278581 (p := p) (K := K) (dep := fun _ : ι => m + 1)
      (n := m + 1) Finset.univ i m).v712382 (by simp)

private theorem w301357 (v : Fin 3) (e : ℕ) (l : Fin 2) :
    w548559.w265716 (w100584 p (w158898 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
        (w296434 p K m v e l) := by
  set z := w317477 p (w158898 3 (m + 1)) K
  have hm := w270500.w994173 (p := p) (dep := w158898 3 (m + 1)) (K := K) (n := m + 1)
      (T := Finset.univ)
  have hA : w548559.w265716 (w100584 p (w158898 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2) :=
    (((w753978 p K m 1).pow e).mul (w753978 p K m 2)).v712382 (by push_cast; ring)
  have hB : w548559.w265716 (w100584 p (w158898 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m (z 0) :=
    (w753978 p K m 0).mono hm (by omega)
  have hC : w548559.w265716 (w100584 p (w158898 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2 - z 0) := by
    rw [sub_eq_add_neg]
    exact hA.add hB.v480196
  have hxo : w296434 p K m v e l = ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v,
      ![z 0, z 1 ^ e * z 2, z 0] v] l := rfl
  rw [hxo]
  fin_cases l <;> fin_cases v
  · exact hA
  · exact hB
  · exact hC
  · exact hB
  · exact hA
  · exact hB

private theorem w375035 (r : ℕ) (v : Fin 3) :
    w548559.w265716 (w100584 p (fun _ : w937576 r => m + 1) K (m + 1) Finset.univ) ((r ^ 2 + 1 : ℕ) : ℤ) m
      (w601466 p K r m v) :=
  (w600693.w724631 (w270500.w994173) zero_le_one (w753978 p K m)
      (w485024 r v)).v712382
    (by push_cast; ring)

end Prime

theorem w026491 : w141026 := by
  intro p _ K _ r m
  refine ⟨fun v e γ P _ hP => ?_, fun γ Q _ hQ => ?_⟩
  · have h := w270500.w435199 (fun _ => le_rfl) (fun l => w301357 p K m v e l) hP
    simpa using h
  · have h := w270500.w435199 (fun _ => le_rfl) (fun l => w375035 p K m r l) hQ
    simpa using h

end w403962.w233010.w854193
