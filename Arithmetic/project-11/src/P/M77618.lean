import P.M46214
import P.M81211
import P.M04901
import P.M44118

open MvPolynomial
open w357961.w560388.w846893

noncomputable section
namespace w403962.w233010.w854193
open w439130

private def w008039 (r : ℕ) (v : Fin 3) (e : Fin r) : Fin 3 → MvPolynomial (w937576 r) ℤ :=
  ![X (.inl (if v = 1 then 0 else 1)), X (.inr (.inr (v, e))),
    X (.inr (.inl v)) * ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)]

private theorem w713586 (r : ℕ) (v : Fin 3) (e : Fin r) (l : Fin 3) :
    (w008039 r v e l).totalDegree ≤ r ^ 2 + 1 := by
  have hX : ∀ x : w937576 r, (X x : MvPolynomial (w937576 r) ℤ).totalDegree ≤ r ^ 2 + 1
      := fun x => by
    rw [totalDegree_X]; omega
  have h2 : ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ r ^ 2 := by
    calc ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ ∑ w985096 : Fin r, r := Finset.sum_le_sum fun e' _ => e'.2
      _ = r ^ 2 := by simp [sq]
  fin_cases l
  · exact hX _
  · exact hX _
  · show (X _ * ∏ e' ∈ Finset.univ.erase e, _).totalDegree ≤ _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have h1 : (∏ e' ∈ Finset.univ.erase e,
        (X (.inr (.inr (v, e'))) : MvPolynomial (w937576 r) ℤ) ^ ((e' : ℕ) + 1)).totalDegree ≤
          ∑ e' : Fin r, ((e' : ℕ) + 1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun e' _ => (totalDegree_X_pow _ _).le).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega

theorem w121350 : w596553 := by
  intro p _ K _ r m v e
  set U := w317477 p (fun _ : w937576 r => m + 1) K
  set z : w300491 p (Fin 3) (v129527 K fun _ : w937576 r => m + 1) := fun l => aeval U
      (w008039 r v e l) with hz
  refine ⟨ev K _ z, ?_, ?_, ?_⟩
  · rw [w695311]
    simp [hz, w008039, U, w317477, v514491]
  · intro γ Q _ hQ
    have hzI : ∀ l, w548559.w265716 (w100584 p (fun _ : w937576 r => m + 1) K (m + 1) Finset.univ)
        ((r ^ 2 + 1 : ℕ) : ℤ) m (z l) := by
      intro l
      have hu : ∀ i, w548559.w265716 (w100584 p (fun _ : w937576 r => m + 1) K
          (m + 1) Finset.univ) 1 m (U i) :=
        fun i => (w278581 Finset.univ i m).v712382 (by simp)
      have h := w600693.w724631 w270500.w994173 zero_le_one hu
          (w713586 r v e l)
      simpa using h
    have := w270500.w435199 (fun _ => le_rfl) hzI hQ
    push_cast at this
    exact this
  · intro P
    refine DFunLike.congr_fun (w480998 fun i => ?_) P
    have w428092 : ∀ l : Fin 3, WittVector.truncate (m + 1)
        (WittVector.map (ev K (w158898 3 (m + 1)) z : v129527 K (w158898 3 (m + 1)) →+* _)
            (w317477 p (w158898 3 (m + 1)) K l)) =
          WittVector.truncate (m + 1) (z l) := fun l => w920867 (K := K)
              (dep := w158898 3 (m + 1)) z l
    have hR : aeval U ((X (.inr (.inl v)) : MvPolynomial (w937576 r) ℤ) *
        ∏ e' : Fin r, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) =
        z 1 ^ ((e : ℕ) + 1) * z 2 := by
      rw [show z 1 = aeval U (X (.inr (.inr (v, e)))) from rfl,
        show z 2 = aeval U ((X (.inr (.inl v)) : MvPolynomial (w937576 r) ℤ) *
          ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) from rfl,
        ← map_pow, ← map_mul, ← Finset.mul_prod_erase Finset.univ
          (fun e' : Fin r => (X (.inr (.inr (v, e'))) : MvPolynomial (w937576 r) ℤ) ^
              ((e' : ℕ) + 1))
          (Finset.mem_univ e)]
      congr 1
      ring
    have hrel : WittVector.truncate (m + 1) (w601466 p K r m v) =
        WittVector.truncate (m + 1) (aeval U (v489398 r v)) -
          WittVector.truncate (m + 1) (z 1) ^ ((e : ℕ) + 1) * WittVector.truncate
              (m + 1) (z 2) := by
      rw [← map_pow, ← map_mul, ← map_sub, ← hR, ← map_sub]
      rfl
    have h0 : z 0 = U (.inl (if v = 1 then 0 else 1)) := by
      simp [hz, w008039]
    show WittVector.truncate (m + 1) (U (.inl i)) = WittVector.truncate (m + 1) _
    simp only [Pi.add_apply, w300491.map, w296434]
    fin_cases v <;> fin_cases i <;> simp [w357961.w560388.sig] <;> simp only
        [w428092, h0] <;> simp_all [v489398]

end w403962.w233010.w854193
