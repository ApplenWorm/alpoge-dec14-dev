module
public import P.M76318
public import P.M16573

@[expose] public section

noncomputable section

namespace w387988.w703637

open MvPolynomial

private theorem w017780 {σ τ : Type*} {f : σ → τ}
    (hf : Function.Injective f) (p : MvPolynomial σ ℤ) :
    p.totalDegree ≤ (rename f p).totalDegree := by
  classical
  refine Finset.sup_le fun s hs => ?_
  have hmem : s.mapDomain f ∈ (rename f p).support := by
    rw [mem_support_iff, coeff_rename_mapDomain f hf]
    exact mem_support_iff.mp hs
  have hsum : (s.mapDomain f).sum (fun _ e => e) = s.sum (fun _ e => e) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  rw [← hsum]
  exact le_totalDegree hmem

private theorem w211579 {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ ℤ} {e H : ℕ} (h : w841495 e H (rename f p)) : w841495 e H p := by
  refine ⟨(w017780 hf p).trans h.1, fun s => ?_⟩
  rw [← coeff_rename_mapDomain f hf p s]
  exact h.2 _

theorem w799834 : w824879 := by
  intro hG n F e H hF hsize
  obtain ⟨c, F₁, w554030, hc, hF₁, hcop, hprim⟩ := w479041 n F hF
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [map_zero] at hF
    exact not_squarefree_zero hF
  refine ⟨c, F₁, w554030, hc, hF₁, hcop, hprim, ?_, ?_⟩
  · exact w211579 (Fin.succ_injective n)
      (hG (n + 1) F (rename Fin.succ c) F₁ e H w554030 hF0 hsize)
  · exact hG (n + 1) F F₁ (rename Fin.succ c) e H (w554030.trans (mul_comm _ _)) hF0 hsize

end w387988.w703637
