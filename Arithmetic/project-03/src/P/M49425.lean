module
public import P.M75280

@[expose] public section

namespace w439130.v447140.v804606

private lemma w609434 (N : ℕ) (c v : Fin (N + 1) → ℤ) (hc : c (Fin.last N) = 0)
    (j : Fin N) :
    w240287 (N + 1) c v j.succ = w240287 N (fun i => c i.castSucc) (fun i => v i.succ) j := by
  unfold w240287
  by_cases h : j.val + 1 < N
  · have h' : j.succ.val + 1 < N + 1 := by simp only [Fin.val_succ]; omega
    rw [dite_eq_left h', dite_eq_left h]
    congr 1
  · have h' : ¬ (j.succ.val + 1 < N + 1) := by simp only [Fin.val_succ]; omega
    rw [dite_eq_right h', dite_eq_right h, Fin.sum_univ_castSucc, hc, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.rev_castSucc]

private lemma w744349 (N : ℕ) (c u0 : Fin (N + 1) → ℤ) (hc : c (Fin.last N) = 0)
    (k : ℕ) (j : Fin N) :
    (w240287 (N + 1) c)^[k] u0 j.succ =
      (w240287 N (fun i => c i.castSucc))^[k] (fun i => u0 i.succ) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have w990265 : (w240287 N (fun i => c i.castSucc))^[k] (fun i => u0 i.succ) =
        fun i => (w240287 (N + 1) c)^[k] u0 i.succ := funext fun i => (ih i).symm
    rw [w990265]
    exact w609434 N c _ hc j

theorem w947917 : w313933 := by
  intro N c u0 hc k
  cases N with
  | zero =>
    have h0 : c 0 = 0 := hc
    simp [w449845, Function.iterate_succ_apply', w240287, h0]
  | succ n =>
    have hpos : 0 < n + 1 + 1 := by omega
    have w842435 : 0 < n + 1 := by omega
    rw [w449845, w449845, dite_eq_left hpos, dite_eq_left w842435, Function.iterate_succ_apply',
      ← w744349 (n + 1) c u0 hc k ⟨0, w842435⟩]
    unfold w240287
    split_ifs with h
    · rfl
    · simp at h

end w439130.v447140.v804606
