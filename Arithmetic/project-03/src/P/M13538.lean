module
public import P.M75280

@[expose] public section

namespace w439130.v447140.v804606

private lemma w530607 (N : ℕ) (c u0 : Fin N → ℤ) (j : ℕ) :
    ∀ (k : ℕ) (hj : j < N),
      (w240287 N c)^[k] u0 ⟨j, hj⟩ = (w240287 N c)^[k + j] u0 ⟨0, by omega⟩ := by
  induction j with
  | zero => intro k hj; rfl
  | succ j ih =>
    intro k hj
    have h1 : (w240287 N c)^[k + 1] u0 ⟨j, by omega⟩ = (w240287 N c)^[k] u0 ⟨j + 1, hj⟩ := by
      rw [Function.iterate_succ_apply']
      simp [w240287, hj]
    rw [← h1, ih (k + 1) (by omega)]
    rw [show k + 1 + j = k + (j + 1) by omega]

private lemma w742893 (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) (j : Fin N) :
    (w240287 N c)^[k] u0 j = w449845 N c u0 (k + j) := by
  have hN : 0 < N := by have := j.2; omega
  simp only [w449845, hN, ↓reduceDIte]
  rw [← w530607 N c u0 j k j.2]

theorem w778628 : w990847 := by
  refine ⟨fun N c u0 => ⟨fun k => ?_, fun k => ?_⟩, ?_⟩
  · have h := w742893 N c u0 0 k
    simpa using h.symm
  · rcases N with _ | n
    · simp [w449845]
    · have h1 := w742893 (n + 1) c u0 (k + 1) (Fin.last n)
      rw [Function.iterate_succ_apply'] at h1
      simp only [Fin.val_last, show k + 1 + n = k + (n + 1) by omega] at h1
      rw [← h1]
      simp only [w240287, Fin.val_last, lt_irrefl, dite_false, Int.cast_id]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [w742893]
  · intro R _ N c s t hs ht h0
    funext k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < N
      · exact h0 k hk
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + N := ⟨k - N, by omega⟩
        rw [hs m, ht m]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ih _ (by have := i.rev.2; omega)]

end w439130.v447140.v804606
