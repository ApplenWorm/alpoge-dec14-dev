import P.M16209

namespace w439130.w902588.v581810

open Module
open scoped Classical

variable {k A B : Type} [Field k] [AddCommGroup A] [Module k A] {Y : w911996 k A B}

theorem w911996.w533285.v891008 {T : End k A} {D : Finset B} {N : ℕ} (h : Y.w533285 T D N) {β : B} {j lo hi : ℤ} {f : A}
    (hf : Y.G β lo f) (hj : j + N < hi) : Y.c β j (T f) = ∑ l ∈ Finset.Ico lo hi, Y.m T β j l * Y.c β l f := by
  have := h.1 β hi (f - ∑ l ∈ Finset.Ico lo hi, Y.c β l f • Y.t β l) (fun i hi' => by
    simp only [map_sub, map_sum, map_smul, Y.dual, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_Ico]
    split_ifs with c
    exacts [sub_self _, by rw [hf i (by omega), sub_zero]]) j (by omega)
  simpa only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero, w911996.m, mul_comm] using this

theorem w457654 (φ : ℤ → k) (w : ℕ → ℕ → k) (N M : ℕ) (hM : M ≤ N) (h : ∀ m : ℕ, M < m → φ m = 0) :
    ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, w j l * φ (l - w571971 j) =
      ∑ m ∈ Finset.range M, (∑ l ∈ Finset.range (m + 1), w (m - l) l) * φ (m + 1) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine (Finset.sum_bij_ne_zero (fun x _ _ => ⟨x.1 - x.2, x.2⟩) ?_ ?_ ?_ ?_).symm
  · intro x hx _
    simp at hx ⊢
    omega
  · rintro ⟨a, b⟩ h1 _ ⟨c, d⟩ h2 _ e
    simp at h1 h2 e ⊢
    omega
  · rintro ⟨j, l⟩ _ h2
    have e : (l : ℤ) - w571971 j = (j + l + 1 : ℕ) := by rw [w571971]; omega
    have : j + l < M := by
      by_contra c
      exact h2 (by rw [e, h _ (by omega), mul_zero])
    exact ⟨⟨j + l, l⟩, by simp; omega, by simpa [e] using h2, by simp⟩
  · rintro ⟨m, l⟩ h1 _
    simp at h1
    congr 2
    rw [w571971]
    simp only []
    omega

end w439130.w902588.v581810
