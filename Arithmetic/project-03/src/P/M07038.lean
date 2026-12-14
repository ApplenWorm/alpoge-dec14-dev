module
public import P.M74252

@[expose] public section

noncomputable section

namespace w439130.w611278

variable {g M : ℕ}

private lemma w227751 (hM : 0 < M) {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ}
    (n : w636089 m → Fin g → ℤ) (s : w636089 m) (j : Fin g) :
    (M : ℚ) * w870620 n s j =
      (((M : ℤ) * n s j + (((w617845 s).1 j : ℕ) : ℤ) : ℤ) : ℚ) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [w870620]
  push_cast
  field_simp

private lemma w725310 (hM : 0 < M) {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ}
    (n : w636089 m → Fin g → ℤ) :
    w397868 n = w281611 M 1 ^ (∑ s, ∑ j,
      ((M : ℤ) * n s j + (((w617845 s).1 j : ℕ) : ℤ)) *
        (((w617845 s).2 j : ℕ) : ℤ)) := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, w870620 n s j * (((w617845 s).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, ((M : ℤ) * n s j + (((w617845 s).1 j : ℕ) : ℤ)) *
        (((w617845 s).2 j : ℕ) : ℤ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    rw [eq_div_iff (by positivity), Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := w227751 hM n s j
    push_cast at h
    rw [← h]
    field_simp
  rw [w397868, hq, w281611, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma w872759 (hM : 0 < M) {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ}
    (n : w636089 m → Fin g → ℤ) : w397868 n ∈ w101956 M := by
  rw [w725310 hM]
  exact Subfield.zpow_mem (w101956 M)
    (Subfield.subset_closure (Set.mem_singleton (w281611 M 1))) _

private lemma w464010 {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ}
    (n : w636089 m → Fin g → ℤ) : (w616436 n).IsSymm := by
  ext j k
  simp [w616436, Matrix.sum_apply, mul_comm]

private lemma w283788 (hM : 0 < M)
    {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ} (n : w636089 m → Fin g → ℤ)
    (j k : Fin g) : (((M ^ 2 : ℕ) : ℚ) * w616436 n j k).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * w616436 n j k =
      ((∑ s, ((M : ℤ) * n s j + (((w617845 s).1 j : ℕ) : ℤ)) *
        ((M : ℤ) * n s k + (((w617845 s).1 k : ℕ) : ℤ)) : ℤ) : ℚ) := by
    simp only [w616436, Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := w227751 hM n s j
    have hk := w227751 hM n s k
    push_cast at hj hk
    rw [← hj, ← hk]
    ring
  rw [h]
  exact Rat.den_intCast _

private lemma w424782 (hM : 0 < M)
    {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ} (n : w636089 m → Fin g → ℤ)
    (j : Fin g) : (((M ^ 2 : ℕ) : ℚ) * w940007 n j).den = 1 := by
  have h : ((M ^ 2 : ℕ) : ℚ) * w940007 n j =
      ((∑ s : w636089 m, if s.1.isRight then
        (M : ℤ) * ((M : ℤ) * n s j + (((w617845 s).1 j : ℕ) : ℤ)) else 0 : ℤ) : ℚ) := by
    simp only [w940007, Finset.sum_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hj := w227751 hM n s j
    push_cast at hj
    split_ifs
    · rw [← hj]
      ring
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem w955429 : w804849 g M := by
  intro hfin hM m A v
  have hsub : Set.Finite
      {n : w636089 m → Fin g → ℤ | w616436 n = A ∧ w940007 n = v} :=
    (hfin hM m A).subset fun n hn => hn.1
  have : Finite {n : w636089 m → Fin g → ℤ //
      w616436 n = A ∧ w940007 n = v} := hsub.to_subtype
  let _ := Fintype.ofFinite {n : w636089 m → Fin g → ℤ //
      w616436 n = A ∧ w940007 n = v}
  refine ⟨?_, fun w713276 => ?_⟩
  · rw [w992656, tsum_fintype]
    exact Subfield.sum_mem _ fun n _ => w872759 hM n.1
  · obtain ⟨n, hA, w573381⟩ : ∃ n : w636089 m → Fin g → ℤ,
        w616436 n = A ∧ w940007 n = v := by
      by_contra h
      apply w713276
      have : IsEmpty {n : w636089 m → Fin g → ℤ //
          w616436 n = A ∧ w940007 n = v} := ⟨fun n => h ⟨n.1, n.2⟩⟩
      rw [w992656, tsum_empty]
    subst hA w573381
    exact ⟨w464010 n, w283788 hM n,
      w424782 hM n⟩

end w439130.w611278
