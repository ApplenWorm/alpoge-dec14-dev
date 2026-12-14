module
public import P.M89264

@[expose] public section

noncomputable section

namespace w439130.w611278

variable {g M : ℕ}

private theorem w773086 (hM : 0 < M) {m : w043739 g M →₀ ℕ}
    (n : w054800 m → Fin g → ℤ) : w905437 n ∈ w101956 M := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, w445027 n s j *
        (((w646209 s.1).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, (n s j * M + ((w646209 s.1).1 j : ℕ)) *
        ((w646209 s.1).2 j : ℕ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w445027]
    field_simp
  rw [w905437, hq]
  set r : ℤ := ∑ s, ∑ j, (n s j * M + ((w646209 s.1).1 j : ℕ)) *
    ((w646209 s.1).2 j : ℕ)
  have w138843 : Complex.exp (2 * Real.pi * Complex.I * (((r : ℚ) / ((M ^ 2 : ℕ) : ℚ) : ℚ) : ℂ)) =
      w281611 M 1 ^ r := by
    rw [w281611, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [w138843]
  exact Subfield.zpow_mem _ (Subfield.subset_closure (Set.mem_singleton _)) r

private theorem w958536 (hM : 0 < M) (m : w043739 g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    Set.Finite {n : w054800 m → Fin g → ℤ | w694571 n = A} := by
  refine (Set.Finite.pi (t := fun _ : w054800 m => Set.pi Set.univ
      fun j : Fin g => Set.Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2))
    fun _ => Set.Finite.pi fun j => Set.finite_Icc _ _).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  intro s j
  have hsq : w445027 n s j * w445027 n s j ≤ A j j := by
    rw [← hn, w694571, Matrix.sum_apply]
    simp only [Matrix.of_apply]
    exact Finset.single_le_sum (f := fun s => w445027 n s j * w445027 n s j)
      (fun s _ => mul_self_nonneg _) (Finset.mem_univ s)
  have ha0 : (0 : ℚ) ≤ (((w646209 s.1).1 j : ℕ) : ℚ) / M := by positivity
  have w350689 : (((w646209 s.1).1 j : ℕ) : ℚ) / M < 1 := by
    rw [div_lt_one (by exact_mod_cast hM)]
    exact_mod_cast ((w646209 s.1).1 j).isLt
  have hu : w445027 n s j =
      n s j + (((w646209 s.1).1 j : ℕ) : ℚ) / M := rfl
  have hc := Int.le_ceil (A j j)
  have habs : |w445027 n s j| ≤ A j j + 1 := by
    nlinarith [abs_mul_abs_self (w445027 n s j), abs_nonneg (w445027 n s j),
      sq_nonneg (|w445027 n s j| - 1)]
  have h1 := le_abs_self (w445027 n s j)
  have h2 := neg_abs_le (w445027 n s j)
  constructor
  · have : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ n s j := by push_cast; linarith
    exact_mod_cast this
  · have : (n s j : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this

private theorem w288153 {m : w043739 g M →₀ ℕ}
    (n : w054800 m → Fin g → ℤ) : (w694571 n).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [w694571, Matrix.sum_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem w576491 (hM : 0 < M) {m : w043739 g M →₀ ℕ}
    (n : w054800 m → Fin g → ℤ) (j k : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * w694571 n j k).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * w694571 n j k =
      ((∑ s, (n s j * M + ((w646209 s.1).1 j : ℕ)) *
        (n s k * M + ((w646209 s.1).1 k : ℕ)) : ℤ) : ℚ) := by
    simp only [w694571, Matrix.sum_apply, Matrix.of_apply, w445027]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  rw [h]
  exact Rat.den_intCast _

private theorem w848791 (hM : 0 < M) {m : w043739 g M →₀ ℕ}
    (n : w054800 m → Fin g → ℤ) (j : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * w500513 n j).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * w500513 n j =
      ((∑ s, if w986586 s.1 then
        (M : ℤ) * (n s j * M + ((w646209 s.1).1 j : ℕ)) else 0 : ℤ) : ℚ) := by
    simp only [w500513, Finset.sum_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · simp only [w445027]
      field_simp
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem w902860 (g M : ℕ) : w807343 g M := by
  intro hM m A v
  have hfin : Set.Finite {n : w054800 m → Fin g → ℤ |
      w694571 n = A ∧ w500513 n = v} :=
    (w958536 hM m A).subset fun n hn => hn.1
  refine ⟨?_, fun w713276 => ?_⟩
  · have : Finite {n : w054800 m → Fin g → ℤ //
        w694571 n = A ∧ w500513 n = v} := hfin
    have := Fintype.ofFinite {n : w054800 m → Fin g → ℤ //
        w694571 n = A ∧ w500513 n = v}
    rw [w724644, tsum_fintype]
    refine Subfield.sum_mem _ fun n _ => Subfield.mul_mem _ ?_ (w773086 hM n.1)
    exact SubfieldClass.ratCast_mem _ _
  · obtain ⟨⟨n, hA, w573381⟩⟩ : Nonempty {n : w054800 m → Fin g → ℤ //
        w694571 n = A ∧ w500513 n = v} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact w713276 (by rw [w724644, tsum_empty])
    subst hA w573381
    exact ⟨w288153 n, w576491 hM n,
      w848791 hM n⟩

end w439130.w611278
