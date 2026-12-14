module
public import P.M70309

@[expose] public section

namespace w439130.V.w618655.v633830
open MvPolynomial

variable {σ F : Type} [Field F]

private theorem w416635 [CharZero F] {P : MvPolynomial σ F} (hP : 0 < P.totalDegree) :
    ∃ j, pderiv j P ≠ 0 := by
  classical
  obtain ⟨m, hm, w795580⟩ : ∃ m ∈ P.support, 0 < m.sum fun _ e => e := by
    by_contra! h
    exact hP.ne' (Nat.le_zero.mp (Finset.sup_le h))
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra! h
    simp [Finsupp.sum, h] at w795580
  refine ⟨j, fun h => ?_⟩
  have hc := congrArg (fun Q : MvPolynomial σ F => Q.coeff (m - Finsupp.single j 1)) h
  have hle : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
  simp only [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  exact mul_ne_zero (mem_support_iff.mp hm) (Nat.cast_add_one_ne_zero _) (hc.trans (by simp))

private theorem w861601 {P : MvPolynomial σ F} {j : σ} (h : pderiv j P ≠ 0) :
    (pderiv j P).totalDegree < P.totalDegree := by
  classical
  obtain ⟨m, hm, w795580⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    fun m : σ →₀ ℕ => m.sum fun _ e => e
  have hm' : m + Finsupp.single j 1 ∈ P.support := by
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  calc (pderiv j P).totalDegree = m.sum fun _ e => e := w795580
    _ < (m + Finsupp.single j 1).sum fun _ e => e := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    _ ≤ P.totalDegree := le_totalDegree hm'

private theorem w644253 [CharZero F] (x : σ → F) (P : MvPolynomial σ F)
    (hP : P ≠ 0) (hx : eval x P = 0) : ∃ (ℓ : List σ) (j : σ), ℓ.length < P.totalDegree ∧
      eval x (ℓ.foldr (fun i Q => pderiv i Q) P) = 0 ∧
        eval x (pderiv j (ℓ.foldr (fun i Q => pderiv i Q) P)) ≠ 0 := by
  have w795580 : 0 < P.totalDegree := by
    by_contra! h
    rw [Nat.le_zero, totalDegree_eq_zero_iff_eq_C] at h
    rw [h, eval_C] at hx
    exact hP (by rw [h, hx, C_0])
  obtain ⟨j, hj⟩ := w416635 w795580
  by_cases w537968 : eval x (pderiv j P) = 0
  · obtain ⟨ℓ, k, hlen, h0, h1⟩ := w644253 x (pderiv j P) hj w537968
    have := w861601 hj
    refine ⟨ℓ ++ [j], k, ?_, ?_, ?_⟩ <;>
      simp only [List.foldr_append, List.foldr_cons, List.foldr_nil, List.length_append,
        List.length_singleton]
    exacts [by omega, h0, h1]
  · exact ⟨[], j, w795580, hx, w537968⟩
termination_by P.totalDegree
decreasing_by exact w861601 hj

private theorem w421553 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (ℓ : List σ) (P : MvPolynomial σ R) :
    map φ (ℓ.foldr (fun i Q => pderiv i Q) P) = ℓ.foldr (fun i Q => pderiv i Q) (map φ P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, ← ih, pderiv_map]

theorem v036057 : v468098 := by
  intro ι R F _ _ _ _ _ _ T ρ x μ ⟨w579418, hinj⟩ hμ w313846
  have w428092 (Q : MvPolynomial T R) : aeval (fun t : T => x t) Q =
      eval (fun t : T => x t) (map (algebraMap R F) Q) := by
    rw [aeval_def, eval_map]
  rw [w428092] at w313846
  obtain ⟨ℓ, j, hlen, h0, h1⟩ := w644253 _ _ hμ w313846
  set P := ℓ.foldr (fun i Q => pderiv i Q) μ
  rw [← w421553] at h0 h1
  rw [pderiv_map, ← w428092] at h1
  rw [← w428092] at h0
  refine ⟨ℓ, j, (hlen.trans_le (Finset.sup_mono (support_map_subset _ _))).le, ?_, ?_⟩
  · intro i hi
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, aeval_rename]
      exact h0
    · rw [Function.update_of_ne hij]
      exact w579418 i fun h => hi (Finset.mem_erase.mpr ⟨hij, h⟩)
  · intro v w573381 heq
    have hoff (l : ι) (hl : l ∉ T) : pderiv l (rename Subtype.val P) = 0 := by
      refine pderiv_eq_zero_of_notMem_vars fun h => hl ?_
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h)
      exact t.2
    have hj : v j = 0 := by
      have w908846 := heq j (Finset.notMem_erase _ _)
      rw [Function.update_self, Finset.sum_eq_single (j : ι),
        pderiv_rename Subtype.val_injective, aeval_rename] at w908846
      · exact (mul_eq_zero.mp w908846).resolve_right h1
      · intro l _ hlj
        by_cases hl : l ∈ T
        · rw [w573381 l (Finset.mem_erase.mpr ⟨hlj, hl⟩), zero_mul]
        · rw [hoff l hl, map_zero, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    refine hinj v (fun l hl => ?_) fun i hi => ?_
    · by_cases hlj : l = j
      · exact hlj ▸ hj
      · exact w573381 l (Finset.mem_erase.mpr ⟨hlj, hl⟩)
    · have w908846 := heq i fun h => hi (Finset.mem_of_mem_erase h)
      rwa [Function.update_of_ne fun h : i = j => hi (h ▸ j.2)] at w908846

end w439130.V.w618655.v633830
