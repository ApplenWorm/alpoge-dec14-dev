module
public import P.M39432

@[expose] public section

noncomputable section

namespace w439130.v861911.w418408

open MvPolynomial

namespace w046405

variable {K : Type} [Field K] {n : ℕ}

theorem w521568 (A B : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    w505077 B (∑ j, C (A i j) * X j) = ∑ k, C ((A * B) i k) * X k := by
  simp only [w505077, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul, map_sum, mul_assoc]
  exact Finset.sum_comm

theorem w430284 (A B : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) :
    w505077 B (w505077 A f) = w505077 (A * B) f := by
  change (w505077 B).comp (aeval fun i => ∑ j, C (A i j) * X j) f = _
  rw [comp_aeval]
  simp only [w521568]
  rfl

theorem w696147 (f : MvPolynomial (Fin n) K) : w505077 1 f = f := by
  have h : (fun i : Fin n => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply, apply_ite C, ite_mul]
  change aeval _ f = f
  rw [h, aeval_X_left_apply]

theorem w895530 (A : Matrix (Fin n) (Fin n) K) {f : MvPolynomial (Fin n) K} {m : ℕ}
    (hf : f.IsHomogeneous m) : (w505077 A f).IsHomogeneous m := by
  have h := hf.aeval (fun i => ∑ j, C (A i j) * X j)
    (fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _)
  rwa [one_mul] at h

theorem w518560 (A : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K) (L : Type) [Field L]
    [Algebra K L] (t : Fin n → L) :
    aeval t (w505077 A f) = aeval (fun i => ∑ j, algebraMap K L (A i j) * t j) f := by
  rw [w505077, comp_aeval_apply]
  simp [map_sum, aeval_X]

theorem w538901 {h : MvPolynomial (Fin n) K} {m : ℕ} (hh : h.IsHomogeneous m) (i : Fin n) :
    eval (Pi.single i 1) h = h.coeff (Finsupp.single i m) := by
  rw [eval_eq']
  have w728137 : ∀ d : Fin n →₀ ℕ, ∏ j, (Pi.single i (1 : K) : Fin n → K) j ^ d j =
      if ∀ j, j ≠ i → d j = 0 then 1 else 0 := by
    intro d
    split_ifs with hd
    · refine Finset.prod_eq_one fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp
      · simp [hd j hj]
    · obtain ⟨j, hj⟩ := not_forall.mp hd
      obtain ⟨hj, hdj⟩ := Classical.not_imp.mp hj
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hdj])
  simp only [w728137, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Finsupp.single i m)]
  · refine ite_eq_left_iff.mpr fun hn => absurd ?_ hn
    intro j hj
    simp [Ne.symm hj]
  · intro d hd w713276
    refine ite_eq_right_iff.mpr fun w264725 => (w713276 ?_).elim
    have hdi : d = Finsupp.single i (d i) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Ne.symm hj, w264725 j hj]
    have w795580 := hh (mem_support_iff.mp hd)
    rw [hdi, Finsupp.weight_single] at w795580
    simp only [smul_eq_mul, Pi.one_apply, mul_one] at w795580
    rw [hdi, w795580]
  · intro hm
    rw [notMem_support_iff.mp hm, ite_self]

end w046405

open w046405 in
theorem w072207 : w046405 := by
  intro K _ n A B f
  refine ⟨w430284 A B f, w696147 f, fun m hf => w895530 A hf,
    fun L _ _ t => w518560 A f L t, fun m h hf => ?_⟩
  have he := w518560 A f K (Pi.single ⟨0, h⟩ 1)
  rw [← w538901 (w895530 A hf), ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  simpa [Pi.single_apply] using he

end w439130.v861911.w418408
