module
public import P.M91136

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field.w569962.w842134
open w357961 Polynomial
open w883580.w668045 (w429289 w003187 w740780 w214088 w904206 w683045 w829652 w583652 w215816 w995887 w037565 w991434 w244461 w072588 w710360)

section w310676
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ} (E : h.w555175 k) {s : Fin k → ℕ} {e : ℕ}

def w803184 (c : Fin e ⊕ (Σ v, Fin (s v)) → L) : L[X] :=
  w882052 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * w429289 s e (w390915 E) p

theorem w864949 (c : Fin e ⊕ (Σ v, Fin (s v)) → L) (r : Fin (e + ∑ v, s v)) :
    (w375952 E s e).mulVec c r = (w803184 E c).coeff r := by
  have h1 : ∀ j : Fin e, w882052 E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (w882052 E s * X ^ (j : ℕ)) := fun j => by ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, w321492, w055089, w904492.w165934,
    w803184, Finset.mul_sum, h1, coeff_add, finsetSum_coeff, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem w513782 (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :
    (w803184 E c).natDegree ≤ e + ∑ v, s v - 1 := by
  unfold w803184
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have h1 := w215816 Finset.univ (fun v => w390915 E v 0) s
    have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [w798856]
    exact natDegree_mul_le.trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (w214088 he _ p)

theorem w676720 {ι : Type} [DecidableEq ι] (N : ℕ) (t : Finset ι) (f : ι → L[X]) :
    reflect N (∑ p ∈ t, f p) = ∑ p ∈ t, reflect N (f p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

theorem w505116 (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :
    reflect (e + ∑ v, s v - 1) (w803184 E c) =
      (∏ v, w206463 ((w390915 E v 0).2, (w390915 E v 0).1) ^ s v) *
          reflect (e - 1) (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)) +
        ∑ p, C (c (Sum.inr p)) * w429289 s e (fun v a => ((w390915 E v a).2, (w390915 E v a).1)) p := by
  unfold w803184
  rw [reflect_add]
  congr 1
  · have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [show e + ∑ v, s v - 1 = ∑ v, s v + (e - 1) by omega, w798856,
      reflect_mul _ _ (w215816 _ _ _) h2, w991434]
  · rw [w676720]
    exact Finset.sum_congr rfl fun p _ => by rw [reflect_C_mul, w904206 he]

theorem w357428 (h₀ : E.w932892 (0, 1)) (v : Fin k) : E.g v 0 1 ≠ 0 := by
  have := h₀.2 v
  simpa [w904492.v999155.v957874] using this

theorem w397854 (h₀ : E.w932892 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) {c : Fin e ⊕ (Σ v, Fin (s v)) → L}
    (hc : w803184 E c = 0) : c = 0 := by
  have hrel := w505116 E he c
  rw [hc, reflect_zero] at hrel
  have hd := w710360 (fun v => ((w390915 E v 0).2, (w390915 E v 0).1))
    (fun v => ((w390915 E v 1).2, (w390915 E v 1).1)) s (w003187 s e) (fun v => w357428 E h₀ v)
    (fun v => w244461 fun h => E.det v (by
      simp only [w390915] at h
      rw [Matrix.det_fin_two]
      linear_combination -h))
    (fun v u hvu => w244461 fun h => E.w560302 hvu (by
      simp only [w390915] at h
      linear_combination -h))
    _ (fun p => c (Sum.inr p)) hrel.symm
  have hr : ∀ p, c (Sum.inr p) = 0 := fun p => congrFun hd p
  have hx : w882052 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) = 0 := by
    simpa [w803184, hr] using hc
  have hπ : w882052 E s ≠ 0 := by
    rw [w798856]
    refine Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h0 => w357428 E h₀ v ?_
    have := congrArg (coeff · 0) h0
    simpa [w206463, w390915] using this
  have hx0 := (mul_eq_zero.1 hx).resolve_left hπ
  funext i
  rcases i with j | p
  · have := congrArg (coeff · (j : ℕ)) hx0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this
  · exact hr p

theorem w228380 (h₀ : E.w932892 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {c : Fin e ⊕ (Σ v, Fin (s v)) → L} (hc : (w375952 E s e).mulVec c = 0) : c = 0 := by
  apply w397854 E h₀ he
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [w864949] at this
    simpa using this
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by have := w513782 E he c; omega)

theorem w232276 (h₀ : E.w932892 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W} (hx : v089970 h.W.M.W (w375952 E s e) x = 0) : x = 0 := by
  have w441061 : LinearMap.ker (Matrix.toLin' (w375952 E s e)) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => w228380 E h₀ he (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (w375952 E s e)).exists_leftInverse_of_injective w441061
  have hst : LinearMap.toMatrix' g * w375952 E s e = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (w375952 E s e)]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = v089970 h.W.M.W (LinearMap.toMatrix' g * w375952 E s e) x := by rw [hst]; simp
    _ = v089970 h.W.M.W (LinearMap.toMatrix' g) (v089970 h.W.M.W (w375952 E s e) x) := w963817 _ _ _
    _ = 0 := by rw [hx, map_zero]



end w310676

end w883580.Field.w569962.w842134
