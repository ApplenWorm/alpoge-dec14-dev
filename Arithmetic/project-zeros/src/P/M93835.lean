module

public import P.M34514

@[expose] public section

noncomputable section
namespace w883580
namespace w668045
open w357961 Polynomial

section w310676
variable {A : v746865} {k : ℕ} (E : v746865.w494126 A k) {s : Fin k → ℕ} {e : ℕ}

def w803184 (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) : ℚ[X] :=
  w882052 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * w429289 s e (w390915 E) p

theorem w864949 (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) (r : Fin (e + ∑ v, s v)) :
    (w837720 ℚ (w375952 E s e)).mulVec c r = (w803184 E c).coeff r := by
  have h1 : ∀ j : Fin e, w882052 E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (w882052 E s * X ^ (j : ℕ)) := fun j => by ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, w091833, w162686, w904492.w165934,
    w803184, Finset.mul_sum, h1, coeff_add, finsetSum_coeff, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem w513782 (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) :
    (w803184 E c).natDegree ≤ e + ∑ v, s v - 1 := by
  unfold w803184
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have h1 := w215816 Finset.univ (fun v => w390915 E v 0) s
    have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [w798856]
    exact natDegree_mul_le.trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (w214088 he _ p)

theorem w676720 {ι : Type} [DecidableEq ι] (N : ℕ) (t : Finset ι) (f : ι → ℚ[X]) :
    reflect N (∑ p ∈ t, f p) = ∑ p ∈ t, reflect N (f p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

theorem w505116 (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) :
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

theorem w397854 (h₀ : E.w932892 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) {c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ}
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
    {c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ} (hc : (w837720 ℚ (w375952 E s e)).mulVec c = 0) : c = 0 := by
  apply w397854 E h₀ he
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [w864949] at this
    simpa using this
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by have := w513782 E he c; omega)

theorem w258358 (h₀ : E.w932892 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) :
    Function.Injective (w375952 E s e).mulVec := by
  intro a b hab
  have h : (w837720 ℚ (w375952 E s e)).mulVec (Int.castRingHom ℚ ∘ (a - b)) = 0 := by
    funext r
    have := RingHom.map_mulVec (Int.castRingHom ℚ) (w375952 E s e) (a - b) r
    rw [Matrix.mulVec_sub, hab, sub_self] at this
    have e2 : w837720 ℚ (w375952 E s e) = (w375952 E s e).map (Int.castRingHom ℚ) := rfl
    rw [e2, ← this]
    simp
  have h' := w228380 E h₀ he h
  funext i
  have hi := congrFun h' i
  simp only [Function.comp_apply, Pi.zero_apply, Pi.sub_apply, map_sub, eq_intCast] at hi
  exact_mod_cast sub_eq_zero.1 hi

theorem w232276 (h₀ : E.w932892 (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x : Fin e ⊕ (Σ v, Fin (s v)) → A.M.W} (hx : v089970 A.M.W (w837720 ℚ (w375952 E s e)) x = 0) : x = 0 := by
  have w441061 : LinearMap.ker (Matrix.toLin' (w837720 ℚ (w375952 E s e))) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => w228380 E h₀ he (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (w837720 ℚ (w375952 E s e))).exists_leftInverse_of_injective w441061
  have hst : LinearMap.toMatrix' g * w837720 ℚ (w375952 E s e) = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (w837720 ℚ (w375952 E s e))]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = v089970 A.M.W (LinearMap.toMatrix' g * w837720 ℚ (w375952 E s e)) x := by rw [hst]; simp
    _ = v089970 A.M.W (LinearMap.toMatrix' g) (v089970 A.M.W (w837720 ℚ (w375952 E s e)) x) := w963817 _ _ _
    _ = 0 := by rw [hx, map_zero]


theorem w141972 (hk : 1 ≤ k) (he : 2 * ∑ v, s v + 1 ≤ e) :
    w027489 (w837720 ℚ (w375952 E s e)) ((2 * E.H) ^ (e + ∑ v, s v - 1)) := by
  have w023342 : ∀ v a b, |E.w858857 v a b| ≤ (E.H : ℤ) := by
    intro v a b
    have h1 : (E.w858857 v a b).natAbs ≤ v232916 (E.w858857 v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.w858857 v p.1 p.2).natAbs) (Finset.mem_univ (a, b))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans (E.bound v)
  have hH : (1 : ℤ) ≤ E.H := by
    by_contra hH
    have hz : ∀ a b, E.w858857 ⟨0, hk⟩ a b = 0 := fun a b => abs_nonpos_iff.1 ((w023342 _ a b).trans (by omega))
    have := E.one ⟨0, hk⟩
    rw [Matrix.det_fin_two, hz, hz, hz, hz] at this
    simp at this
  have h1 : ∀ v a, |(w015576 E v a).1| ≤ E.H := fun v a => w023342 v a 0
  have h2 : ∀ v a, |(w015576 E v a).2| ≤ E.H := fun v a => w023342 v a 1
  have w313712 : ∀ m, |(1 : ℤ[X]).coeff m| ≤ 1 := fun m => by
    rw [coeff_one]
    split_ifs <;> simp
  have w021917 : (1 : ℤ) ≤ 2 * E.H := by omega
  have hint : ∀ r c, |w375952 E s e r c| ≤ (2 * (E.H : ℤ)) ^ (e + ∑ v, s v - 1) := by
    intro r c
    rcases c with j | p
    · simp only [w375952, Sum.elim_inl, coeff_mul_X_pow']
      split_ifs
      · have := w493060 Finset.univ (fun v => w015576 E v 0) s (fun v => h1 v 0)
          (fun v => h2 v 0) w313712 (r - j)
        rw [mul_one, mul_one] at this
        exact this.trans (pow_le_pow_right₀ w021917 (by omega))
      · simp only [abs_zero]
        positivity
    · have hp : ∀ m, |(∏ u ∈ Finset.univ.erase p.1, w206463 (w015576 E u 0) ^ (3 * s u)).coeff m| ≤
          (2 * (E.H : ℤ)) ^ (∑ u ∈ Finset.univ.erase p.1, 3 * s u) := fun m => by
        simpa using w493060 (Finset.univ.erase p.1) (fun v => w015576 E v 0)
          (fun u => 3 * s u) (fun v => h1 v 0) (fun v => h2 v 0) w313712 m
      have hq := w523931 (h1 p.1 1) (h2 p.1 1) hp (w003187 s e p.1 - p.2)
      have hl := w523931 (h1 p.1 0) (h2 p.1 0) hq p.2 r
      simp only [w375952, Sum.elim_inr, w429289, mul_assoc]
      rw [← w740780 he p, pow_add, pow_add, mul_assoc]
      exact hl
  intro r c
  simp only [w837720, Matrix.map_apply, Rat.cast_intCast]
  exact_mod_cast hint r c

end w310676

end w668045

end w883580
