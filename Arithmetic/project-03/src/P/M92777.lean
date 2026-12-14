module
public import P.M74252

@[expose] public section

noncomputable section

namespace w439130.w611278

open Function

variable {g : ℕ}

private def w841734 (D : ℕ) (w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)) :
    (Fin g × Fin g) ⊕ Fin g → ℤ :=
  Sum.elim (fun p => ((D : ℚ) * w294945.1 p.1 p.2).num) fun j => ((D : ℚ) * w294945.2 j).num

private def w135383 (D : ℕ) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) :
    Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun j k =>
    (((D : ℝ) * (t (Sum.inl (j, k)) + t (Sum.inl (k, j))) : ℝ) : ℂ) + if j = k then Complex.I else 0

private def w951416 (D : ℕ) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) : Fin g → ℂ :=
  fun j => (((D : ℝ) * t (Sum.inr j) : ℝ) : ℂ)

private lemma w131697 (D : ℕ) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) :
    w137641 (w135383 D t) := by
  refine ⟨Matrix.IsSymm.ext fun j k => ?_, ?_⟩
  · by_cases h : j = k
    · subst h; rfl
    · simp [w135383, h, Ne.symm h, add_comm]
  · have w588651 : (w135383 D t).map Complex.im = 1 := by
      ext j k
      by_cases h : j = k <;> simp [w135383, Matrix.one_apply, h]
    rw [w588651]
    exact Matrix.PosDef.one

private lemma w701921 {D : ℕ} {w294945 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)}
    (hA : w294945.1.IsSymm) (hAD : ∀ j k, ((D : ℚ) * w294945.1 j k).den = 1)
    (w889214 : ∀ j, ((D : ℚ) * w294945.2 j).den = 1) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) :
    w329949 w294945.1 w294945.2 (w135383 D t) (w951416 D t) =
      Complex.exp (-(Real.pi * ∑ j, (w294945.1 j j : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ i, (w841734 D w294945 i : ℝ) * t i : ℝ) : ℂ)) := by
  have hA' : ∀ j k, (((D : ℚ) * w294945.1 j k).num : ℂ) = (D : ℂ) * (w294945.1 j k : ℂ) := fun j k => by
    have h := congrArg (fun q : ℚ => (q : ℂ)) (Rat.coe_int_num_of_den_eq_one (hAD j k))
    push_cast at h
    exact h
  have hv' : ∀ j, (((D : ℚ) * w294945.2 j).num : ℂ) = (D : ℂ) * (w294945.2 j : ℂ) := fun j => by
    have h := congrArg (fun q : ℚ => (q : ℂ)) (Rat.coe_int_num_of_den_eq_one (w889214 j))
    push_cast at h
    exact h
  have hsymm : ∑ j, ∑ k, (w294945.1 j k : ℂ) * (t (Sum.inl (k, j)) : ℂ) =
      ∑ j, ∑ k, (w294945.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hA.apply]
  have hτ : ∑ j, ∑ k, (w294945.1 j k : ℂ) * w135383 D t j k =
      2 * (D : ℂ) * ∑ j, ∑ k, (w294945.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) +
        Complex.I * ∑ j, (w294945.1 j j : ℂ) := by
    simp only [w135383, Matrix.of_apply, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib]
    have e1 : ∑ j, ∑ k, (w294945.1 j k : ℂ) * ((D : ℂ) * (t (Sum.inl (j, k)) : ℂ)) =
        (D : ℂ) * ∑ j, ∑ k, (w294945.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ j, ∑ k, (w294945.1 j k : ℂ) * ((D : ℂ) * (t (Sum.inl (k, j)) : ℂ)) =
        (D : ℂ) * ∑ j, ∑ k, (w294945.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) := by
      rw [← hsymm]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have w694113 : ∑ j, (w294945.1 j j : ℂ) * Complex.I = Complex.I * ∑ j, (w294945.1 j j : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e1, e2, w694113]
    ring
  rw [w329949, ← Complex.exp_add, hτ]
  congr 1
  push_cast
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, w841734, Sum.elim_inl,
    Sum.elim_inr, hA', hv', w951416]
  push_cast
  have f1 : ∑ x, ∑ y, (D : ℂ) * (w294945.1 x y : ℂ) * (t (Sum.inl (x, y)) : ℂ) =
      (D : ℂ) * ∑ x, ∑ y, (w294945.1 x y : ℂ) * (t (Sum.inl (x, y)) : ℂ) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have f2 : ∑ x, (w294945.2 x : ℂ) * ((D : ℂ) * (t (Sum.inr x) : ℂ)) =
      ∑ x, (D : ℂ) * (w294945.2 x : ℂ) * (t (Sum.inr x) : ℂ) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [f1, f2]
  linear_combination ((Real.pi : ℂ) * ∑ j, (w294945.1 j j : ℂ)) * Complex.I_mul_I

theorem w135314 : w549395 := by
  intro w796801 g D c hD hsupp hsum
  classical
  let S := Function.support c
  let F : S → ((Fin g × Fin g) ⊕ Fin g → ℤ) := fun x => w841734 D x.1
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hF : Injective F := by
    rintro ⟨⟨A, v⟩, hx⟩ ⟨⟨A', v'⟩, hy⟩ h
    obtain ⟨-, hA, w573381⟩ := hsupp _ hx
    obtain ⟨-, hA', hv'⟩ := hsupp _ hy
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · ext j k
      have h1 := congrArg (fun n : ℤ => (n : ℚ)) (congrFun h (Sum.inl (j, k)))
      simp only [F, w841734, Sum.elim_inl] at h1
      rw [Rat.coe_int_num_of_den_eq_one (hA j k), Rat.coe_int_num_of_den_eq_one (hA' j k)] at h1
      exact mul_left_cancel₀ hD' h1
    · funext j
      have h1 := congrArg (fun n : ℤ => (n : ℚ)) (congrFun h (Sum.inr j))
      simp only [F, w841734, Sum.elim_inr] at h1
      rw [Rat.coe_int_num_of_den_eq_one (w573381 j), Rat.coe_int_num_of_den_eq_one (hv' j)] at h1
      exact mul_left_cancel₀ hD' h1
  let w : S → ℂ := fun x => c x * Complex.exp (-(Real.pi * ∑ j, (x.1.1 j j : ℂ)))
  let c' : ((Fin g × Fin g) ⊕ Fin g → ℤ) → ℂ := extend F w 0
  have key : ∀ t : (Fin g × Fin g) ⊕ Fin g → ℝ,
      (fun n => c' n * Complex.exp (2 * Real.pi * Complex.I *
        ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) =
      extend F (fun x : S => c x * w329949 x.1.1 x.1.2 (w135383 D t)
        (w951416 D t)) 0 := by
    intro t
    funext n
    by_cases hn : ∃ x, F x = n
    · obtain ⟨x, rfl⟩ := hn
      obtain ⟨hs, hA, w573381⟩ := hsupp _ x.2
      simp only [c', hF.extend_apply, w]
      rw [w701921 hs hA w573381]
      ring
    · simp [c', extend_apply' _ _ _ hn]
  have hsum' : ∀ t : (Fin g × Fin g) ⊕ Fin g → ℝ,
      HasSum (fun n => c' n * Complex.exp (2 * Real.pi * Complex.I *
        ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) 0 := by
    intro t
    rw [key t, hasSum_extend_zero hF]
    refine (hasSum_subtype_iff_of_support_subset (s := S) fun x hx => ?_).2
      (hsum _ _ (w131697 D t)).2
    exact left_ne_zero_of_mul hx
  have hnorm : Summable fun n => ‖c' n‖ := by
    have h0 := (hsum _ (w951416 D 0) (w131697 D 0)).1
    have hc0 : c' = extend F (fun x : S => c x * w329949 x.1.1 x.1.2
        (w135383 D 0) (w951416 D 0)) 0 := by
      rw [← key 0]
      funext n
      simp
    have hn : (fun n => ‖c' n‖) = extend F (fun x : S => ‖c x * w329949 x.1.1 x.1.2
        (w135383 D 0) (w951416 D 0)‖) 0 := by
      funext n
      rw [hc0, apply_extend norm]
      congr 1
      funext m
      simp
    rw [hn, summable_extend_zero hF]
    exact h0.subtype S
  have hc' := w796801 _ c' hnorm hsum'
  funext w294945
  by_contra h
  have h1 := congrFun hc' (F ⟨w294945, h⟩)
  simp only [c', hF.extend_apply, w, Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero,
    or_false] at h1
  exact h h1

end w439130.w611278
