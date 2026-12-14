module
public import P.M14306

@[expose] public section

namespace w439130.V.w159965

open MvPolynomial w351061

variable (k : ℕ)

theorem v687924 {K : Type} [Field K] [Algebra ℚ K] (D : Derivation ℚ K K) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) : D (a / b) / (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  have key : D (a / b) = (D a - a / b * D b) / b := by
    rw [eq_div_iff hb]
    linear_combination -h
  rw [key]
  field_simp

theorem w355453 {K : Type} [Field K] (d w v : Fin k → K) (hd : ∀ i, d i ≠ 0) :
    (Matrix.of fun i j => (if i = j then d i else 0) + w i * v j).det =
      (∏ i, d i) * (1 + ∑ i, v i * (w i / d i)) := by
  have h : (Matrix.of fun i j => (if i = j then d i else 0) + w i * v j) =
      Matrix.diagonal d * (1 + Matrix.replicateCol (Fin 1) (fun i => w i / d i) * Matrix.replicateRow (Fin 1) v) := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton]
    split_ifs with hij
    · subst hij; field_simp [hd i]
    · field_simp [hd i]; ring
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  have h1 := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (fun i => w i / d i) v
  rw [dotProduct] at h1
  convert h1 using 3
  ext i j
  simp [Matrix.mul_apply]

section w639649

variable {k}

theorem w969271 (j : Fin k) : w196163 k j (w348401 k 0) = 0 := by
  simp [w348401]

theorem w202738 (i j : Fin k) :
    w196163 k j (w348401 k i.castSucc.succ) = if i = j then 1 else 0 := by
  rw [w348401, w510092, w818083]

theorem w406671 (j : Fin k) : w196163 k j (w348401 k (Fin.last (k + 1))) = -1 := by
  simp [w348401, w818083]

end w639649

def w700453 : Fin (k + 2) → Fin k → Fin (k + 2) × Fin (k + 2) :=
  Fin.cases (fun j => (j.castSucc.succ, Fin.last (k + 1)))
    (Fin.lastCases (motive := fun _ => Fin k → Fin (k + 2) × Fin (k + 2)) (fun j => (j.castSucc.succ, 0))
      (fun m j => if j = m then (Fin.last (k + 1), 0) else (j.castSucc.succ, 0)))

noncomputable def w278216 (o : Fin (k + 2)) (j : Fin k) : w747048 k :=
  w348401 k (w700453 k o j).1 / w348401 k (w700453 k o j).2

def w089386 (o : Fin (k + 2)) : ℚ := if o = Fin.last (k + 1) then 1 else -1

section w738162

variable {k}

theorem w388797 (i j : Fin k) :
    w196163 k j (w348401 k i.castSucc.succ) / w348401 k i.castSucc.succ =
      if i = j then (w348401 k i.castSucc.succ)⁻¹ else 0 := by
  rw [w202738]; split_ifs <;> simp

theorem w124610 (j : Fin k) :
    w196163 k j (w348401 k (Fin.last (k + 1))) / w348401 k (Fin.last (k + 1)) =
      -(w348401 k (Fin.last (k + 1)))⁻¹ := by
  rw [w406671, neg_div, one_div]

theorem w516811 : w348401 k 0 = 1 := by simp [w348401]

theorem w410869 : ∏ i, w348401 k i =
    (∏ i : Fin k, w348401 k i.castSucc.succ) * w348401 k (Fin.last (k + 1)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, w516811, one_mul, Fin.succ_last]

theorem w481297 : ∑ i : Fin k, w348401 k i.castSucc.succ =
    -1 - w348401 k (Fin.last (k + 1)) := by
  have h := w337045 k
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, w516811, Fin.succ_last] at h
  linear_combination h

theorem w492845 : ∏ i : Fin k, w348401 k i.castSucc.succ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => w044324 k _

theorem w799382 (o : Fin (k + 2)) (i j : Fin k) :
    w196163 k j (w278216 k o i) / w278216 k o i =
      w196163 k j (w348401 k (w700453 k o i).1) / w348401 k (w700453 k o i).1 -
        w196163 k j (w348401 k (w700453 k o i).2) / w348401 k (w700453 k o i).2 :=
  v687924 _ (w044324 k _) (w044324 k _)

theorem w555573 (o : Fin (k + 2)) :
    (Matrix.of fun i j => w196163 k j (w278216 k o i) / w278216 k o i).det * ∏ i, w348401 k i =
      w089386 k o * w348401 k o := by
  have hs0 := w044324 k (Fin.last (k + 1))
  have w846707 : ∀ i : Fin k, (w348401 k i.castSucc.succ)⁻¹ ≠ 0 :=
    fun i => inv_ne_zero (w044324 k _)
  have hP := w492845 (k := k)
  rw [w410869]
  induction o using Fin.cases with
  | zero =>
    have hM : (Matrix.of fun i j => w196163 k j (w278216 k 0 i) / w278216 k 0 i) =
        Matrix.of fun i j => (if i = j then (w348401 k i.castSucc.succ)⁻¹ else 0) +
          (w348401 k (Fin.last (k + 1)))⁻¹ * 1 := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, w799382]
      simp only [w700453, Fin.cases_zero]
      rw [w388797, w124610]
      ring
    have h0 : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := fun h => by simpa using congrArg Fin.val h
    rw [hM, w355453 k _ _ _ w846707, Finset.prod_inv_distrib, w089386, if_neg h0, w516811]
    have hS : ∑ i : Fin k, 1 * ((w348401 k (Fin.last (k + 1)))⁻¹ / (w348401 k i.castSucc.succ)⁻¹) =
        (∑ i : Fin k, w348401 k i.castSucc.succ) / w348401 k (Fin.last (k + 1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [hS, w481297]
    field_simp
    ring
  | succ o =>
    induction o using Fin.lastCases with
    | last =>
      have hM : (Matrix.of fun i j => w196163 k j (w278216 k (Fin.last k).succ i) /
            w278216 k (Fin.last k).succ i) =
          Matrix.of fun i j => (if i = j then (w348401 k i.castSucc.succ)⁻¹ else 0) + 0 * 0 := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, w799382]
        simp only [w700453, Fin.cases_succ, Fin.lastCases_last]
        rw [w388797, w969271]
        ring
      rw [hM, w355453 k _ _ _ w846707, Finset.prod_inv_distrib, w089386, if_pos (Fin.succ_last k)]
      rw [Fin.succ_last]
      simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one, Rat.cast_one, one_mul]
      field_simp
    | cast m =>
      have hM : (Matrix.of fun i j => w196163 k j (w278216 k m.castSucc.succ i) /
            w278216 k m.castSucc.succ i) =
          Matrix.of fun i j => (if i = j then (w348401 k i.castSucc.succ)⁻¹ else 0) +
            (if i = m then 1 else 0) * (-(w348401 k (Fin.last (k + 1)))⁻¹ -
              if j = m then (w348401 k m.castSucc.succ)⁻¹ else 0) := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, w799382]
        simp only [w700453, Fin.cases_succ, Fin.lastCases_castSucc]
        by_cases w588651 : i = m
        · subst w588651
          simp only [if_true]
          rw [w124610, w969271]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · simp only [if_neg w588651]
          rw [w388797, w969271]
          ring
      have w713276 : m.castSucc.succ ≠ Fin.last (k + 1) := by
        rw [← Fin.succ_last]; exact fun h => (Fin.castSucc_lt_last m).ne (Fin.succ_injective _ h)
      rw [hM, w355453 k _ _ _ w846707, Finset.prod_inv_distrib, w089386, if_neg w713276]
      have hS : ∑ i : Fin k, (-(w348401 k (Fin.last (k + 1)))⁻¹ -
            if i = m then (w348401 k m.castSucc.succ)⁻¹ else 0) *
            ((if i = m then 1 else 0) / (w348401 k i.castSucc.succ)⁻¹) =
          (-(w348401 k (Fin.last (k + 1)))⁻¹ - (w348401 k m.castSucc.succ)⁻¹) *
            w348401 k m.castSucc.succ := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      rw [hS]
      have hm0 := w044324 k m.castSucc.succ
      field_simp
      ring

theorem w524214 (o : Fin (k + 2)) :
    @Eq (w747048 k) ((w018343 k).w965591 (w278216 k o))
      (w089386 k o * w348401 k o / ∏ i, w348401 k i) :=
  eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun i _ => w044324 k i)
    (w555573 o)

end w738162

end w439130.V.w159965
