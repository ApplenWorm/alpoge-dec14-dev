module
public import P.M32015

@[expose] public section

namespace w439130.V.w159965

open MvPolynomial w351061

variable {k : ℕ}

noncomputable def w921053 (i : Fin (k + 2)) : w747048 k :=
  w348401 k i / ∏ j, w348401 k j

theorem w752264 (b i : Fin (k + 2)) :
    w348401 k i / w348401 k b ∈ (w018343 k).w667821 b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem w779374 {b : Fin (k + 2)} {q : PrimeSpectrum ((w018343 k).w667821 b)}
    {y : w747048 k} (h : y ∈ (w018343 k).w667821 b) : (w018343 k).w317210 b q y :=
  ⟨1, fun h1 => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by
    change (1 : w747048 k) * y ∈ _
    rw [one_mul]; exact h⟩

theorem w347391 (b a l : Fin (k + 2)) :
    (∏ i, w348401 k i / w348401 k b) * (w348401 k a / w348401 k l) ∈
      (w018343 k).w667821 b := by
  have hl := w044324 k l
  have hb := w044324 k b
  have h : (∏ i, w348401 k i / w348401 k b) * (w348401 k a / w348401 k l) =
      (w348401 k a / w348401 k b) *
        ∏ i ∈ Finset.univ.erase l, w348401 k i / w348401 k b := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w348401 k i / w348401 k b)
      (Finset.mem_univ l)]
    field_simp
  rw [h]
  exact mul_mem (w752264 b a) (Subalgebra.prod_mem _ fun i _ => w752264 b i)

theorem w177993 {b : Fin (k + 2)} {y z : w747048 k} (h : y * z ∈ (w018343 k).w667821 b) :
    y ^ 1 * z ∈ (w018343 k).w667821 b := by
  rwa [pow_one]

theorem w062076 {b : Fin (k + 2)} {y z w : w747048 k}
    (h : y * (w / z) ∈ (w018343 k).w667821 b) : y ^ 1 * (z / w)⁻¹ ∈ (w018343 k).w667821 b := by
  rwa [pow_one, inv_div]

theorem w274571 (b : Fin (k + 2)) (q : PrimeSpectrum ((w018343 k).w667821 b)) (a l : Fin (k + 2)) :
    (w018343 k).w000290 b q (w348401 k a / w348401 k l) := by
  have hg : ∀ j : Fin (w018343 k).r,
      @Eq (w747048 k) (aeval (fun i => (w018343 k).x i / (w018343 k).x b) ((w018343 k).g j))
        (∏ i, w348401 k i / w348401 k b) := by
    intro j
    change aeval (fun i => w348401 k i / w348401 k b) (w373006 k) = _
    simp [w373006]
  refine ⟨div_ne_zero (w044324 k a) (w044324 k l), fun j => ⟨1, ?_, ?_⟩⟩
  · apply w779374
    rw [hg]
    exact w177993 (w347391 b a l)
  · apply w779374
    rw [hg]
    exact w062076 (w347391 b l a)

noncomputable def w078798 (o : Fin (k + 2)) : w747048 k := (w018343 k).w965591 (w278216 k o)

theorem w208411 (o : Fin (k + 2)) :
    w078798 o = w089386 k o * w348401 k o / ∏ i, w348401 k i :=
  w524214 o

noncomputable def w348651 (i b o : Fin (k + 2)) : w747048 k :=
  if o = b then 0 else if o = Fin.last (k + 1) then -(w348401 k i / w348401 k b)
    else w348401 k i / w348401 k b

theorem w692468 (i b : Fin (k + 2)) :
    w921053 i = ∑ o : Fin (k + 2), w348651 i b o * w078798 o := by
  have hP : ∏ j, w348401 k j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => w044324 k j
  have hb := w044324 k b
  simp only [w208411, w921053, w348651]
  have w220495 : ∀ o : Fin (k + 2), (if o = b then (0 : w747048 k) else
      if o = Fin.last (k + 1) then -(w348401 k i / w348401 k b)
        else w348401 k i / w348401 k b) *
        (w089386 k o * w348401 k o / ∏ j, w348401 k j) =
      -(w348401 k i / w348401 k b) * w348401 k o / ∏ j, w348401 k j -
        if o = b then -(w348401 k i / w348401 k b) * w348401 k o /
          ∏ j, w348401 k j else 0 := by
    intro o
    unfold w089386
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun o _ => w220495 o, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ b,
    if_pos (Finset.mem_univ b), ← Finset.sum_div, ← Finset.mul_sum, w337045]
  field_simp
  ring

theorem w879821 (i b : Fin (k + 2)) :
    w921053 i / w348401 k b ^ 0 =
      ∑ o : Fin (k + 2), w348651 i b o * ∏ _e : Fin 1, w078798 o := by
  rw [pow_zero, div_one, w692468 i b]
  simp

theorem w392859 (i : Fin (k + 2)) :
    (w018343 k).w248041 1 0 (w921053 i) := by
  intro b q
  refine ⟨k + 2, w348651 i b, fun o _ => w278216 k o, ?_, ?_, ?_⟩
  · intro o
    apply w779374
    unfold w348651
    split_ifs
    · exact zero_mem _
    · exact neg_mem (w752264 b i)
    · exact w752264 b i
  · intro o _ j
    exact w274571 b q _ _
  · exact w879821 i b

end w439130.V.w159965
