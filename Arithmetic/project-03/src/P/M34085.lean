module

public import P.M82179

@[expose] public section

namespace w439130.v447140.v804606
open NumberField

private lemma w313632 {K : Type} [AddCommMonoid K] {r : ℕ} (I : Finset (Fin r))
    (j₀ : Fin r) (g : Fin r → K) :
    ∑ i, g ((I.erase j₀).equivFin.symm i) = ∑ j ∈ I.erase j₀, g j := by
  rw [Equiv.sum_comp (I.erase j₀).equivFin.symm (fun s => g s)]
  exact Finset.sum_coe_sort _ g

theorem w169801 : w611955 := by
  intro w459078 w870845 K _ _ T r a I j₀ w095346
  classical
  by_cases ha : a j₀ = 0
  · refine Set.finite_empty.subset ?_
    rintro x ⟨-, -, -, w159613⟩
    exact w159613.2.1 j₀ w095346 (by simp [ha])
  let e : Fin (I.erase j₀).card ≃ {j // j ∈ I.erase j₀} := (I.erase j₀).equivFin.symm
  let a' : Fin (I.erase j₀).card → K := fun i => -a (e i) / a j₀
  obtain ⟨A, hA⟩ := w459078 (I.erase j₀).card (Module.finrank ℚ K)
  let C : ℝ := A * (1 + w819823 a' + Real.log |(discr K : ℝ)| + Real.log (w285502 T))
  let f : (Fin r → K) → (Fin (I.erase j₀).card → K) := fun x i => x (e i)
  have w703215 : ∀ i, ((e i : {j // j ∈ I.erase j₀}) : Fin r) ∈ I :=
    fun i => Finset.mem_of_mem_erase (e i).2
  refine Set.Finite.of_finite_image (f := f) ((w870845 K _ C).subset ?_) ?_
  · rintro _ ⟨x, ⟨hx0, -, hxu, w159613⟩, rfl⟩
    have w446516 : ∑ j ∈ I.erase j₀, a j * x j = -a j₀ := by
      have h := w159613.2.2.1
      simp only at h
      rw [← Finset.add_sum_erase I _ w095346, hx0, mul_one] at h
      linear_combination h
    have w269974 : ∀ J : Finset (Fin (I.erase j₀).card),
        ∑ i ∈ J, a' i * f x i = -(a j₀)⁻¹ * ∑ i ∈ J, a (e i) * x (e i) := by
      intro J
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a', f]
      ring
    refine hA K rfl T a' (f x) (fun i => hxu _ (w703215 i)) ?_ ?_
    · rw [w269974,
        w313632 I j₀ (fun j => a j * x j), w446516, neg_mul_neg, inv_mul_cancel₀ ha]
    · intro J w513829 h
      let emb : Fin (I.erase j₀).card ↪ Fin r :=
        e.toEmbedding.trans (Function.Embedding.subtype _)
      have w023720 : J.map emb ⊂ I := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨j₀, w095346, ?_⟩
        · intro j hj
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
          exact w703215 i
        · intro hj
          obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hj
          exact Finset.ne_of_mem_erase (e i).2 hi
      have w713276 := w159613.2.2.2 _ w023720 (w513829.map)
      rw [Finset.sum_map] at w713276
      rw [w269974] at h
      exact w713276 ((mul_eq_zero.1 h).resolve_left (by simpa using ha))
  · rintro x ⟨hx0, hx1, -, -⟩ y ⟨hy0, hy1, -, -⟩ hxy
    funext j
    by_cases w187398 : j ∈ I
    · by_cases hj : j = j₀
      · rw [hj, hx0, hy0]
      · have hm : j ∈ I.erase j₀ := Finset.mem_erase.2 ⟨hj, w187398⟩
        have := congrFun hxy (e.symm ⟨j, hm⟩)
        simpa [f] using this
    · rw [hx1 j w187398, hy1 j w187398]

end w439130.v447140.v804606
