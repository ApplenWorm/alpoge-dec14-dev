import P.M83199
import P.M61102
import P.M01441
import P.M83316

noncomputable section

open MvPolynomial

namespace w439130.w705092.w151119

open w508528 w020340 w183268

theorem w223344 : w514921 := by
  intro δ Δ hδ hΔ R _ G x i I hG hx w564680
  obtain ⟨a, b, hD, hb⟩ := w921055 hδ hΔ i
  have w428092 : map (specialize G x) (w834734 δ) = G := w625359 x hG
  have w107972 : v080867 Δ G = (specialize G x) (v080867 Δ (w834734 δ)) := by rw [← w319597, w428092]
  have w333658 : (specialize G x) (eval (w819356 i) (w834734 δ)) = eval x G := by
    rw [w299476 G hx, w428092]
  have hz : ∀ j, (specialize G x) (eval (w819356 i) (pderiv j (w834734 δ))) = w466165 G x j := by
    intro j
    rw [w299476 G hx, ← pderiv_map, w428092]
    simp [w466165]
  have hh : ∀ m j, (specialize G x) (eval (w819356 i) (pderiv m (pderiv j (w834734 δ)))) =
      eval x (pderiv m (pderiv j G)) := by
    intro m j
    rw [w299476 G hx, ← pderiv_map, ← pderiv_map, w428092]
  have hI : eval x G ∈ I → ∀ p ∈ w733341 i δ, (specialize G x) p ∈ I := by
    intro h0 p hp
    have hle : w733341 i δ ≤ I.comap (specialize G x) := by
      refine Ideal.span_le.2 ?_
      rintro _ (rfl | ⟨j, rfl⟩)
      · simpa [w333658] using h0
      · simpa [hz j] using w564680 j
    exact hle hp
  have hsq : eval x G * (specialize G x) a ∈ I ^ 2 → v080867 Δ G ∈ I ^ 2 := by
    intro h0
    rw [w107972, hD, map_add, map_mul, w333658, map_sum]
    refine Ideal.add_mem _ h0 (Ideal.sum_mem _ fun j _ => ?_)
    rw [map_sum]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [map_mul, map_mul, hz j, hz k, pow_two]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (w564680 j) (w564680 k))
  refine ⟨fun h0 => hsq (by rw [h0, zero_mul]; exact Ideal.zero_mem _), ?_⟩
  intro y k h0 hyi hyk w635002
  by_cases hki : k = i
  · subst hki
    have w754179 : (1 : R) = 0 := hyk.symm.trans hyi
    have w264725 : ∀ r : R, r ∈ I ^ 2 := fun r => by
      rw [← mul_one r, w754179, mul_zero]; exact Ideal.zero_mem _
    exact w264725 _
  have w344537 : k ∈ ({i}ᶜ : Finset (Fin 3)) := by simpa using hki
  set c : Fin 3 → R := fun j => (specialize G x) (b k j + b j k) with hc
  set e : Fin 3 → Fin 3 → R := fun m j => eval x (pderiv m (pderiv j G)) with he
  have hT : ∀ m ∈ ({i}ᶜ : Finset (Fin 3)),
      (if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j ∈ I := by
    intro m hm
    have h1 := hI h0 _ (hb k w344537 m hm)
    rw [map_add, map_sum, apply_ite (specialize G x), map_zero] at h1
    simpa only [map_mul, hh, hc, he] using h1
  have hsum : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), y m *
      ((if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j) ∈ I :=
    Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _ (hT m hm)
  have w220781 : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * ∑ m, e m j * y m ∈ I :=
    Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ (w635002 j (by simpa using hj))
  have w441559 : ∀ j, ∑ m, e m j * y m = ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), e m j * y m := by
    intro j
    rw [← Finset.sum_add_sum_compl {i}, Finset.sum_singleton, hyi, mul_zero, zero_add]
  have he1 : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), y m *
      ((if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j) =
      (specialize G x) a + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * ∑ m, e m j * y m := by
    simp only [w441559, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mul_sum]
    simp only [w344537, ↓reduceIte]
    rw [hyk, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have ha : (specialize G x) a ∈ I := by
    have := I.sub_mem hsum w220781
    rwa [he1, add_sub_cancel_right] at this
  exact hsq (by rw [pow_two]; exact Ideal.mul_mem_mul h0 ha)

end w439130.w705092.w151119
