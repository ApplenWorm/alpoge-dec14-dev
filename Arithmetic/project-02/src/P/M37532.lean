import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w115970

variable {K : Type} [Field K] [Algebra ℂ K] {S : Subalgebra ℂ K} {ev : S →ₐ[ℂ] ℂ}
  {V : K → ℂ → Prop}

theorem w315752 (w000881 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {r : K} {v u : ℂ}
    (w573381 : V r v) (hu : V r u) : v = u := by
  obtain ⟨_, rfl⟩ := (w000881 r v).1 w573381
  obtain ⟨_, rfl⟩ := (w000881 r u).1 hu
  rfl

theorem v939105 (w000881 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {r s : K} {v u : ℂ}
    (hrv : V r v) (w905690 : V s u) : V (r * s) (v * u) := by
  obtain ⟨hr, rfl⟩ := (w000881 r v).1 hrv
  obtain ⟨hs, rfl⟩ := (w000881 s u).1 w905690
  refine (w000881 _ _).2 ⟨S.mul_mem hr hs, ?_⟩
  rw [show (⟨r * s, S.mul_mem hr hs⟩ : S) = ⟨r, hr⟩ * ⟨s, hs⟩ from rfl, map_mul]

theorem v082918 (w000881 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {ι : Type} (s : Finset ι)
    (f : ι → K) (g : ι → ℂ) (h : ∀ i, V (f i) (g i)) : V (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  have hm : ∀ i, f i ∈ S := fun i => ((w000881 _ _).1 (h i)).1
  have he : ∀ i, ev ⟨f i, hm i⟩ = g i := fun i => ((w000881 _ _).1 (h i)).2
  refine (w000881 _ _).2 ⟨S.sum_mem fun i _ => hm i, ?_⟩
  rw [show (⟨∑ i ∈ s, f i, S.sum_mem fun i _ => hm i⟩ : S) = ∑ i ∈ s, ⟨f i, hm i⟩ from
    Subtype.ext (by simp), map_sum]
  exact Finset.sum_congr rfl fun i _ => he i

theorem w427006 (w000881 : ∀ r v, V r v ↔ ∃ h : r ∈ S, ev ⟨r, h⟩ = v) {ι : Type} (s : Finset ι)
    (f : ι → K) (g : ι → ℂ) (h : ∀ i, V (f i) (g i)) : V (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  have hm : ∀ i, f i ∈ S := fun i => ((w000881 _ _).1 (h i)).1
  have he : ∀ i, ev ⟨f i, hm i⟩ = g i := fun i => ((w000881 _ _).1 (h i)).2
  refine (w000881 _ _).2 ⟨S.prod_mem fun i _ => hm i, ?_⟩
  rw [show (⟨∏ i ∈ s, f i, S.prod_mem fun i _ => hm i⟩ : S) = ∏ i ∈ s, ⟨f i, hm i⟩ from
    Subtype.ext (by simp), map_prod]
  exact Finset.prod_congr rfl fun i _ => he i

theorem w641452 {n : ℕ} (w : Fin n → ℂ) (hw : ∀ j, w j ≠ 0) (a : ℂ) (i : Fin n) :
    a / v926624 i w = a * w i / ∏ j, w j := by
  have hO : v926624 i w ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw j
  have hW : ∏ j, w j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw j
  rw [div_eq_div_iff hO hW, ← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i)]
  simp only [v926624]
  ring

end w115970

theorem w115970 : w519960 := by
  unfold w519960 v468567
  intro w204204 w403742 K _ _ X p t P D D' z z' c y w w' g g' h h' δ A hP hD hD' w573381 hs hs' hδ
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hP.1
  obtain ⟨q, ev, -, w000881⟩ := w403742 ℂ K X P b hP hb
  have e1 : v466245 D c y = v015178 D z' * v466245 D' c y := ((w204204 ℂ K p t D c y 0).2 D' z' hD').2.2
  refine ⟨w115970.w315752 w000881 hs (by rw [e1]; exact w115970.v939105 w000881 hδ hs'),
    fun hw l => ?_⟩
  have e2 : w886219 D c y (z' l) = ∑ i, D i (z' l) * w886219 D c y (z i) :=
    ((w204204 ℂ K p t D c y (z' l)).2 D z hD).1
  have w694113 : w886219 D c y (z' l) = v015178 D z' * w886219 D' c y (z' l) :=
    ((w204204 ℂ K p t D c y (z' l)).2 D' z' hD').2.1
  have h1 : ∀ i, (w886219 D c y (z i) * ∏ j ∈ Finset.univ.erase i, z j) * z i =
      w886219 D c y (z i) * ∏ j, z j := fun i => by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have w860464 : (w886219 D' c y (z' l) * ∏ j ∈ Finset.univ.erase l, z' j) * z' l =
      w886219 D' c y (z' l) * ∏ j, z' j := by
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
  have key : (∏ j, z' j) * ∑ i, (w886219 D c y (z i) * ∏ j ∈ Finset.univ.erase i, z j) * z i *
      D i (z' l) = v015178 D z' * (∏ j, z j) *
        ((w886219 D' c y (z' l) * ∏ j ∈ Finset.univ.erase l, z' j) * z' l) := by
    simp_rw [h1, w860464]
    rw [show (∑ i, w886219 D c y (z i) * (∏ j, z j) * D i (z' l)) =
        (∏ j, z j) * w886219 D c y (z' l) by
      rw [e2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, w694113]
    ring
  have hL := w115970.v939105 w000881 (w115970.w427006 w000881 Finset.univ z' w' fun j =>
      (w573381 j).2.1) (w115970.v082918 w000881 Finset.univ _ (fun i => g i * w i * A i l) fun i =>
      w115970.v939105 w000881 (w115970.v939105 w000881 (w573381 i).2.2.1 (w573381 i).1)
        ((w573381 l).2.2.2.2 i))
  have hR := w115970.v939105 w000881 (w115970.v939105 w000881 hδ
      (w115970.w427006 w000881 Finset.univ z w fun j => (w573381 j).1))
      (w115970.v939105 w000881 (w573381 l).2.2.2.1 (w573381 l).2.1)
  rw [key] at hL
  have E := w115970.w315752 w000881 hL hR
  have hW : ∏ j, w j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hw j).1
  have hW' : ∏ j, w' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hw j).2
  calc ∑ i, g i / v926624 i w * A i l = (∑ i, g i * w i * A i l) / ∏ j, w j := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by
          rw [w115970.w641452 w (fun j => (hw j).1)]; ring
    _ = δ * (g' l * w' l / ∏ j, w' j) := by
        field_simp
        linear_combination E
    _ = δ * (g' l / v926624 l w') := by
        rw [w115970.w641452 w' (fun j => (hw j).2)]

end w439130.w691679
