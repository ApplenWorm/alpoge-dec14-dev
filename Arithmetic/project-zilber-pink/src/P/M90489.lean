import Mathlib
import P.M08264
import P.M04336
import P.M05590
import P.M59122

namespace v648205

namespace w052580

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem w118275 (h : w740790) : w001138 := by
  intro N _ χ s hs0 hs1 w579418
  let K := CyclotomicField N ℚ
  have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {N} ℚ K
  have hN : N ≠ 0 := NeZero.ne N
  obtain ⟨Z, w675658, w025614, w859173⟩ := h K
  have hs : s ≠ 1 := by
    intro h1
    rw [h1] at hs1
    simp at hs1
  have hF : DifferentiableOn ℂ (fun t ↦ Z t * w776069 N K t) {(1 : ℂ)}ᶜ :=
    (w675658.mul (w572350 (K := K) hN)).differentiableOn
  have hG : DifferentiableOn ℂ
      (fun t ↦ (t - 1) * ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction t) {(1 : ℂ)}ᶜ := by
    intro t ht
    have ht' : t ≠ 1 := ht
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul (differentiableAt_id.sub_const 1)
    have := DifferentiableAt.fun_finsetProd (u := Finset.univ)
      (f := fun (χ' : DirichletCharacter ℂ N) t ↦ χ'.LFunction t) (x := t)
      (fun χ' _ ↦ DirichletCharacter.differentiableAt_LFunction χ' t (Or.inl ht'))
    simpa using this
  have w214820 : ∀ t : ℂ, 1 < t.re →
      Z t * w776069 N K t = (t - 1) * ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction t := by
    intro t ht
    rw [w025614 t ht, mul_assoc, w119993 (N := N) (K := K) ht]
  have key := w966927 hF hG w214820 (s := s) hs
  have w728137 : ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction s = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ χ) w579418
  simp only [w728137, mul_zero] at key
  rcases mul_eq_zero.mp key with w512847 | hB
  · exact w859173 s hs0 w512847
  · exact absurd hB (w230730 (K := K) hN hs0)

end w052580

end v648205
