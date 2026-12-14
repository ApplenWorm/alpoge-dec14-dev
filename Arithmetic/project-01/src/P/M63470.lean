import P.M18148
import P.M92706

set_option autoImplicit false
noncomputable section
namespace w675311

theorem w360751 : v119115 → w429500 := by
  intro o k E _ _ _ _ _ p τ δ hb
  have _i : CharZero k := RingHom.charZero (algebraMap k ℂ)
  obtain ⟨L, _, _, _, _, j, top, ht⟩ := w803620.w897264.w758238 hb.basis ℂ
  have w465623 := w803620.w897264.w774972 j hb.basis top ht
  obtain ⟨δ', hδ⟩ := (o.w643805 ℂ L).2.1 p _ w465623
  refine ⟨L, inferInstance, inferInstance, j.toRingHom, δ',
    ⟨w992334.v704198 j hb.fg top, w465623.isTranscendenceBasis_iff_isAlgebraic.2 (w803620.w897264.v784864 j hb.basis top), hδ⟩,
    fun c => (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c), fun a x => ?_, top,
    fun x hx => w992334.v666667 j hb.fg hb.basis w465623 top x hx, fun O hO => ?_⟩
  · let _i : Algebra E L := j.toRingHom.toAlgebra
    have _i : IsScalarTower k E L := .of_algebraMap_eq fun c => (j.commutes c).symm
    have h := ((o.w643805 k L).2.2 E).2 p τ δ hb.basis hb.dual ((δ' a).restrictScalars k) x
    have h' : δ' a (j x) = ∑ b, j (δ b x) * δ' a ((j ∘ τ) b) := h
    simp only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h'
    exact h'
  · obtain ⟨O', h1, h2, h3⟩ := w992334.w290733 j (w803620.w897264.w353679 (F := ℂ) w992334.w783857 j hb.basis w465623) O hO
    refine ⟨O', h1, SetLike.ext fun x => ⟨fun hx => ?_, h2 x⟩, h3⟩
    refine h3 1 (fun _ => 1) (fun _ => x) (linearIndependent_unique_iff.2 one_ne_zero) ?_ 0
    rw [Fin.sum_univ_one, one_smul]
    exact hx

end w675311
