module
public import P.M15286

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w796603 : w659270 := by
  intro p _ n d F hd hF hp hsq
  obtain ⟨α, β, hfac, hα, hαβ⟩ := w491325 p d F hd hF hp hsq
  refine ⟨α, β, fun j _ => ?_, fun i => Or.inl (hα i), hαβ⟩
  have key : w419294 p n F = eval₂Hom (WittVector.map (algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n))))
      (w317477 p (w635352 n) (w080701.w702044 p)) (MvPolynomial.map (Int.castRingHom (WittVector p (w080701.w702044 p))) F) := by
    rw [w419294, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have w264725 : w419294 p n F = ∏ i, w545600 p n (α i) (β i) := by
    rw [key, hfac, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [w545600]
  rw [w264725]

end w439130.v447140
