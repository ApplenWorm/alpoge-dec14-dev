module
public import P.M04836

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.Field.v155653
open MvPolynomial w439130.V w439130.V.w618655

namespace w206751

theorem w557432 {K F : Type} [Field K] [Field F] (z : v294081 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [v294081.val, h]

theorem w104209 {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (aeval y p) = aeval (f ∘ y) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem w958761 {K F ι : Type} [Field K] [Field F] (z : v294081 K F) (x' : ι → K) (x : ι → F)
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (p : MvPolynomial ι ℤ) :
    aeval x' p ∈ z.A ∧ z.val (aeval x' p) = aeval x p := by
  set y : ι → z.A := fun l => ⟨x' l, (hx l).1⟩
  have hy : aeval x' p = ((aeval y p : z.A) : K) := by
    rw [← z.A.coe_subtype, w104209]
    rfl
  have hφ : z.φ ∘ y = x := by
    funext l
    rw [← (hx l).2, w557432 z (hx l).1]
    rfl
  refine ⟨hy ▸ (aeval y p).2, ?_⟩
  rw [w557432 z (hy ▸ (aeval y p).2)]
  simp only [hy, Subtype.coe_eta, w104209, hφ]

theorem w556165 {K F : Type} [Field K] [Field F] (z : v294081 K F) (c : Prop) [Decidable c] :
    z.val (if c then 1 else 0) = if c then 1 else 0 := by
  split_ifs
  · rw [w557432 z z.A.one_mem]
    exact z.φ.map_one
  · rw [w557432 z z.A.zero_mem]
    exact z.φ.map_zero

end w206751

open w206751 in
theorem w025412 : w566937 := by
  intro hU σ ν K F _ _ _ _ _ _ ρ z x' v' x v hv' w573381 hx hA s l
  have hT : v732650 ρ x (fun s l => z.val (v' s l)) := by
    refine ⟨w573381.1, w573381.2.1, fun s t => ?_, fun s i => ?_⟩
    · simp only [hv'.2.2.1 s t, w556165]
    · have hm : ∀ l, v' s l * aeval x' (pderiv l (ρ i)) ∈ z.A := fun l =>
        z.A.mul_mem (hA s l) (w958761 z x' x hx _).1
      have hsum := hv'.2.2.2 s i
      have h0 : z.val (∑ l, v' s l * aeval x' (pderiv l (ρ i))) = 0 := by
        rw [hsum, w557432 z z.A.zero_mem]
        exact z.φ.map_zero
      rw [← h0, w557432 z (z.A.sum_mem fun l _ => hm l)]
      have hs : (⟨∑ l, v' s l * aeval x' (pderiv l (ρ i)), z.A.sum_mem fun l _ => hm l⟩ : z.A) =
          ∑ l, (⟨v' s l, hA s l⟩ : z.A) * ⟨_, (w958761 z x' x hx (pderiv l (ρ i))).1⟩ := by
        ext
        simp
      rw [hs, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, ← w557432 z (hA s l), ← w557432 z, (w958761 z x' x hx _).2]
  exact (congrFun (congrFun (hU σ ν F ρ x v _ w573381 hT) s) l).symm

end w439130.v262029.w374723.Field.v155653
