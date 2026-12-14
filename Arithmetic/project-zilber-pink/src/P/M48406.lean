import P.M36181
import P.M28664

set_option autoImplicit false
namespace w837530.w472589
open Matrix w581521 w581521.L w581521.Lie w581521.LT w581521.LT.A

theorem w687591 : H.w387654 := fun D U y h => by
  obtain ⟨m, L', φ, ψ, hm, -, mU, w997924, w693812, w587725, -⟩ := w951927 (E := ⊥) (w181186 (w880243 h).2.1)
  have inj : Function.Injective (w977481 φ).mulVec := Function.LeftInverse.injective w997924
  have q : w343542 (φ.map (Int.cast : ℤ → ℚ)) = w041377 φ := Matrix.ext fun _ _ => Rat.cast_intCast _
  have ir : Function.Injective (w041377 φ).mulVec := fun x y e => w369817 (inj ((w169012 φ x).symm.trans ((congrArg v337716 e).trans (w169012 φ y))))
  have hr : ∀ x, w041377 φ * ad L' ℝ x = ad D.L ℝ (w041377 φ *ᵥ x) * w041377 φ := fun x => ext_iff_mulVec.2 fun y => w369817 (by
    simp only [← mulVec_mulVec, w442634, w169012, hm])
  have w484899 : ∀ x, x ∈ w398963 (D.w107538 U) ↔ ∃ u, w041377 φ *ᵥ u = x := fun x => ⟨fun a => (v029958 ((w587725 w391106 _).trans (congrArg ψ (w434389 x)))).imp fun y e =>
    w369817 (by rw [w169012, e, w693812 _ (w021289.2 a)]), fun ⟨y, e⟩ => w021289.1 (by rw [← e, w169012]; exact mU _)⟩
  have l := w156905.2 (w910817 h)
  obtain ⟨b, i, j⟩ := w869062 h h.2.2
  obtain ⟨J', rfl⟩ := (w484899 b).1 i
  obtain ⟨p, e⟩ := w759318 (J' := J') h.1 ir hr (ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, w605519, w796401.1 (w442435.le j).2 _ (l ((w484899 _).2 ⟨v, rfl⟩)), neg_zero, zero_mulVec])
    (fun x a => ir ((w179104 h ((w484899 _).2 ⟨x, rfl⟩) fun w c => by
      obtain ⟨w, rfl⟩ := (w484899 w).1 c
      rw [mulVec_mulVec, ← hr, a, Matrix.mul_zero, zero_mulVec]).trans (mulVec_zero _).symm)) w484899 l h.2.2 w341699
  have t : w398963 (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) = w398963 (D.w107538 U) := by
    rw [← Submodule.map_top, w211200, q]
    exact Submodule.ext fun x => ⟨fun ⟨u, _, e⟩ => (w484899 x).2 ⟨u, e⟩, fun a => ((w484899 x).1 a).imp fun u e => ⟨w889875, e⟩⟩
  refine ⟨⟨m, L', J', p⟩, φ.map Int.cast, (LinearMap.finrank_range_of_inj (f := (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) fun x y e => w865829 (inj
    ((w728465 φ x).symm.trans ((congrArg v083616 e).trans (w728465 φ y))))).trans (Module.finrank_fin_fun ℚ), fun x => ext_iff_mulVec.2 fun y =>
      w865829 (by simp only [← mulVec_mulVec, w721392, w728465 φ, hm]), le_antisymm (w156905.1 t.le) (w156905.1 t.ge), ?_, ?_⟩ <;> rw [q]
  exacts [j, e]
end w837530.w472589
