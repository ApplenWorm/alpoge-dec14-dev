import P.M41489
import P.M35066
import P.M40629
set_option autoImplicit false

attribute [local irreducible] w456828.w731930

namespace w858682.w757475
end w858682.w757475
namespace w438756.w757475
open w858682 w858682.w757475
variable [v139598]
open MvPolynomial Height Matrix
open E291425 (w687479)
noncomputable section

theorem w145791 {M : ℕ} (I : Ideal (MvPolynomial (Fin (M + 1)) w687479)) (hI : w955610.Hom I)
    (x : Fin (M + 1) → w687479) (t : w687479) (h : I ≤ w955610.w001567 w687479 x) : I ≤ w955610.w001567 w687479 (t • x) := by
  intro P hP
  have key : ∀ m, aeval (t • x) (homogeneousComponent m P) = 0 := fun m => by
    rw [E291425.w399216 (homogeneousComponent_isHomogeneous m P)]
    have := h (hI P hP m)
    simp only [w955610.w001567, RingHom.mem_ker] at this
    rw [this, mul_zero]
  simp only [w955610.w001567, RingHom.mem_ker]
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun m _ => key m

theorem v032021 {M : ℕ} (r : Fin (M + 1) → v641076) (j : Fin (M + 1)) :
    w438756.M.w856118 (w901613.w168457 r) (fun i => r i / r j) := fun i => w157548 r i j

theorem v164742 {ι : Type} {U V : ℝ} {q : ι → v641076} (h : w438756.M.w856118 U q) (hUV : U ≤ V) : w438756.M.w856118 V q := by
  intro i
  exact (h i).trans hUV

theorem v749107 : w438756.M.v441779 := by
  intro M κ δ D k G w112801 w130028 U w800715 H hH
  have := w112801.le
  have := D.two
  obtain ⟨x, hxP, hxH⟩ := w112801.dense H hH
  obtain ⟨-, e, -, he⟩ := hH
  obtain ⟨c, w860387⟩ := w112801.next (l := 1) (D.v034485 (by omega) hxP)
  have hxU := w800715 x (D.v034485 (by omega) hxP)
  have hyU := w800715 _ w860387
  rw [Matrix.one_mulVec] at hxU hyU
  obtain ⟨hx0, hxI, hxq, -⟩ := hxP
  obtain ⟨hy0, -, w415551, -⟩ := w860387
  choose q hq using hxq
  choose q' hq' using w415551
  have ex : x = algebraMap v641076 w687479 ∘ q := funext hq
  have w445233 : c • w740347.v987712 D.F x = algebraMap v641076 w687479 ∘ q' := funext hq'
  rw [ex, w456828.C.w816299.w466653] at hxU
  rw [w445233, w456828.C.w816299.w466653] at hyU
  obtain ⟨m, hm⟩ : ∃ m, q m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (funext fun i => (hq i).trans (by simp [h i]))
  obtain ⟨m', hm'⟩ : ∃ m, q' m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext fun i => (hq' i).trans (by simp [h i]))
  have hc0 : c ≠ 0 := by rintro rfl; exact hy0 (zero_smul _ _)
  have hm0 : ((q m : v641076) : w687479) ≠ 0 := w993186 hm
  have w960645 : ((q' m' : v641076) : w687479) ≠ 0 := w993186 hm'
  have w846707 : ((q m : v641076) : w687479)⁻¹ ≠ 0 := inv_ne_zero hm0
  have w337609 : (fun i => ((q i / q m : v641076) : w687479)) = ((q m : v641076) : w687479)⁻¹ • x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hq i, w967518, div_eq_inv_mul]
  refine ⟨fun i => ((q i / q m : v641076) : w687479), ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    refine ⟨by rw [w337609]; exact w145791 D.I D.hom x _ hxI, fun i => q i / q m, fun i => q' i / q' m',
      c * (((q m : v641076) : w687479)⁻¹ ^ δ)⁻¹ * ((q' m' : v641076) : w687479)⁻¹,
      v164742 (v032021 q m) hxU, v164742 (v032021 q' m') hyU,
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ w846707))) (inv_ne_zero w960645), rfl, ?_⟩
    funext j
    dsimp only
    have happ : w740347.v987712 D.F (((q m : v641076) : w687479)⁻¹ • x) j =
        ((q m : v641076) : w687479)⁻¹ ^ δ * w740347.v987712 D.F x j := E291425.w399216 (D.w169362 j) _ x
    have w931535 : c * w740347.v987712 D.F x j = ((q' j : v641076) : w687479) := hq' j
    have htd : ((q m : v641076) : w687479)⁻¹ ^ δ ≠ 0 := pow_ne_zero _ w846707
    rw [w337609, Pi.smul_apply, smul_eq_mul, happ, w967518, div_eq_mul_inv, ← w931535]
    rw [show c * (((q m : v641076) : w687479)⁻¹ ^ δ)⁻¹ * ((q' m' : v641076) : w687479)⁻¹ *
        (((q m : v641076) : w687479)⁻¹ ^ δ * w740347.v987712 D.F x j) = c * w740347.v987712 D.F x j * ((q' m' : v641076) : w687479)⁻¹ *
        ((((q m : v641076) : w687479)⁻¹ ^ δ) * (((q m : v641076) : w687479)⁻¹ ^ δ)⁻¹) by ring,
      mul_inv_cancel₀ htd, mul_one]
  · rw [w337609, w901613.v565175 he]
    exact mul_ne_zero (pow_ne_zero _ w846707) hxH

end
end w438756.w757475

