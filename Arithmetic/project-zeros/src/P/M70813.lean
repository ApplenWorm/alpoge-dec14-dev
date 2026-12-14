module

public import P.M18644
public import P.M05742
public import P.M79874

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w932346 (S : w911996 D) {n r : ℕ} {a : w228079 r} (ha : w192414 n a) (hf : w518834 p a) {s s' : ℤ}
    (hu : IsUnit (((s - s' : ℤ)) : ZMod (p ^ n))) {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) :
    ∃ T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), (∀ i j, i < j → T i j = 0) ∧
      (∀ i, IsUnit (T i i)) ∧
      w085783 S n a Z s = w883580.Cone.v896483 S n (a ∘ Fin.rev) fun ω => T.mulVec (w786356 (s' : ZMod (p ^ n)) (Z ω)) := by
  have hu' : IsUnit ((s' : ZMod (p ^ n)) - (s : ZMod (p ^ n))) := by
    have e : (s' : ZMod (p ^ n)) - (s : ZMod (p ^ n)) = -(((s - s' : ℤ)) : ZMod (p ^ n)) := by
      push_cast; ring
    rw [e]
    exact hu.neg
  obtain ⟨C, T₁, T₂, hC, h1, h2, hT₁, w292444, hT₂, w616197⟩ :=
    w047857.w040101 r (s' : ZMod (p ^ n)) (s : ZMod (p ^ n)) hu'
  have hx : w369767 fun ω => C *ᵥ Z ω := w137077.w714461 w512847 hC
  have w557112 : IsUnit T₂.det := w137077.w843911 hT₂ w616197
  haveI : Invertible T₂ := Matrix.invertibleOfIsUnitDet T₂ w557112
  have w133930 : (T₂⁻¹).BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hT₂
  have hinv : T₂⁻¹ * T₂ = 1 := Matrix.nonsing_inv_mul T₂ w557112
  have hdiag : ∀ j, IsUnit (T₂⁻¹ j j) := by
    intro j
    have e : (T₂⁻¹ * T₂) j j = 1 := by rw [hinv, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at e
    · exact isUnit_iff_exists_inv.2 ⟨_, e⟩
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [w133930 h, zero_mul]
      · rw [hT₂ h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  refine ⟨(T₂⁻¹).submatrix Fin.rev Fin.rev, fun i j hij => w133930 (Fin.rev_lt_rev.2 hij), fun i => hdiag _, ?_⟩
  have e1 : w085783 S n a Z s = w883580.Cone.v896483 S n a fun ω => C *ᵥ Z ω := by
    have e : (fun ω => w786356 (s : ZMod (p ^ n)) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [w786356, h1, Matrix.mulVec_mulVec]
    unfold w085783
    rw [e]
    exact w734561 S ha hf hT₁ w292444 hx
  rw [e1, w137077.w380045 S ha hx]
  congr 1
  funext ω i
  have hy : ∀ k, w786356 (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) = (T₂ *ᵥ (C *ᵥ Z ω)) k := by
    intro k
    have e : w786356 (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) =
        ((w846005 r (s' : ZMod (p ^ n))).submatrix Fin.rev id *ᵥ Z ω) k := rfl
    rw [e, h2, Matrix.mulVec_mulVec]
  calc ((C *ᵥ Z ω) ∘ Fin.rev) i = ((T₂⁻¹ * T₂) *ᵥ (C *ᵥ Z ω)) (Fin.rev i) := by
        rw [hinv, Matrix.one_mulVec]
        rfl
    _ = ∑ k, T₂⁻¹ (Fin.rev i) k * (T₂ *ᵥ (C *ᵥ Z ω)) k := by
        rw [← Matrix.mulVec_mulVec]
        rfl
    _ = ∑ k, T₂⁻¹ (Fin.rev i) k * w786356 (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) := by
        simp only [hy]
    _ = ∑ j, T₂⁻¹ (Fin.rev i) (Fin.rev j) * w786356 (s' : ZMod (p ^ n)) (Z ω) j := by
        rw [← Equiv.sum_comp Fin.revPerm]
        simp only [Fin.revPerm_apply, Fin.rev_rev]
    _ = ((T₂⁻¹).submatrix Fin.rev Fin.rev *ᵥ w786356 (s' : ZMod (p ^ n)) (Z ω)) i := rfl

end w920300.v493898
