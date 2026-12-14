module
public import P.M86778

@[expose] public section

noncomputable section
namespace w439130.V.v878938.w442329
open Finset w094451

variable (S : System)

theorem w232360 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.v724991 x v) {lead : S.B → S.σ} (hl : S.w892719 lead) (hN : S.w192684 lead x) (k : S.Frame)
    (hI : ∀ t, S.β (k.2.1 t) = S.β (.inl t))
    (hlead : ∀ s, lead (S.β (.inl s)) = s → k.2.1 s = k.1 (S.β (.inl s)))
    (hxb : ∀ s, x (k.1 (S.β (.inl s))) ≠ 0) (hu : ∀ t, S.w794167 lead x k t ≠ 0) :
    v015178 S v k.2.1 =
      (∏ s, x (k.1 (S.β (.inl s)))) * (∏ t, S.w794167 lead x k t) * S.w105166 lead x v k := by
  classical
  set I := k.2.1
  have hlt : ∀ r t, lead (S.β (.inl r)) = r → lead (S.β (.inl t)) = t → S.β (.inl t) = S.β (.inl r) → t = r :=
    fun r t hr ht hb => by rw [← hr, ← ht, hb]
  have hll : ∀ t, lead (S.β (.inl (lead (S.β (.inl t))))) = lead (S.β (.inl t)) := fun t => by rw [hl t]
  have w246029 : ∀ t, I (lead (S.β (.inl t))) = k.1 (S.β (.inl t)) := fun t => by
    rw [hlead _ (hll t), hl t]
  set L : Matrix S.σ S.σ F := Matrix.of fun r s' => if lead (S.β (.inl r)) = r then
    (if S.β (.inl s') = S.β (.inl r) then x (.inl s') else 0) else (if r = s' then 1 else 0) with hL
  set A : Matrix S.σ S.σ F := Matrix.of fun s t => v s (I t) with hA
  set R : Matrix S.σ S.σ F := Matrix.of fun t' t => (if t' = t then 1 else 0) -
    (if lead (S.β (.inl t)) = t then 0 else
      if t' = lead (S.β (.inl t)) then x (I t) / x (k.1 (S.β (.inl t))) else 0) with hR
  have w569935 : ∀ r t, (L * A) r t = if lead (S.β (.inl r)) = r then
      (if S.β (.inl t) = S.β (.inl r) then x (I t) else 0) else v r (I t) := by
    intro r t
    rw [Matrix.mul_apply]
    by_cases hr : lead (S.β (.inl r)) = r
    · simp only [hL, hA, Matrix.of_apply, hr, if_true, ite_mul, zero_mul]
      rw [← Finset.sum_filter, w109393 S h, hI t]
    · simp [hL, hA, hr, ite_mul]
  have w398792 : ∀ r t, (L * A * R) r t = (L * A) r t - (if lead (S.β (.inl t)) = t then 0 else
      (L * A) r (lead (S.β (.inl t))) * (x (I t) / x (k.1 (S.β (.inl t))))) := by
    intro r t
    rw [Matrix.mul_apply]
    by_cases ht : lead (S.β (.inl t)) = t
    · simp [hR, ht]
    · simp [hR, ht, mul_sub, Finset.sum_sub_distrib]
  set p : S.σ → Prop := fun s => lead (S.β (.inl s)) ≠ s
  set e := Equiv.sumCompl p
  have w454687 : L.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.fromBlocks_toBlocks (L.submatrix e e)]
    have h12 : (L.submatrix e e).toBlocks₁₂ = 0 := by
      ext r s'
      have hr : ¬ lead (S.β (.inl r.1)) = r.1 := r.2
      have hrs : r.1 ≠ s'.1 := fun hh => r.2 (hh ▸ (not_not.mp s'.2))
      simp [Matrix.toBlocks₁₂, e, hL, hr, hrs]
    have w206190 : (L.submatrix e e).toBlocks₁₁ = 1 := by
      ext r s'
      have hr : ¬ lead (S.β (.inl r.1)) = r.1 := r.2
      simp [Matrix.toBlocks₁₁, e, hL, hr, Matrix.one_apply, Subtype.ext_iff]
    have w209487 : (L.submatrix e e).toBlocks₂₂ = 1 := by
      ext r s'
      have hr : lead (S.β (.inl r.1)) = r.1 := not_not.mp r.2
      have hs : lead (S.β (.inl s'.1)) = s'.1 := not_not.mp s'.2
      simp only [Matrix.toBlocks₂₂, e, hL, Matrix.of_apply, Matrix.submatrix_apply, Equiv.sumCompl_apply_inr,
        hr, if_true, Matrix.one_apply, Subtype.ext_iff]
      by_cases hrs : r.1 = s'.1
      · have h1 := hN.2 r.1
        rw [hr] at h1
        simp [← hrs, h1]
      · have hb : ¬ S.β (.inl s'.1) = S.β (.inl r.1) := fun hb => hrs (hlt _ _ hr hs hb).symm
        simp [hrs, hb]
    rw [h12, Matrix.det_fromBlocks_zero₁₂, w206190, w209487]
    simp
  have w296507 : R.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.fromBlocks_toBlocks (R.submatrix e e)]
    have h12 : (R.submatrix e e).toBlocks₁₂ = 0 := by
      ext r s'
      have hs : lead (S.β (.inl s'.1)) = s'.1 := not_not.mp s'.2
      have hrs : r.1 ≠ s'.1 := fun hh => r.2 (hh ▸ hs)
      simp [Matrix.toBlocks₁₂, e, hR, hs, hrs]
    have w206190 : (R.submatrix e e).toBlocks₁₁ = 1 := by
      ext r s'
      have hs : ¬ lead (S.β (.inl s'.1)) = s'.1 := s'.2
      have w573582 : r.1 ≠ lead (S.β (.inl s'.1)) := fun hh => r.2 (by rw [hh, hll])
      simp [Matrix.toBlocks₁₁, e, hR, hs, w573582, Matrix.one_apply, Subtype.ext_iff]
    have w209487 : (R.submatrix e e).toBlocks₂₂ = 1 := by
      ext r s'
      have hs : lead (S.β (.inl s'.1)) = s'.1 := not_not.mp s'.2
      simp [Matrix.toBlocks₂₂, e, hR, hs, Matrix.one_apply, Subtype.ext_iff]
    rw [h12, Matrix.det_fromBlocks_zero₁₂, w206190, w209487]
    simp
  set M := (L * A * R).submatrix e e with hM
  have h21 : M.toBlocks₂₁ = 0 := by
    ext r t
    have hr : lead (S.β (.inl r.1)) = r.1 := not_not.mp r.2
    have ht : ¬ lead (S.β (.inl t.1)) = t.1 := t.2
    simp only [hM, Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inr,
      Equiv.sumCompl_apply_inl, w398792, w569935, hr, ht, if_true, if_false, Matrix.zero_apply, hl t.1, w246029]
    split_ifs
    · field_simp [hxb t.1]; ring
    · simp
  have w209487 : M.toBlocks₂₂ = Matrix.diagonal fun r => x (k.1 (S.β (.inl r.1))) := by
    ext r t
    have hr : lead (S.β (.inl r.1)) = r.1 := not_not.mp r.2
    have ht : lead (S.β (.inl t.1)) = t.1 := not_not.mp t.2
    simp only [hM, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inr,
      w398792, w569935, hr, ht, if_true, sub_zero, Matrix.diagonal_apply, Subtype.ext_iff]
    by_cases w098450 : r.1 = t.1
    · have h1 := hlead t.1 ht
      simp [w098450, h1]
    · have hb : ¬ S.β (.inl t.1) = S.β (.inl r.1) := fun hb => w098450 (hlt _ _ hr ht hb).symm
      simp [w098450, Ne.symm w098450, hb]
  have w206190 : ∀ s t : {s // p s}, M.toBlocks₁₁ s t =
      v s.1 (I t.1) - v s.1 (k.1 (S.β (.inl t.1))) * (x (I t.1) / x (k.1 (S.β (.inl t.1)))) := by
    intro s t
    have hs : ¬ lead (S.β (.inl s.1)) = s.1 := s.2
    have ht : ¬ lead (S.β (.inl t.1)) = t.1 := t.2
    simp only [hM, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inl,
      w398792, w569935, hs, ht, if_false, w246029]
  have w513829 : S.w105166 lead x v k =
      (∏ t : {s // p s}, (x (k.1 (S.β (.inl t.1))) * S.w794167 lead x k t)⁻¹) * M.toBlocks₁₁.det := by
    rw [System.w105166, ← Matrix.det_mul_row]
    congr 1
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, w206190]
    have hx := hxb t.1
    have hut := hu t
    field_simp
    ring
  have w152692 : A.det = M.toBlocks₁₁.det * ∏ r : {s // ¬ p s}, x (k.1 (S.β (.inl r.1))) := by
    have e1 : (L * A * R).det = A.det := by rw [Matrix.det_mul, Matrix.det_mul, w454687, w296507]; ring
    have hM' := Matrix.fromBlocks_toBlocks M
    rw [← e1, ← Matrix.det_submatrix_equiv_self e, ← hM]
    conv_lhs => rw [← hM']
    rw [h21, Matrix.det_fromBlocks_zero₂₁, w209487, Matrix.det_diagonal]
  have w728137 : ∏ s, x (k.1 (S.β (.inl s))) = (∏ t : {s // p s}, x (k.1 (S.β (.inl t.1)))) *
      ∏ r : {s // ¬ p s}, x (k.1 (S.β (.inl r.1))) := by
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    rfl
  have w713276 : ∏ t : {s // p s}, (x (k.1 (S.β (.inl t.1))) * S.w794167 lead x k t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ => mul_ne_zero (hxb t.1) (hu t)
  have w342205 : M.toBlocks₁₁.det =
      (∏ t : {s // p s}, (x (k.1 (S.β (.inl t.1))) * S.w794167 lead x k t)) * S.w105166 lead x v k := by
    rw [w513829, ← mul_assoc, ← Finset.prod_mul_distrib]
    simp only [mul_inv_cancel₀ (mul_ne_zero (hxb _) (hu _)), Finset.prod_const_one, one_mul]
  show A.det = _
  rw [w152692, w342205, w728137, Finset.prod_mul_distrib]
  ring

end w439130.V.v878938.w442329
