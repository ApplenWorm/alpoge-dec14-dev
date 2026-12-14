module
public import P.M62837
public import P.M93467
public import P.M13905

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w670120
open w569962
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

theorem w229920 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (hc : Fintype.card κ = Fintype.card κ') (w141995 : Matrix κ' κ (𝓞 L))
    (hinj : Function.Injective (v675756 h.ω w141995).mulVec) {U : h.W.M.Sub Unit} (hU : h.W.v968609 U) :
    h.w445346 ((v747052.Sub.pow κ U).map (toF w141995)) = h.w445346 (v747052.Sub.pow κ U) := by
  classical
  have hO : Function.Injective w141995.mulVec := by
    have key : ∀ (x : κ × h.D → ℤ) (p : κ' × h.D),
        (v675756 h.ω w141995).mulVec x p = h.ω.repr (w141995.mulVec (fun i => ∑ c, x (i, c) • h.ω c) p.1) p.2 := by
      intro x p
      simp only [Matrix.mulVec, dotProduct, v675756, Fintype.sum_prod_type]
      rw [map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have hsum : ∀ y : κ → 𝓞 L, (fun i => ∑ c, (fun q : κ × h.D => h.ω.repr (y q.1) q.2) (i, c) • h.ω c) = y := by
      intro y
      funext i
      exact h.ω.sum_repr (y i)
    intro y z hyz
    have w573381 : (v675756 h.ω w141995).mulVec (fun q : κ × h.D => h.ω.repr (y q.1) q.2) =
        (v675756 h.ω w141995).mulVec (fun q : κ × h.D => h.ω.repr (z q.1) q.2) := by
      funext p
      rw [key, key, hsum, hsum, hyz]
    have hv' := hinj w573381
    funext i
    refine h.ω.repr.injective (Finsupp.ext fun c => ?_)
    exact congrFun hv' (i, c)
  let e : κ ≃ κ' := Fintype.equivOfCardEq hc
  let G' : Matrix κ' κ' (𝓞 L) := w141995.submatrix id e.symm
  have hG' : Function.Injective G'.mulVec := by
    intro y z hyz
    have h1 : ∀ w : κ' → 𝓞 L, G'.mulVec w = w141995.mulVec (fun i => w (e i)) := by
      intro w
      funext p
      simp only [G', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      exact (Fintype.sum_equiv e.symm _ _ fun j => by simp)
    rw [h1, h1] at hyz
    have := hO hyz
    funext j
    simpa using congrFun this (e.symm j)
  have w557112 : G'.det ≠ 0 := by
    intro h0
    obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact w961853 (hG' (by rw [w573381, Matrix.mulVec_zero]))
  have w821403 : (toF (𝔽 := L) G').det ≠ 0 := by
    have hm := (algebraMap (𝓞 L) L).map_det G'
    rw [show toF (𝔽 := L) G' = (algebraMap (𝓞 L) L).mapMatrix G' from rfl, ← hm]
    exact fun h0 => w557112 (FaithfulSMul.algebraMap_injective (𝓞 L) L (by rw [h0, map_zero]))
  have hunit : IsUnit (toF (𝔽 := L) G').det := isUnit_iff_ne_zero.2 w821403
  have w266882 : toF (𝔽 := L) w141995 = (toF (𝔽 := L) G').submatrix id e := by
    ext p i
    simp [G', toF]
  have hright : toF (𝔽 := L) w141995 * ((toF (𝔽 := L) G')⁻¹).submatrix e id = 1 := by
    rw [w266882, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hunit, Matrix.submatrix_id_id]
  have w102701 : (v747052.Sub.pow κ U).map (toF w141995) = v747052.Sub.pow κ' U := v747052.Sub.v836588 hright U
  rw [w102701, ← w904492.w151658.w389757, ← w904492.w151658.w389757,
    h.toExt.w488049 _ fun _ => hU, h.toExt.w488049 _ fun _ => hU]
  simp [Finset.sum_const, Finset.card_univ, hc]

end w670120
end w883580.Field
