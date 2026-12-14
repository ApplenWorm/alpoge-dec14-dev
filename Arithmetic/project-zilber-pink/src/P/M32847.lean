module
public import P.M25131
public import P.M44989

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field.w696189.w098341.w486722.w431407
open w357961

namespace w958970

def w376197 (κ D J : Type) : (κ × D) × J ≃ (κ × J) × D where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

section w406757
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L)

theorem w305285 {κ ι : Type} (f : κ → ι) : v675756 b (w996693 L f) = w996693 ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [v675756, w996693, hi, hc]

theorem w067265 (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : w223589 R e = w996693 R e.symm := by
  ext k i
  unfold w223589 w996693
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end w406757

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w310427 {ι κ J : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (s : Finset J)
    (X : J → h.A.M.Sub κ) : (s.inf X).v663963 t = s.inf fun j => (X j).v663963 t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.inf_insert, Finset.inf_insert, v747052.Sub.v584414, ih]

theorem w273992 {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ) :
    h.e (κ × J) (v747052.Sub.v361912 A) = v746865.v639631 (w376197 κ h.D J) (v747052.Sub.v361912 fun j => h.e κ (A j)) := by
  have w082701 : w996693 ℚ ⇑(w376197 κ h.D J).symm * w996693 ℚ ⇑(w376197 κ h.D J) = 1 := by
    rw [w970506, show (⇑(w376197 κ h.D J) ∘ ⇑(w376197 κ h.D J).symm) = id from
      funext (w376197 κ h.D J).apply_symm_apply, w382120]
  have hst : w996693 ℚ ⇑(w376197 κ h.D J) * w996693 ℚ ⇑(w376197 κ h.D J).symm = 1 := by
    rw [w970506, show (⇑(w376197 κ h.D J).symm ∘ ⇑(w376197 κ h.D J)) = id from
      funext (w376197 κ h.D J).symm_apply_apply, w382120]
  show _ = v747052.Sub.map (w223589 ℚ (w376197 κ h.D J)) (v747052.Sub.v361912 fun j => h.e κ (A j))
  rw [v747052.Sub.v288430 A, map_finset_inf, w067265, v747052.Sub.w922803 w082701 hst,
    v747052.Sub.v288430 (fun j => h.e κ (A j)), w310427]
  refine Finset.inf_congr rfl fun j _ => ?_
  show h.e (κ × J) ((A j).v663963 (w996693 L fun i => (i, j))) = _
  rw [h.w578560, w305285, v747052.Sub.v915491, w970506]
  rfl

end w958970

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w929122 {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.v968609 (A j)) : h.W.v968609 (v747052.Sub.v361912 A) :=
  v747052.v968609.v361912 hA

theorem w718780 {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.v968609 (A j)) : h.w445346 (v747052.Sub.v361912 A) = ∑ j, h.w445346 (A j) := by
  have hw : ∀ j, h.A.v968609 (h.e κ (A j)) := fun j => h.w918207 (A j) (hA j)
  unfold Ext.w445346
  rw [w958970.w273992 h.toExt A, h.deg.reindex _ _ (v747052.v968609.v361912 hw), h.deg.w195057 hw, Finset.sum_div]

end w883580.Field.w696189.w098341.w486722.w431407
