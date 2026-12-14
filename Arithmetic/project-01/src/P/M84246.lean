import P.M20782
import P.M81334

set_option autoImplicit false
namespace w675311
open MvPolynomial IsLocalRing

theorem w805755 : w566127 → w296071 := by
  intro w537204 s N c d L _ O F g m hg ⟨F₀, e, r, I, u⟩
  subst e
  obtain ⟨g₀, e⟩ := w455145.lift O g hg
  have w582664 := w537204.w547636
  have m₀ : w294144 d F₀ := (support_map_of_injective F₀ O.subtype_injective).ge.trans m
  refine ⟨w547636 g₀.val F₀, by rw [((w582664 s N O F₀).2.2.2.2.2.1 L _).1, e], (w537204.smooth N c O _ _ _ _ g₀ ?_).1 r, ?_⟩
  · rw [← (w537204.move N O ⊥ g₀).2.2.2.2.1]
    exact (Submodule.span_span_of_tower O _ _).symm.trans ((congrArg (fun V : Submodule O (v288669 N O) => Submodule.span (v288669 N O) (V : Set (v288669 N O)))
      (((w537204.w553143 s N d).2 O F₀ m₀).2.1 g₀)).trans (Submodule.span_span_of_tower O _ _))
  have dt : ∀ I (H : w572068 s N O), (w141780 I (map (residue O) H)).det ≠ 0 ↔ IsUnit (w141780 I H).det := fun I H => by
    rw [((w582664 s N O H).2.2.2.2.2.1 _ _).2.2.1, ← RingHom.mapMatrix_apply, ← RingHom.map_det, residue_ne_zero_iff_isUnit]
  have e' : map (residue O) (w547636 g₀.val F₀) = w547636 (Matrix.GeneralLinearGroup.map (residue O) g₀).val (map (residue O) F₀) :=
    ((w582664 s N O F₀).2.2.2.2.2.1 _ _).1 _
  simp only [← dt] at u ⊢
  rw [e']
  generalize Matrix.GeneralLinearGroup.map (residue O) g₀ = h
  generalize map (residue O) F₀ = H at u
  have z0 : ∀ α, (0 : w572068 s N (ResidueField O)).coeff α = 0 := fun _ => by simp
  refine w455145.v015178 (fun α r => w141780 (fun _ => α) (w547636 h.val H) r r) fun y hy => _root_.funext fun q => ?_
  have a : w393319 (Matrix.of fun i j => y (i, j)) (w547636 h.val H) = 0 := MvPolynomial.ext _ _ fun α =>
    (((w582664 s N _ (w547636 h.val H)).2.2.2.2.2.2.1 _ (fun _ => α) q).trans (hy α)).trans (z0 α).symm
  have b := congrArg (w547636 (h⁻¹).val) a
  rw [(w582664 s N _ H).2.2.2.2.2.2.2.1, (w582664 s N _ _).2.1, h.mul_inv, (w582664 s N _ _).1, show w547636 (h⁻¹).val (0 : w572068 s N (ResidueField O)) = 0 from map_zero _] at b
  have t := Matrix.eq_zero_of_mulVec_eq_zero u (v := fun r => (h.val * (Matrix.of fun i j => y (i, j)) * (h⁻¹).val) r.1 r.2)
    (_root_.funext fun p => ((w582664 s N _ H).2.2.2.2.2.2.1 _ I p).symm.trans (by rw [b]; exact z0 _))
  have t' : h.val * (Matrix.of fun i j => y (i, j)) * (h⁻¹).val = 0 := Matrix.ext fun i j => congrFun t (i, j)
  rw [Units.mul_left_eq_zero, Units.mul_right_eq_zero] at t'
  exact congrFun (congrFun t' q.1) q.2

end w675311
