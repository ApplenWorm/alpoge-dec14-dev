import P.M24435
import P.M04683

set_option autoImplicit false
noncomputable section
namespace w399838.K.w891315
open Polynomial

theorem w128281 {K : Type} [Field K] {R : ℕ} {z : K} (h : w123946 R z) : w123946 R z⁻¹ := let ⟨_, a, b, c, e⟩ := h; v308409 a c b e
theorem w174985 {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {R : ℕ} {z : K} (h : w123946 R z) : w123946 R (f z) :=
  h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1, (aeval_algHom_apply f.toIntAlgHom z P).trans ((congrArg f u.2.2.2).trans f.map_zero)⟩
theorem w661304 {K K' : Type} [Field K] [Field K'] (f : K →+* K') {R : ℕ} {z : K} (h : w123946 R (f z)) : w123946 R z :=
  h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1, (map_eq_zero f).1 ((aeval_algHom_apply f.toIntAlgHom z P).symm.trans u.2.2.2)⟩
theorem w085240 : w061500 := fun R z h => by
  have n : ∀ w : ℂ, w123946 R w → ‖w‖ ≤ R + 1 := fun w ⟨_, a, _, c, e⟩ => w225675 a c e
  have d : ∀ q : ℚ, w123946 R q → q.den ≤ R := fun q ⟨_, a, _, c, e⟩ => den a c e
  have i : IsIntegral ℤ (R.factorial * z) := let ⟨_, a, _, c, e⟩ := h; int a c e
  refine ⟨n z h, fun z0 => ?_, w128281 h, fun σ => w174985 σ.toRingHom h, i,
    fun p hp l V v => v509008 v ((hp.coprime_iff_not_dvd.2 (mt hp.dvd_factorial.1 l.not_ge)).symm) i, ?_⟩
  · have := n _ (w128281 h)
    rwa [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 z0)] at this
  rintro q rfl
  have k : w123946 R q := w661304 (Rat.castHom ℂ) h
  refine ⟨d q k, ?_⟩
  obtain rfl | q0 := eq_or_ne q 0
  · simp
  have := d _ (w128281 k)
  rw [Rat.den_inv_of_ne_zero q0] at this
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

end w399838.K.w891315
