import P.M67839
import P.M34037

set_option autoImplicit false
namespace w581521.w355979.w669762
open Matrix

open Cardinal in
theorem v939934 (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* PadicAlgCl p) := by
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_eq mk_complex.symm)
    (Cardinal.eq.1 (mk_complex.trans (le_antisymm ?_ ?_)))
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (mk_le_of_injective (algebraMap ℚ_[p] _).injective)
  · refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le ?_ aleph0_le_continuum)
    exact mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))
theorem v602423 : w303248 := fun ℓ _ => (v939934 ℓ).elim fun e => ⟨e.symm.toRingHom.comp (algebraMap _ _), fun z =>
  (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[ℓ]) (e z)).imp fun p h => ⟨h.1, by
    rw [← e.symm_apply_apply z]
    exact (p.hom_eval₂ _ e.symm.toRingHom _).symm.trans ((congrArg e.symm h.2).trans (map_zero _))⟩⟩

theorem v588094 : w664723 := fun ℓ _ j n H h k W st => by
  obtain ⟨W', c, s⟩ := k (Submodule.span ℂ ((j ∘ ·) '' W)) (by rintro _ ⟨g, m, rfl⟩; exact w110705 j (st g m.1))
  obtain ⟨q, w087246, w105579, w358612⟩ := v467982 j c
  have z : ∀ (g : H) a b, ‖g.1 a b‖ ≤ 1 := fun g a b => ((h _ g.2).1 a b).trans_eq (by simp)
  refine v463997 (fun g m => (h g m).2) st w087246 w105579 (fun g a b => PadicInt.toZModPow 2 (⟨_, z g a b⟩ : ℤ_[ℓ])) fun g g' e => ?_
  obtain ⟨w, m, i⟩ := (h _ g'.2).2
  rw [inv_eq_left_inv i]
  have t := H.mul_mem g.2 m
  refine w358612 _ (st _ t) (s _ ⟨_, ⟨t, ?_⟩, rfl⟩)
  rw [← mul_eq_one_comm.1 i, ← sub_mul]
  refine w385141.mul (a := 2) (fun a b => ?_) (h w m).1
  exact (PadicInt.norm_le_pow_iff_mem_span_pow (⟨_, z g a b⟩ - ⟨_, z g' a b⟩) 2).2
    ((PadicInt.ker_toZModPow 2).le ((RingHom.sub_mem_ker_iff _).2 (congrFun₂ e a b)))

end w581521.w355979.w669762
