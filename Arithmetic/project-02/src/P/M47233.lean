import P.M14858

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w383695 : w815234 := by
  intro hE L V V' _ _ _ _ _ e ζ T T' W f h hf
  have := h.fin
  have w057762 : ∀ U ≤ W, finrank L U = finrank L ↥(U ⊓ LinearMap.ker f) + finrank L (U.map f) := fun U hU => by
    have := Submodule.finiteDimensional_of_le hU
    rw [← (f.domRestrict U).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, add_comm]
  have w857491 : ∀ (k : ℕ), ∀ v ∈ W, (T' ^ k) (f v) = f ((T ^ k) v) := fun k => by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      exact fun v w573381 => by rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ← hf v w573381, ih _ (h.map v w573381)]
  have r1 : w710721 e ζ T (W ⊓ LinearMap.ker f) := ⟨h.pos, h.prim, inferInstance, fun v w573381 => ⟨h.map v w573381.1,
    (hf v w573381.1).trans ((congrArg T' w573381.2).trans (map_zero _))⟩, fun v w573381 => h.pow v w573381.1⟩
  have r2 : w710721 e ζ T' (W.map f) := ⟨h.pos, h.prim, inferInstance,
    by rintro _ ⟨v, w573381, rfl⟩; exact ⟨_, h.map v w573381, hf v w573381⟩, by rintro _ ⟨v, w573381, rfl⟩; rw [w857491 e v w573381, h.pow v w573381]⟩
  have eq := (sum_eq_sum_iff_of_le (s := range e) (f := v490912 ζ T W)
    (g := fun j => v490912 ζ T (W ⊓ LinearMap.ker f) j + v490912 ζ T' (W.map f) j) fun j _ => by
      rw [v490912, w057762 _ inf_le_left, inf_right_comm]
      refine Nat.add_le_add_left (Submodule.finrank_mono ?_) _
      rintro _ ⟨v, w573381, rfl⟩
      exact ⟨⟨v, w573381.1, rfl⟩, End.mem_eigenspace_iff.2 (by rw [← hf v w573381.1, End.mem_eigenspace_iff.1 w573381.2, map_smul])⟩).1
    (by rw [sum_add_distrib, (hE L V e ζ T _ h).1, (hE L V e ζ T _ r1).1, (hE L V' e ζ T' _ r2).1, w057762 W le_rfl])
  refine ⟨r1, r2, fun j => ?_⟩
  have := eq _ (mem_range.2 (Nat.mod_lt j h.pos))
  unfold v490912 at this ⊢
  rwa [pow_eq_pow_mod j h.prim.pow_eq_one]

end w439130.w902588.w526801
