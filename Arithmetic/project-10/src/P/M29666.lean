module
public import P.M84184

@[expose] public section

namespace w439130.w966260.Loc
open Polynomial

theorem w665065 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (c : L) (h : ∀ γ : L ≃ₐ[ℚ] L, γ c = c) : ∃ r : ℚ, algebraMap ℚ L r = c := by
  have hc : c ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) :=
    (IntermediateField.mem_fixedField_iff _ _).mpr fun γ _ => h γ
  rw [← IntermediateField.fixingSubgroup_bot, IsGalois.fixedField_fixingSubgroup] at hc
  exact IntermediateField.mem_bot.mp hc

theorem w864399 : w293232 := by
  intro L _ _ _ ι _ Φ y hy
  classical
  have hinj : Set.InjOn Φ.ρ (Finset.univ : Finset ι) := fun a _ b _ h => Φ.inj h
  obtain ⟨p, w795580, heval⟩ : ∃ p : L[X], p.degree < (Finset.univ : Finset ι).card ∧
      ∀ i, p.eval (Φ.ρ i) = y i := by
    refine ⟨Lagrange.interpolate Finset.univ Φ.ρ y, ?_, fun i => ?_⟩
    · exact Lagrange.degree_interpolate_lt y hinj
    · exact Lagrange.eval_interpolate_at_node y hinj (Finset.mem_univ i)
  have hfix : ∀ γ : L ≃ₐ[ℚ] L, p.map (γ : L →+* L) = p := by
    intro γ
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj
      (degree_map_le.trans_lt w795580) w795580 fun j _ => ?_
    obtain ⟨i, hi⟩ := Φ.w006465 γ.symm j
    have hj : γ (Φ.ρ i) = Φ.ρ j := by rw [← hi]; exact γ.apply_symm_apply _
    calc (p.map (γ : L →+* L)).eval (Φ.ρ j) = (p.map (γ : L →+* L)).eval (γ (Φ.ρ i)) := by rw [hj]
      _ = γ (p.eval (Φ.ρ i)) := by rw [eval_map]; exact eval₂_at_apply (γ : L →+* L) (Φ.ρ i)
      _ = γ (y i) := by rw [heval i]
      _ = y j := hy γ i j hj
      _ = p.eval (Φ.ρ j) := (heval j).symm
  have hl : p ∈ lifts (algebraMap ℚ L) := (lifts_iff_coeff_lifts p).mpr fun k =>
    w665065 _ fun γ => by
      have := congrArg (fun f : L[X] => f.coeff k) (hfix γ)
      simpa [coeff_map] using this
  obtain ⟨a, ha⟩ := (mem_lifts p).mp hl
  have w437290 : a.degree = p.degree := by
    rw [← ha, degree_map_eq_of_injective (algebraMap ℚ L).injective]
  refine ⟨a, ?_, fun i => ?_⟩
  · rw [w437290]; simpa using w795580
  · rw [aeval_def, ← eval_map, ha, heval i]

end w439130.w966260.Loc
