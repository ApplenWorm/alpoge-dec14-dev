import P.M05931
import P.M92739

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

theorem w743845 : w753449 := by
  intro _ hR F K _ _ _ _ g D W hW
  obtain ⟨-, hρ, w107972, -⟩ := hR F K g D
  obtain ⟨ι, _, u, hu, w527015⟩ := D.w940981 W
  obtain ⟨τ, hτ, hc⟩ := D.w280025
  have := w857624 fun a => (D.mem a).1
  have hO (a : D.O) : algebraMap F K a ∈ D.V := (D.w509576 a).2 a.2
  let M : Submodule D.O K :=
    { carrier := {f | f ∈ W ∧ f ∈ D.V}
      add_mem' := fun h h' => ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
      zero_mem' := ⟨zero_mem _, zero_mem _⟩
      smul_mem' := fun a f h => ⟨W.smul_mem a.1 h.1, by
        rw [Subring.smul_def, Algebra.smul_def]; exact mul_mem (hO a) h.2⟩ }
  have hM : M ≤ Submodule.span D.O (Set.range fun i => (u i).1) := fun f h =>
    w815468 hρ D.w438523 hu (fun a => (D.w509576 a).1) (w527015 h.1) h.2
  have := Module.Finite.span_of_finite D.O (Set.finite_range fun i => (u i).1)
  have : Module.Finite D.O M := .of_injective _ (Submodule.inclusion_injective hM)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := D.O) (M := M)
  let e (f : M) : D.V := ⟨f.1, f.2.2⟩
  have hb (f : M) : f.1 = ∑ i, (b.repr f i).1 • (b i).1 :=
    (congrArg M.subtype (b.sum_repr f)).symm.trans (map_sum M.subtype _ _)
  have hsum (f : M) : D.ρ (e f) = ∑ i, τ (b.repr f i) • D.ρ (e (b i)) := by
    have : e f = ∑ i, ⟨_, hO (b.repr f i)⟩ * e (b i) := Subtype.ext <| by
      simpa [e, Algebra.smul_def] using hb f
    simp only [this, map_sum, map_mul, hc _ ⟨_, hO _⟩ rfl, Algebra.smul_def]
  have hsum' (d : Fin n → D.O) : D.ρ (e (b.equivFun.symm d)) = ∑ i, τ (d i) • D.ρ (e (b i)) := by
    simp only [hsum (b.equivFun.symm d), ← b.equivFun_apply, LinearEquiv.apply_symm_apply]
  have w269974 : ∀ f ∈ W, ∃ a : F, ∃ f' : M, f = a • f'.1 ∧
      D.V.valuation f = D.V.valuation (algebraMap F K a) := fun f hf => by
    obtain ⟨a, ha⟩ := w107972 f
    refine ⟨a, ⟨a⁻¹ • f, W.smul_mem _ hf, (D.V.valuation_le_one_iff _).1 ?_⟩, ?_, ha⟩
    · rw [Algebra.smul_def, map_mul, map_inv₀, map_inv₀, ha]
      exact inv_mul_le_one_of_le₀ le_rfl zero_le
    · obtain rfl | h := eq_or_ne a 0
      · simpa using ha
      · exact (smul_inv_smul₀ h f).symm
  have hind : LinearIndependent D.κ fun i => D.ρ (e (b i)) := Fintype.linearIndependent_iff.2 fun c h i => by
    choose d hd using fun i => hτ (c i)
    have hf : D.ρ (e (b.equivFun.symm d)) = 0 := by simpa only [hsum', hd] using h
    obtain ⟨a, f, w741467, ha⟩ := w269974 _ (b.equivFun.symm d).2.1
    have hlt := ha ▸ (hρ _).1 hf
    let a' : D.O := ⟨a, (D.w509576 a).1 ((D.V.valuation_le_one_iff _).1 hlt.le)⟩
    have h0 : τ a' = 0 := by simpa [hc a' ⟨_, hO a'⟩ rfl] using (hρ ⟨_, hO a'⟩).2 hlt
    have : d = b.equivFun (a' • f) := b.equivFun.symm_apply_eq.1 (Subtype.ext w741467)
    simp [← hd, this, h0]
  refine ⟨Submodule.span D.κ (Set.range fun i => D.ρ (e (b i))), ?_, ?_⟩
  · ext y
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun ⟨c, h⟩ => ?_, fun ⟨f, hf, h⟩ => ⟨_, (hsum ⟨f.1, hf, f.2⟩).symm.trans h⟩⟩
    choose d hd using fun i => hτ (c i)
    exact ⟨e (b.equivFun.symm d), (b.equivFun.symm d).2.1, by simpa only [hsum', hd] using h⟩
  · have hs : Submodule.span F (Set.range fun i => (e (b i)).1) = W := by
      refine le_antisymm (Submodule.span_le.2 <| Set.range_subset_iff.2 fun i => (b i).2.1) fun f hf => ?_
      obtain ⟨a, f, rfl, -⟩ := w269974 f hf
      exact Submodule.smul_mem _ _ ((Submodule.mem_span_range_iff_exists_fun F).2 ⟨_, (hb f).symm⟩)
    rw [← hs, finrank_span_eq_card hind, finrank_span_eq_card (w196459 hρ D.w438523 hind)]

end w439130.w705092.Field
