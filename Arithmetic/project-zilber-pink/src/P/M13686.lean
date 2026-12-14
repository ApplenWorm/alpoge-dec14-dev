import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M98769
import P.M98714

namespace v648205

namespace w507089

namespace w836705

namespace v502187

open NumberField NumberField.InfinitePlace w413431

variable {M : Type} [Field M] [NumberField M]

private noncomputable def w283393 : Additive (𝓞 M)ˣ ≃+ Additive (w535017 M) :=
  MulEquiv.toAdditive (MonoidHom.ofInjective (f := Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M))
    (Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 M) M)))

private instance w807635 : Module.Finite ℤ (Additive (w535017 M)) :=
  Module.Finite.equiv (w283393 (M := M)).toIntLinearEquiv

private theorem w623956 :
    Module.finrank ℤ (Additive (w535017 M)) = Fintype.card (InfinitePlace M) - 1 := by
  rw [← (w283393 (M := M)).toIntLinearEquiv.finrank_eq, NumberField.Units.finrank_eq]
  rfl

theorem w488828 : Finite (AddCommGroup.torsion (Additive (w535017 M))) := by
  refine Finite.of_injective (β := NumberField.Units.torsion M)
    (fun x => ⟨Additive.toMul ((w283393 (M := M)).symm x.1), ?_⟩) ?_
  · have h0 : IsOfFinAddOrder x.1 := x.2
    have h : IsOfFinAddOrder ((w283393 (M := M)).symm x.1) :=
      (w283393 (M := M)).symm.toAddMonoidHom.isOfFinAddOrder h0
    exact isOfFinAddOrder_ofMul_iff.mp h
  · intro x y hxy
    have h := congrArg (fun z : NumberField.Units.torsion M => Additive.ofMul z.1) hxy
    simp only [ofMul_toMul] at h
    exact Subtype.ext ((w283393 (M := M)).symm.injective h)

private theorem w648492 (W : Type) [Fintype W] [Nonempty W] :
    Module.finrank ℤ (w258399 W) = Fintype.card W - 1 := by
  classical
  let s : (W → ℤ) →ₗ[ℤ] ℤ := (AddMonoidHom.mk' (fun f : W → ℤ => ∑ x, f x) fun f g => by
    simp [Finset.sum_add_distrib]).toIntLinearMap
  have hs : Function.Surjective s := by
    intro n
    obtain ⟨w⟩ := ‹Nonempty W›
    refine ⟨Pi.single w n, ?_⟩
    simp [s]
  have h1 := (LinearMap.ker s).finrank_quotient_add_finrank
  rw [(s.quotKerEquivOfSurjective hs).finrank_eq, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h1
  have hk : (LinearMap.ker s).toAddSubgroup = w258399 W := by
    ext f
    simp [s, w258399]
  have e : w258399 W ≃+ LinearMap.ker s := AddEquiv.addSubgroupCongr hk.symm
  rw [e.toIntLinearEquiv.finrank_eq]
  omega

theorem w224309 (ψ : w258399 (InfinitePlace M) →+ Additive (w535017 M))
    (hψ : ∀ f, IsOfFinAddOrder (ψ f) → f = 0) :
    (ψ.range ⊔ AddCommGroup.torsion (Additive (w535017 M))).FiniteIndex := by
  have hinj : Function.Injective ψ.toIntLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact hψ f (by simp only [AddMonoidHom.coe_toIntLinearMap] at hf; rw [hf]; exact IsOfFinAddOrder.zero)
  let N := LinearMap.range ψ.toIntLinearMap
  have hN : Module.finrank ℤ N = Module.finrank ℤ (Additive (w535017 M)) := by
    rw [← (LinearEquiv.ofInjective _ hinj).finrank_eq, w648492, w623956]
  have hq := N.finrank_quotient_add_finrank
  rw [hN] at hq
  have w190203 : Module.finrank ℤ (Additive (w535017 M) ⧸ N) = 0 := by omega
  have hfin : Finite (Additive (w535017 M) ⧸ N) :=
    Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.mp w190203)
  have hR : N.toAddSubgroup = ψ.range := by
    ext x
    simp [N]
  have w539228 : Finite (Additive (w535017 M) ⧸ N.toAddSubgroup) := hfin
  rw [hR] at w539228
  have : ψ.range.FiniteIndex := (AddSubgroup.finiteIndex_iff_finite_quotient).mpr w539228
  exact AddSubgroup.finiteIndex_of_le le_sup_left

end v502187

end w836705

end w507089

end v648205
