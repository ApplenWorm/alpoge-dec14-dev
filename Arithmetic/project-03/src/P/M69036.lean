module
public import P.M06901

public section

namespace w439130.w611278.w141474

open DirectSum

variable {A K : Type} [CommRing A] [Field K]

private def w377745 (i : A →+* K) (σ : K →+* K) (d : ℤ) : Submodule ℤ A :=
  (AddMonoidHom.eqLocus (σ.toAddMonoidHom.comp i.toAddMonoidHom)
    ((AddMonoidHom.mulLeft ((2 : K) ^ d)).comp i.toAddMonoidHom)).toIntSubmodule

private theorem w552935 {i : A →+* K} {σ : K →+* K} {d : ℤ} {v : A} :
    v ∈ w377745 i σ d ↔ σ (i v) = 2 ^ d * i v := Iff.rfl

private theorem w772996 [CharZero K] (i : A →+* K) (σ : K →+* K) :
    SetLike.GradedMonoid (w377745 i σ) where
  one_mem := by simp [w552935]
  mul_mem := by
    intro d e a b ha hb
    rw [w552935] at ha hb ⊢
    rw [map_mul, map_mul, ha, hb, zpow_add₀ two_ne_zero]
    ring

private theorem w175744 [CharZero K] {i : A →+* K} (hi : Function.Injective i)
    (σ : K →+* K) : iSupIndep (w377745 i σ) := by
  let E : ℤ → Submodule ℚ K := fun d ↦
    Module.End.eigenspace σ.toRatAlgHom.toLinearMap ((2 : ℚ) ^ d)
  have hE : iSupIndep E := (Module.End.eigenspaces_iSupIndep _).comp
    (zpow_right_injective₀ two_pos (by norm_num))
  have hmem : ∀ d, ∀ v ∈ w377745 i σ d, i v ∈ E d := fun d v w573381 ↦ by
    simp [E, w552935.1 w573381, Rat.smul_def]
  intro d
  rw [Submodule.disjoint_def]
  intro v w573381 hv'
  have hsup : ⨆ e, ⨆ (_ : e ≠ d), w377745 i σ e ≤
      ((⨆ e, ⨆ (_ : e ≠ d), E e).restrictScalars ℤ).comap i.toIntAlgHom.toLinearMap :=
    iSup₂_le fun e he w hw ↦ le_iSup₂ (f := fun e (_ : e ≠ d) ↦ E e) e he (hmem e w hw)
  exact hi ((Submodule.disjoint_def.1 (hE d) _ (hmem d v w573381) (hsup hv')).trans (map_zero i).symm)

theorem w601260 : v001272 := by
  intro A K _ _ _ i σ hi hA V _ ξ τ
  have htop : iSup (w377745 i σ) = ⊤ := by
    rw [eq_top_iff, ← Submodule.toAddSubgroup_le, Submodule.top_toAddSubgroup, ← hA]
    exact (AddSubgroup.closure_le _).2 <|
      Set.iUnion_subset fun d w hw ↦ Submodule.mem_iSup_of_mem d hw
  let := w772996 i σ
  let := (isInternal_submodule_of_iSupIndep_of_iSup_eq_top (w175744 hi σ)
    htop).chooseDecomposition
  let : GradedRing (w377745 i σ) := {}
  let f : ∀ d, w377745 i σ d →+ V := fun d ↦
    (AddMonoidHom.mulLeft ((τ ^ d : Vˣ) : V)).comp
      (ξ.toAddMonoidHom.comp (w377745 i σ d).subtype.toAddMonoidHom)
  have w313712 : f 0 (GradedMonoid.GOne.one (A := fun n ↦ w377745 i σ n)) = 1 := by
    simp [f]
  have hmul : ∀ {d e : ℤ} (a : w377745 i σ d) (b : w377745 i σ e),
      f (d + e) (GradedMonoid.GMul.mul (A := fun n ↦ w377745 i σ n) a b) = f d a * f e b := by
    intro d e a b
    simp [f, zpow_add]
    ring
  refine ⟨(toSemiring f w313712 hmul).comp (decomposeRingEquiv (w377745 i σ)).toRingHom,
    fun d v w573381 ↦ ?_⟩
  change toSemiring f w313712 hmul (decompose (w377745 i σ) v) = _
  rw [decompose_of_mem _ (w552935.2 w573381), toSemiring_of]
  rfl

end w439130.w611278.w141474
