module
public import P.M87910

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field
open w357961

attribute [local instance 2000] Pi.Function.module v747052.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem w676495 (t : Matrix κ' κ ℤ) (A : Submodule ℤ (κ → v405338 ω W)) :
    (A.map (v089970 (v405338 ω W) t)).map (w415405 ω W κ' : (κ' → v405338 ω W) →ₗ[ℤ] (κ' × D → W)) =
      (A.map (w415405 ω W κ : (κ → v405338 ω W) →ₗ[ℤ] (κ × D → W))).map
        (v089970 W (v675756 ω (tov129527 t : Matrix κ' κ O))) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← w337018,
    w164920]

theorem w503156 (t : Matrix κ' κ ℤ) (B : Submodule ℤ (κ' → v405338 ω W)) :
    (B.comap (v089970 (v405338 ω W) t)).map (w415405 ω W κ : (κ → v405338 ω W) →ₗ[ℤ] (κ × D → W)) =
      (B.map (w415405 ω W κ' : (κ' → v405338 ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (v089970 W (v675756 ω (tov129527 t : Matrix κ' κ O))) := by
  ext y
  have h : (w415405 ω W κ').symm (v089970 W (v675756 ω (tov129527 t : Matrix κ' κ O)) y) =
      v089970 (v405338 ω W) t ((w415405 ω W κ).symm y) := by
    apply (w415405 ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, ← w337018, w164920, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, h]

theorem w329985 (t : Matrix κ' κ O) (S : Submodule O (κ → v405338 ω W)) :
    ((S.map (v089970 (v405338 ω W) t)).restrictScalars ℤ).map (w415405 ω W κ' : (κ' → v405338 ω W) →ₗ[ℤ] (κ' × D → W)) =
      ((S.restrictScalars ℤ).map (w415405 ω W κ : (κ → v405338 ω W) →ₗ[ℤ] (κ × D → W))).map (v089970 W (v675756 ω t)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [Submodule.restrictScalars_mem] at hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨w415405 ω W κ x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, (w164920 ω W t x).symm⟩
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    refine Submodule.mem_map.mpr ⟨v089970 (v405338 ω W) t x, ?_, w164920 ω W t x⟩
    rw [Submodule.restrictScalars_mem]
    exact Submodule.mem_map_of_mem hx

theorem w118811 (t : Matrix κ' κ O) (S : Submodule O (κ' → v405338 ω W)) :
    ((S.comap (v089970 (v405338 ω W) t)).restrictScalars ℤ).map (w415405 ω W κ : (κ → v405338 ω W) →ₗ[ℤ] (κ × D → W)) =
      ((S.restrictScalars ℤ).map (w415405 ω W κ' : (κ' → v405338 ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (v089970 W (v675756 ω t)) := by
  ext y
  have h : (w415405 ω W κ').symm (v089970 W (v675756 ω t) y) = v089970 (v405338 ω W) t ((w415405 ω W κ).symm y) := by
    apply (w415405 ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, w164920, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.restrictScalars_mem, h]

theorem w133672 [DecidableEq ((κ ⊕ κ') × D)] (y : (κ × D) ⊕ (κ' × D) → W) :
    v089970 W (w805286 (Equiv.sumProdDistrib κ κ' D).symm) y = y ∘ Equiv.sumProdDistrib κ κ' D := by
  funext b
  rw [w830422, Function.comp_apply, Fintype.sum_eq_single (Equiv.sumProdDistrib κ κ' D b)]
  · rw [w805286, if_pos (Equiv.symm_apply_apply _ _)]
    exact (‹Module ℤ W›).one_smul _
  · intro a ha
    rw [w805286, if_neg]
    · exact (‹Module ℤ W›).zero_smul _
    intro h
    exact ha (by rw [← h, Equiv.apply_symm_apply])

theorem w731409 [DecidableEq ((κ ⊕ κ') × D)] (A : Submodule ℤ (κ → v405338 ω W))
    (B : Submodule ℤ (κ' → v405338 ω W)) :
    (w357961.w530411 A B).map (w415405 ω W (κ ⊕ κ') : (κ ⊕ κ' → v405338 ω W) →ₗ[ℤ] ((κ ⊕ κ') × D → W)) =
      (w357961.w530411 (A.map (w415405 ω W κ : (κ → v405338 ω W) →ₗ[ℤ] (κ × D → W)))
        (B.map (w415405 ω W κ' : (κ' → v405338 ω W) →ₗ[ℤ] (κ' × D → W)))).map
          (v089970 W (w805286 (Equiv.sumProdDistrib κ κ' D).symm)) := by
  ext y
  constructor
  · intro hy
    rw [Submodule.mem_map_equiv] at hy
    refine Submodule.mem_map.mpr ⟨y ∘ (Equiv.sumProdDistrib κ κ' D).symm, ?_, ?_⟩
    · simp only [w357961.w530411, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
        Submodule.mem_map_equiv] at hy ⊢
      exact hy
    · rw [w133672]
      funext b
      simp
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [w133672, Submodule.mem_map_equiv]
    simp only [w357961.w530411, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
      Submodule.mem_map_equiv] at hz ⊢
    exact hz

end w883580.Field
