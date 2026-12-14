module
public import P.M19866

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open MvPolynomial w439130.v587466 TensorProduct v160468

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : w558219 R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  {π : w689945 F B} {𝒟 : w857924 F B T}

private theorem w971817 (hT : w479461 F B T) (w438711 : π.w141924 𝒟) {m : ℕ}
    (hm : F.order ≤ m) (z : T ⊗[B] w208618 B F.coord) :
    z ∈ 𝒟.v124024 m ↔ z ∈ LinearMap.range (w811641 F B T m) := by
  obtain ⟨-, -, -, w003287, w937357, -⟩ := w438711
  change (∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.w667821 c) ↔ _
  simp only [w003287, w937357]
  exact (hT.2.2.2.2 m hm).2 z

private def w125513 (hT : w479461 F B T) (w438711 : π.w141924 𝒟) {m : ℕ}
    (hm : F.order ≤ m) : T ⊗[B] w189907 B F.coord m ≃ₗ[T] 𝒟.v124024 m :=
  (LinearEquiv.ofInjective _ (hT.2.2.2.2 m hm).1).trans
    (LinearEquiv.ofEq _ _ (SetLike.ext fun z => (w971817 hT w438711 hm z).symm))

private theorem w424004 (hT : w479461 F B T) (w438711 : π.w141924 𝒟)
    (β : Fin F.order → F.w069212) :
    ∏ i, (w191057 F B T (β i) : T ⊗[B] w208618 B F.coord) ∈ 𝒟.v124024 F.order := by
  refine (w971817 hT w438711 le_rfl _).2
    ⟨1 ⊗ₜ ⟨w383236 F.coord β, w378628 _ _ _⟩, ?_⟩
  rw [LinearMap.baseChange_tmul]
  simp only [w191057, w270602, Units.coe_map, ← map_prod]
  congr 1
  ext
  simp [w342159, w383236, w475831, Finset.prod_div_distrib]

variable (π 𝒟) in
private def w130975 (E : Fin g → F.w400530) (j : Fin g) :
    𝒟.w382262 →ₗ[T] 𝒟.v124024 (F.order + 2) :=
  LinearMap.codRestrict _ ((↑(π.w401934.map (algebraMap B T)).unit⁻¹ : T) •
    ∑ i, algebraMap B T (π.v010477 E j i) • (LinearMap.proj i ∘ₗ 𝒟.w382262.subtype)) fun ω => by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (ω.2 i (Set.mem_univ i)))

theorem w735508 : w481532 := by
  intro R K _ _ _ g F B T _ _ _ _ _ π 𝒟 hT w438711
  let e := w125513 hT w438711 (Nat.le_add_right F.order 2)
  refine ⟨⟨fun β => ⟨_, w424004 hT w438711 β⟩, fun q =>
    w811071 B T (π.form q.2.2) ∘ₗ e.symm.toLinearMap ∘ₗ w130975 π 𝒟 q.1 q.2.1⟩,
    fun β => rfl, fun E j l ω t ht => ?_⟩
  change w811071 B T (π.form l) (e.symm (w130975 π 𝒟 E j ω)) = _
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  ext
  change _ = w811641 F B T _ t
  simp only [w130975, LinearMap.codRestrict_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
  rw [← ht, smul_smul, IsUnit.val_inv_mul, one_smul]

end w439130.w611278.w141474
