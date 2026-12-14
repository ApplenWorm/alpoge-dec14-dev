import Mathlib
set_option autoImplicit false

noncomputable section
namespace w249175.P.w078161
open CategoryTheory AlgebraicGeometry Matrix Filter Topology
open scoped ComplexOrder

section
variable {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y)

theorem v674953 (U : Y.Opens) : ⊤ ≤ P ⁻¹ᵁ U ↔ P (IsLocalRing.closedPoint R) ∈ U :=
  ⟨fun h => h trivial, fun h x _ => by
    obtain rfl : x = IsLocalRing.closedPoint R := Subsingleton.elim (α := PrimeSpectrum R) _ _
    exact h⟩

theorem w511153 {ι : Type} (U : ι → Y.Opens) (h : ⨆ j, U j = ⊤) : ∃ j, ⊤ ≤ P ⁻¹ᵁ U j := by
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (h.ge (trivial : P (IsLocalRing.closedPoint R) ∈ (⊤ : Y.Opens)))
  exact ⟨j, (v674953 P _).2 hj⟩

theorem v122109 (U : Y.Opens) (h : ⊤ ≤ P ⁻¹ᵁ U) : (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h 1) = 1 := by
  rw [map_one, map_one]

theorem v072991 (U : Y.Opens) (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) (n : (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) ≠ 0) : ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s := by
  have h1 : IsUnit (P.appLE U ⊤ h s) := by
    have := (Ne.isUnit n).map (Scheme.ΓSpecIso (.of R)).inv.hom
    rwa [Iso.hom_inv_id_apply] at this
  have h2 := Scheme.basicOpen_of_isUnit _ h1
  rw [Scheme.basicOpen_appLE] at h2
  exact h2.ge.trans inf_le_right
end

theorem v387518 {K L M : Type} [CommRing K] [CommRing L] [CommRing M] (a : K →+* L) (e : L →+* M) [Epi (Spec.map (CommRingCat.ofHom e))] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of K)) (y : Spec (.of L) ⟶ Y) (h : (Spec.map (CommRingCat.ofHom e) ≫ y) ≫ p = Spec.map (CommRingCat.ofHom (e.comp a))) :
    y ≫ p = Spec.map (CommRingCat.ofHom a) := by
  rw [← cancel_epi (Spec.map (CommRingCat.ofHom e)), ← Category.assoc, h, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem v477196 {T ι : Type} (mem : T → ι → Prop) (val : T → ι → ι → ℂ) (h1 : ∀ P j, mem P j → val P j j = 1) (h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i)
    (h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k) (h4 : ∀ P Q j, mem P j → mem Q j → (∀ i, val P j i = val Q j i) → P = Q)
    {P Q : T} {i j : ι} (p : mem P i) (q : mem Q j) {a b c : ℂ} (ha : a ≠ 0) (e : a • val P i = c • b • val Q j) : P = Q := by
  have e1 : ∀ k, a * val P i k = c * (b * val Q j k) := congrFun e
  have e2 := e1 i
  rw [h1 P i p, mul_one] at e2
  have q' := h2 Q j i q fun z => ha (by rw [e2, z, mul_zero, mul_zero])
  refine h4 P Q i p q' fun k => mul_left_cancel₀ ha ?_
  rw [e1, h3 Q i j k q' q]
  linear_combination (-val Q i k) * e2

theorem v062926 {L ι : Type} [Field L] (e : L →+* ℂ) (σ : ℂ →+* ℂ) (k : ∀ z, σ (e z) = e z) {v : ι → ℂ} {η : ι → L} {a b : ℂ} (ha : a ≠ 0) {j : ι} (h : v j = 1)
    (q : a • v = b • (e ∘ η)) (i : ι) : σ (v i) = v i := by
  have e1 : ∀ k, a * v k = b * e (η k) := congrFun q
  have e2 := e1 j
  rw [h, mul_one] at e2
  have w694113 : v i = e (η i / η j) := by
    rw [map_div₀, eq_div_iff fun z => ha (by rw [e2, z, mul_zero])]
    refine mul_left_cancel₀ ha ?_
    linear_combination e (η j) * e1 i - e (η i) * e2
  rw [w694113, k]

variable {g : ℕ}

theorem v592540 (Λ : AddSubgroup (Fin g → ℂ)) (d : DiscreteTopology Λ) {H : Matrix (Fin g) (Fin g) ℂ} (h : H.PosSemidef) (k : ∀ v, H *ᵥ v = 0 → v ∈ Λ) :
    H.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos h.1 fun v n => (h.dotProduct_mulVec_nonneg v).lt_of_ne' fun z => n ?_
  have h1 := h.dotProduct_mulVec_zero_iff.1 z
  let f : ℂ → Λ := fun t => ⟨t • v, k _ (by rw [mulVec_smul, h1, smul_zero])⟩
  have h2 : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have h3 := congrArg Subtype.val (PreconnectedSpace.constant inferInstance h2 (x := 1) (y := 0))
  simpa [f] using h3

theorem w020667 {N : Matrix (Fin g) (Fin g) ℂ} (h : N.det ≠ 0) (w : Fin g → ℂ) : ∃ z, N *ᵥ z = w :=
  ⟨N⁻¹ *ᵥ w, by rw [mulVec_mulVec, mul_nonsing_inv _ h.isUnit, one_mulVec]⟩

theorem w502884 {N : Matrix (Fin g) (Fin g) ℂ} (h : N.det ≠ 0) (Λ Λ' : AddSubgroup (Fin g → ℂ)) (m : ∀ z, z ∈ Λ' ↔ N *ᵥ z ∈ Λ)
    (k : DiscreteTopology Λ ∧ Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) : DiscreteTopology Λ' ∧ Submodule.span ℝ (Λ' : Set (Fin g → ℂ)) = ⊤ := by
  have i : ∀ z, N⁻¹ *ᵥ (N *ᵥ z) = z := fun z => by rw [mulVec_mulVec, nonsing_inv_mul _ h.isUnit, one_mulVec]
  have := k.1
  refine ⟨DiscreteTopology.of_continuous_injective (f := fun z : Λ' => (⟨N *ᵥ z.1, (m _).1 z.2⟩ : Λ)) (Continuous.subtype_mk (by fun_prop) _)
    fun a b e => Subtype.ext ((i _).symm.trans ((congrArg (fun z : Λ => N⁻¹ *ᵥ z.1) e).trans (i _))), top_le_iff.1 fun z _ => ?_⟩
  have h1 : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) ≤ (Submodule.span ℝ (Λ' : Set (Fin g → ℂ))).comap (N⁻¹.mulVecLin.restrictScalars ℝ) := by
    refine Submodule.span_le.2 fun w hw => ?_
    obtain ⟨y, rfl⟩ := w020667 h w
    exact Submodule.subset_span (show N⁻¹ *ᵥ (N *ᵥ y) ∈ Λ' by rw [i]; exact (m y).2 hw)
  have h2 : N⁻¹ *ᵥ (N *ᵥ z) ∈ Submodule.span ℝ (Λ' : Set (Fin g → ℂ)) := h1 (k.2.ge trivial)
  rwa [i] at h2

theorem w676138 (H N : Matrix (Fin g) (Fin g) ℂ) (z y : Fin g → ℂ) : star y ⬝ᵥ (Nᴴ * H * N) *ᵥ z = star (N *ᵥ y) ⬝ᵥ H *ᵥ (N *ᵥ z) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

theorem w301269 {ι : Type} [Fintype ι] (N : Matrix (Fin g) (Fin g) ℂ) {f : (Fin g → ℂ) → ι → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ fun z => f (N *ᵥ z) :=
  h.comp (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable

theorem w565990 {E ι : Type} [TopologicalSpace E] {W : Set E} (h : IsOpen W) {q : E → ι → ℂ} {j : ι} (k : ∀ z ∈ W, q z j = 1) : ∀ z ∈ W, ∃ᶠ y in 𝓝 z, q y ≠ 0 :=
  fun _ m => (Filter.eventually_of_mem (h.mem_nhds m) fun y hy e => one_ne_zero ((k y hy).symm.trans (congrFun e j))).frequently

theorem w153892 {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] [Fintype κ] (σ : κ ≃ ι) {X : E → ι → ℂ} (h : Differentiable ℂ X) :
    Differentiable ℂ (fun z => X z ∘ σ) ∧ (∀ a b : ι → ℂ, a ∘ σ = b ∘ σ ↔ a = b) ∧ ∀ z t, fderiv ℂ (fun z => X z ∘ σ) z t = fderiv ℂ X z t ∘ σ := by
  let L : (ι → ℂ) →L[ℂ] (κ → ℂ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (σ k)
  exact ⟨L.differentiable.comp h, fun a b => σ.surjective.injective_comp_right.eq_iff,
    fun z t => congrArg (fun f : E →L[ℂ] κ → ℂ => f t) (L.hasFDerivAt.comp z (h z).hasFDerivAt).fderiv⟩

theorem w279251 {T G : Type} [AddGroup T] [AddGroup G] (u : (Fin g → ℂ) →+ T) (N : Matrix (Fin g) (Fin g) ℂ) (ι : G →+ T) :
    ∃ S : AddSubgroup ((Fin g → ℂ) × G), ∀ z P, (z, P) ∈ S ↔ u (N *ᵥ z) = ι P :=
  ⟨((u.comp N.mulVecLin.toAddMonoidHom).comp (AddMonoidHom.fst _ _)).eqLocus (ι.comp (AddMonoidHom.snd _ _)), fun _ _ => Iff.rfl⟩

theorem hom {T E : Type} [AddGroup T] [NormedAddCommGroup E] [NormedSpace ℝ E] (u : (Fin g → ℂ) →+ T) (N : Matrix (Fin g) (Fin g) ℂ) (P : E ≃L[ℝ] (Fin g → ℂ)) :
    ∃ (j : E →+ T) (Λ : AddSubgroup (Fin g → ℂ)), (∀ a, j a = u (N *ᵥ P a)) ∧ ∀ z, z ∈ Λ ↔ u (N *ᵥ z) = 0 :=
  ⟨(u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toLinearMap.toAddMonoidHom, (u.comp N.mulVecLin.toAddMonoidHom).ker, fun _ => rfl, fun _ => Iff.rfl⟩

theorem w307534 {T : Type} [AddGroup T] (u : (Fin g → ℂ) →+ T) (N : Matrix (Fin g) (Fin g) ℂ) {n : ℕ} (h : n ≠ 0) {z : Fin g → ℂ} (e : u (N *ᵥ (n • z)) = 0) :
    IsOfFinAddOrder (u (N *ᵥ z)) :=
  isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero h, by rwa [mulVec_smul, map_nsmul] at e⟩

end w249175.P.w078161
