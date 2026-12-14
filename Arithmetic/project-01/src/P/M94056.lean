import Mathlib
set_option autoImplicit false

noncomputable section
namespace w249175.P.w963519
open CategoryTheory AlgebraicGeometry
section
variable {R R' : Type} [Field R] [Field R'] {Y : Scheme} (P : Spec (.of R) ⟶ Y) {U : Y.Opens}
def ev (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R := (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom
theorem w250033 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = ev P h s := rfl
theorem v674953 (x : Spec (.of R)) : ⊤ ≤ P ⁻¹ᵁ U ↔ P x ∈ U :=
  ⟨fun h => h trivial, fun h z _ => (Subsingleton.elim (α := PrimeSpectrum R) x z ▸ h : P z ∈ U)⟩
theorem v501117 (ψ : R →+* R') : ⊤ ≤ (Spec.map (CommRingCat.ofHom ψ) ≫ P) ⁻¹ᵁ U ↔ ⊤ ≤ P ⁻¹ᵁ U := by
  obtain ⟨x⟩ : Nonempty (Spec (.of R')) := ⟨IsLocalRing.closedPoint R'⟩
  rw [v674953 _ x, Scheme.Hom.comp_apply, ← v674953]
theorem w201548 (ψ : R →+* R') (h : ⊤ ≤ P ⁻¹ᵁ U) (h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom ψ) ≫ P) ⁻¹ᵁ U) (s : Γ(Y, U)) : ev _ h' s = ψ (ev P h s) := by
  have e : (Spec.map (CommRingCat.ofHom ψ) ≫ P).appLE U ⊤ h' ≫ (Scheme.ΓSpecIso (.of R')).hom =
      (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ CommRingCat.ofHom ψ := by
    rw [Category.assoc, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact congrArg (· ≫ _) (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
  exact congrArg (fun f => f.hom s) e
theorem w584159 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : ev P h s ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s := by
  have e := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine', w250033] at e
  rw [← e]
  refine ⟨fun n x _ m => x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m n.isUnit), fun k z => ?_⟩
  exact k (x := IsLocalRing.closedPoint R) trivial (z ▸ zero_mem _)
theorem w511153 {J : Type} {V : J → Y.Opens} (h : ⨆ j, V j = ⊤) : ∃ j, ⊤ ≤ P ⁻¹ᵁ V j := by
  obtain ⟨j, m⟩ := TopologicalSpace.Opens.mem_iSup.1 (show P (IsLocalRing.closedPoint R) ∈ ⨆ j, V j from h ▸ trivial)
  exact ⟨j, (v674953 P _).2 m⟩
theorem mono {V : Y.Opens} (l : U ≤ V) (h : ⊤ ≤ P ⁻¹ᵁ U) : ⊤ ≤ P ⁻¹ᵁ V := fun _ m => l (h m)
theorem v221347 (h : ⊤ ≤ P ⁻¹ᵁ U) : Nonempty U := ⟨⟨P (IsLocalRing.closedPoint R), h trivial⟩⟩
end
theorem w220534 {K : Type} [Field K] {Y : Scheme} (π : Y ⟶ Spec (.of K)) (U : Y.Opens) : ∃ κ : K →+* Γ(Y, U), ∀ (R : Type) [Field R] (i : K →+* R) (P : Spec (.of R) ⟶ Y)
    (h : ⊤ ≤ P ⁻¹ᵁ U), P ≫ π = Spec.map (CommRingCat.ofHom i) → ∀ a, ev P h (κ a) = i a := by
  have l : U ≤ π ⁻¹ᵁ ⊤ := le_top
  refine ⟨((Scheme.ΓSpecIso (.of K)).inv ≫ π.appLE ⊤ U l).hom, fun R _ i P h w a => ?_⟩
  have e : ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appLE ⊤ U l) ≫ P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom = CommRingCat.ofHom i := by
    have u : ∀ (f : Spec (.of R) ⟶ Spec (.of K)) q, f.appLE ⊤ ⊤ q = f.appTop := fun f q => (Scheme.Hom.app_eq_appLE f).symm
    rw [Category.assoc, Scheme.Hom.appLE_comp_appLE_assoc, u, w, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact congrArg (fun f => f.hom a) e

variable {K L W : Type} [Field K] [Field L] [Algebra K L] [Fintype W]
theorem v975481 (p m : W → L) (h : ∀ φ : L →ₗ[K] K, ∑ w, algebraMap K L (φ (p w)) * m w = 0) : p ⬝ᵥ m = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  have e : ∀ w, p w = ∑ β ∈ Finset.univ.biUnion fun w => (b.repr (p w)).support, b β * algebraMap K L (b.coord β (p w)) := fun w => by
    conv_lhs => rw [← b.linearCombination_repr (p w), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun w => (b.repr (p w)).support) (Finset.mem_univ w)) (fun i a => a • b i) fun _ _ => zero_smul _ _]
    exact Finset.sum_congr rfl fun β _ => by rw [Algebra.smul_def, mul_comm]; rfl
  rw [dotProduct, Finset.sum_congr rfl fun w _ => by rw [e w, Finset.sum_mul], Finset.sum_comm]
  exact Finset.sum_eq_zero fun β _ => by simp only [mul_assoc, ← Finset.mul_sum, h, mul_zero]
theorem v804236 {ι : Type} [Fintype ι] {e : ℕ} (p : (Fin e → ι) → L) {v : ι → K} {c : L} (c0 : c ≠ 0) (h : p ⬝ᵥ (fun w => ∏ s, (c • (algebraMap K L ∘ v)) (w s)) = 0) (φ : L →ₗ[K] K) :
    ∑ w, φ (p w) * ∏ s, v (w s) = 0 := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Function.comp_apply, ← map_prod, mul_left_comm _ (c ^ _), ← Finset.mul_sum,
    mul_eq_zero_iff_left (pow_ne_zero _ c0)] at h
  have := congrArg φ h
  rw [map_sum, map_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl fun w _ => by rw [mul_comm (p w), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem v479243 [NumberField K] {m : ℕ} (v : Fin m → Fin m → K) (j : Fin m) (h : ∀ i, v i = 0 ∨ ∃ c : K, c ≠ 0 ∧ v i = c • v j) : ⨆ i, Height.logHeight (v i) = Height.logHeight (v j) := by
  have : Nonempty (Fin m) := ⟨j⟩
  refine le_antisymm (ciSup_le fun i => ?_) (le_ciSup (f := fun i => Height.logHeight (v i)) (Set.finite_range _).bddAbove j)
  rcases h i with e | ⟨c, c0, e⟩
  · rw [e, Height.logHeight_zero]; exact Height.logHeight_nonneg _
  · rw [e, Height.logHeight_smul_eq_logHeight _ c0]
end w249175.P.w963519
