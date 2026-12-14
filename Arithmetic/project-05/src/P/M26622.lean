import P.M38255
import P.M16695
import P.M07057

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial w387988.w430892

noncomputable section

namespace w864268

variable {K : w186652} (A : w864268 K)

instance w253653 : IsCommMonObj A.X :=
  haveI := A.proper
  haveI := A.integral
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

variable {A} {R S T : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

def w189154 (f : R →ₐ[K] S) :
    Over.mk (w756521 (algebraMap K S)) ⟶ Over.mk (w756521 (algebraMap K R)) :=
  Over.homMk (w756521 (f : R →+* S)) (by
    simp only [Over.mk_hom, w756521]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

theorem w378795 : w189154 (AlgHom.id K R) = 𝟙 _ := by
  ext1
  simp [w189154, w756521]

theorem w405860 (f : R →ₐ[K] S) (f' : S →ₐ[K] T) :
    w189154 (f'.comp f) = w189154 f' ≫ w189154 f := by
  ext1
  simp [w189154, w756521, ← Spec.map_comp]
  rfl

def w535413 (f : R →ₐ[K] S) : A.v294081 (algebraMap K R) →* A.v294081 (algebraMap K S) where
  toFun P := w189154 f ≫ P
  map_one' := MonObj.comp_one _
  map_mul' P Q := MonObj.comp_mul _ _ _

end w864268

open w864268

variable {K : w186652} {A : w864268 K} {r : ℕ} (c : A.w874488 (r + 1)) {n : ℕ}
  (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)

def w009201 (w573381 : ∀ i k, c.w288685 k (ρ i) = 0)
    (hk : ∀ k q, c.w288685 k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
        (∀ i, aeval x (ρ i) = 0) → aeval x q = 0) : w424533 ρ where
  w300491 R _ _ := Additive (A.v294081 (algebraMap K R))
  group R _ _ := inferInstance
  map f := (w535413 f).toAdditive
  map_id P := by
    change w189154 (AlgHom.id K _) ≫ Additive.toMul P = Additive.toMul P
    rw [w378795, Category.id_comp]
  map_map f f' P := by
    change w189154 f' ≫ w189154 f ≫ Additive.toMul P = w189154 (f'.comp f) ≫ Additive.toMul P
    rw [w405860, Category.assoc]
  w588642 P j x := ⊤ ≤ P.toMul.left ⁻¹ᵁ c.domain j ∧ ∀ i, x i = v080867 P.toMul.left _ (c.ratio j i)
  w449565 _ := True
  w400542 _ := trivial
  w400288 := by
    rintro R _ _ P j x ⟨hP, hx⟩
    have hx' : x = fun i => v080867 P.toMul.left _ (c.ratio j i) := funext hx
    subst hx'
    refine ⟨c.w455891 hP, fun i => ?_⟩
    rw [aeval_def, ← c.w306261 _ hP, w573381, w141810 hP, map_zero]
  w360555 := by
    intro R _ _ j x _ hxj hρ
    have surj := c.w169006 j
    let φ := (c.w288685 j).liftOfRightInverse _ (Function.rightInverse_surjInv surj)
      ⟨(aeval x).toRingHom, fun q hq => hk j q hq R x hxj hρ⟩
    have hφ : ∀ q, φ (c.w288685 j q) = aeval x q := fun q =>
      RingHom.liftOfRightInverse_comp_apply _ _ _ _ q
    have hc : φ.comp (c.const j) = algebraMap K R := by
      ext a
      have := hφ (C a)
      simp only [w864268.w874488.w288685, coe_eval₂Hom, eval₂_C, aeval_C] at this
      exact this
    obtain ⟨P, hP, w107972⟩ := c.v950857 φ hc
    refine ⟨Additive.ofMul P, hP, fun i => ?_⟩
    change x i = v080867 P.left _ (c.ratio j i)
    rw [w107972]
    have := hφ (X i)
    simp only [w864268.w874488.w288685, coe_eval₂Hom, eval₂_X, aeval_X] at this
    exact this.symm
  ext := by
    rintro R _ _ P Q j x ⟨hP, hx⟩ ⟨hQ, hy⟩
    exact c.w523134 hP hQ fun i => (hx i).symm.trans (hy i)
  w928753 := by
    rintro R _ _ P i j x y ⟨w855329, hx⟩ ⟨hPi, hy⟩
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx l, hx i, hy l]
    exact c.ratio_mul R _ i j l hPi w855329
  smul := by
    rintro R _ _ P i j x u - ⟨hP, hx⟩ hu
    have hi : ⊤ ≤ P.toMul.left ⁻¹ᵁ c.domain i :=
      (c.w230274 hP i).2 (hx i ▸ ⟨⟨x i, u, by rw [mul_comm]; exact hu, hu⟩, rfl⟩)
    refine ⟨hi, fun l => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx l, c.ratio_mul R _ i j l hi hP, ← _root_.mul_assoc, ← hx i, hu, _root_.one_mul]
  w787525 := by
    rintro R S _ _ _ _ f P j x ⟨hP, hx⟩
    obtain ⟨h', hv'⟩ := w968231 hP (f : R →+* S)
    refine ⟨h', fun l => ?_⟩
    change f (x l) = v080867 (w756521 (f : R →+* S) ≫ P.toMul.left) _ _
    rw [hx l]
    exact (hv' _).symm
  cover := by
    intro L _ _ P
    have : Subsingleton (Spec (.of L)) := inferInstanceAs (Subsingleton (PrimeSpectrum L))
    obtain ⟨x₀⟩ : Nonempty (Spec (.of L)) := inferInstanceAs (Nonempty (PrimeSpectrum L))
    have hy : P.toMul.left x₀ ∈ (⨆ j, c.domain j) := by rw [c.cover]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
    exact ⟨j, _, fun x _ => Subsingleton.elim x₀ x ▸ hj, fun _ => rfl⟩
  isOpen := by
    intro R _ _ P j
    obtain ⟨I, hI⟩ := w858135 P.toMul.left (c.domain j)
    refine ⟨I, fun S _ _ f => ?_⟩
    exact Iff.trans ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, fun _ => rfl⟩⟩ (hI S (f : R →+* S))

theorem w221444 : w351732 := by
  intro K A r c
  obtain ⟨n, ρ, hh, w573381, hk⟩ := w340495 c
  refine ⟨n, ρ, w009201 c ρ w573381 hk, AddEquiv.refl _, hh, fun _ => trivial, fun P y => ?_⟩
  constructor
  · rintro ⟨j, hj, hP, hy⟩
    refine ⟨j, hP, Ne.isUnit hj, fun i => ?_⟩
    have : (y j)⁻¹ * y i = v080867 P.left _ (c.ratio j i) := hy i
    rw [← this, ← _root_.mul_assoc, mul_inv_cancel₀ hj, _root_.one_mul]
  · rintro ⟨j, hP, hu, hy⟩
    refine ⟨j, hu.ne_zero, hP, fun i => ?_⟩
    change (y j)⁻¹ * y i = v080867 P.left _ (c.ratio j i)
    rw [hy i, ← _root_.mul_assoc, inv_mul_cancel₀ hu.ne_zero, _root_.one_mul]

end

end w630365
