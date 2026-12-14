import P.M56513

namespace w630365

open CategoryTheory AlgebraicGeometry MvPolynomial

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme} {U : Y.Opens} {P Q : Spec (.of R) ⟶ Y}

def w583739 (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem w141810 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : v080867 P U s = w583739 h s :=
  dite_eq_left h

theorem w968231 (h : ⊤ ≤ P ⁻¹ᵁ U) (f : R →+* S) :
    ⊤ ≤ (w756521 f ≫ P) ⁻¹ᵁ U ∧ ∀ s, v080867 (w756521 f ≫ P) U s = f (v080867 P U s) := by
  have h' : ⊤ ≤ (w756521 f ≫ P) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ (w756521 f x))
  refine ⟨h', fun s => ?_⟩
  rw [v080867, v080867, dite_eq_left h, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (w756521 f) P U ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (P.appLE U ⊤ h s)) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))

theorem w529058 (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    w756521 (w583739 h) ≫ hU.fromSpec = P := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem w892866 (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    ⊤ ≤ (w756521 φ ≫ hU.fromSpec) ⁻¹ᵁ U ∧ ∀ s, v080867 (w756521 φ ≫ hU.fromSpec) U s = φ s := by
  have h : ⊤ ≤ (w756521 φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_rfl
  refine ⟨h, fun s => ?_⟩
  have := Spec.map_injective ((cancel_mono hU.fromSpec).1 (w529058 hU h))
  rw [w141810 h]
  exact congrArg (fun f => f.hom s) this

theorem w021452 (hU : IsAffineOpen U) (hP : ⊤ ≤ P ⁻¹ᵁ U) (hQ : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, v080867 P U s = v080867 Q U s) : P = Q := by
  rw [← w529058 hU hP, ← w529058 hU hQ,
    show w583739 hP = w583739 hQ from RingHom.ext fun s => by
    rw [← w141810, ← w141810, e]]

theorem w991366 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (v080867 P U s) := by
  have := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine'] at this
  rw [← this, v080867, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = r
  refine ⟨fun k => by_contra fun n => ?_,
    fun k p _ m => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m k)⟩
  obtain ⟨I, hI, m⟩ := exists_max_ideal_of_mem_nonunits n
  exact k (Set.mem_univ (⟨I, hI.isPrime⟩ : PrimeSpectrum R)) m

namespace w864268

variable {K : w186652} {A : w864268 K} {m : ℕ} (c : A.w874488 m)

namespace w874488

def const (j : Fin m) : K →+* Γ(A.X.left, c.domain j) :=
  (Spec.preimage ((c.affine j).fromSpec ≫ A.X.hom)).hom

theorem w340544 (j : Fin m) : w756521 (c.const j) = (c.affine j).fromSpec ≫ A.X.hom :=
  Spec.map_preimage _

def w288685 (j : Fin m) : MvPolynomial (Fin m) K →+* Γ(A.X.left, c.domain j) :=
  eval₂Hom (c.const j) (c.ratio j)

variable {c} {e : K →+* R} {j : Fin m}

theorem w056855 (P : A.v294081 e) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) :
    (w583739 h).comp (c.const j) = e := by
  have w : P.left ≫ A.X.hom = w756521 e := Over.w P
  rw [← w529058 (c.affine j) h, Category.assoc, ← w340544] at w
  simp only [w756521] at w
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at w
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective w)

theorem w306261 (P : A.v294081 e) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) (p : MvPolynomial (Fin m) K) :
    v080867 P.left _ (c.w288685 j p) = p.eval₂ e fun i => v080867 P.left _ (c.ratio j i) := by
  simp only [w141810 h, w288685, coe_eval₂Hom, eval₂_comp_left, w056855 P h]
  rfl

theorem w169006 (j : Fin m) : Function.Surjective (c.w288685 j) := by
  intro s
  obtain ⟨p, hp⟩ := c.generate j s
  let P : A.v294081 (c.const j) := Over.homMk (c.affine j).fromSpec (c.w340544 j).symm
  have key := w892866 (c.affine j) (RingHom.id _)
  simp only [w756521, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at key
  refine ⟨p, ?_⟩
  have := hp _ (c.const j) P key.1
  simp only [P, Over.homMk_left, key.2, RingHom.id_apply] at this
  rw [this]
  rfl

theorem w455891 {P : Spec (.of R) ⟶ A.X.left} (h : ⊤ ≤ P ⁻¹ᵁ c.domain j) : v080867 P _ (c.ratio j j) = 1 := by
  rw [c.w614925, w141810 h, map_one]

theorem w230274 {P : Spec (.of R) ⟶ A.X.left} (h : ⊤ ≤ P ⁻¹ᵁ c.domain j) (i : Fin m) :
    ⊤ ≤ P ⁻¹ᵁ c.domain i ↔ IsUnit (v080867 P _ (c.ratio j i)) := by
  rw [← w991366 h, ← c.inf_eq]
  exact ⟨fun hi x hx => ⟨h hx, hi hx⟩, fun hu x hx => (hu hx).2⟩

theorem w523134 {P Q : A.v294081 e} (hP : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) (hQ : ⊤ ≤ Q.left ⁻¹ᵁ c.domain j)
    (w573381 : ∀ i, v080867 P.left _ (c.ratio j i) = v080867 Q.left _ (c.ratio j i)) : P = Q := by
  refine Over.OverMorphism.ext (w021452 (c.affine j) hP hQ fun s => ?_)
  obtain ⟨p, rfl⟩ := c.w169006 j s
  rw [w306261 P hP, w306261 Q hQ]
  exact congrArg (fun g => eval₂ e g p) (funext w573381)

theorem v950857 (φ : Γ(A.X.left, c.domain j) →+* R) (hφ : φ.comp (c.const j) = e) :
    ∃ P : A.v294081 e, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ ∀ s, v080867 P.left _ s = φ s := by
  refine ⟨Over.homMk (w756521 φ ≫ (c.affine j).fromSpec) ?_, w892866 (c.affine j) φ⟩
  change (w756521 φ ≫ (c.affine j).fromSpec) ≫ A.X.hom = w756521 e
  rw [Category.assoc, ← w340544, ← hφ]
  simp [w756521, Spec.map_comp]

end w874488

end w864268

end

end w630365
