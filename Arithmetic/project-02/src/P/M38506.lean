import P.M64896
import P.M53349

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module IsDedekindDomain w387988.w430892

structure w167906 (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  comm : IsCommMonObj X
  base : w864268 K
  proj : toGrp ⟶ base.toGrp
  t : ℕ
  w208618 : ∀ {R : Type} [CommRing R] (i : K →+* R), (Fin t → Rˣ) →* (Over.mk (w756521 i) ⟶ X)
  w690486 : ∀ {R S : Type} [CommRing R] [CommRing S] (i : K →+* R) (f : R →+* S) (u : Fin t → Rˣ),
    (w208618 (f.comp i) fun j => Units.map (f : R →* S) (u j)).left = w756521 f ≫ (w208618 i u).left
  w722683 : ∀ {R : Type} [CommRing R] (i : K →+* R), Function.Injective (w208618 i)
  exact : ∀ {R : Type} [CommRing R] (i : K →+* R) (P : Over.mk (w756521 i) ⟶ X),
    P ≫ proj.hom.hom = 1 ↔ ∃ u, w208618 i u = P
  w742584 : ∀ x : base.X.left, ∃ (U : base.X.left.Opens) (s : (U : Scheme) ⟶ X.left),
    x ∈ U ∧ s ≫ proj.hom.hom.left = U.ι

namespace w167906

variable {K : w186652} (G : w167906 K) {m : ℕ}

abbrev v294081 : Type := Over.mk (w756521 (algebraMap K v864631)) ⟶ G.X

structure w874488 (m : ℕ) where
  w449565 : Fin m → Prop
  domain : {j // w449565 j} → G.X.left.Opens
  ratio : ∀ j, Fin m → Γ(G.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  w614925 : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = G.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ G.X.left) i j l, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → v080867 P _ (ratio j l) = v080867 P _ (ratio j i) * v080867 P _ (ratio i l)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K, ∀ (R : Type) [CommRing R] (e : K →+* R)
    (P : Over.mk (w756521 e) ⟶ G.X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      v080867 P.left (domain j) s = p.eval₂ e fun i => v080867 P.left _ (ratio j i)

def w874488.w806029 {G : w167906 K} (c : G.w874488 m) (P : G.v294081) (y : Fin m → v864631) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ y j ≠ 0 ∧ ∀ i, y i = y j * v080867 P.left _ (c.ratio j i)

noncomputable def w874488.w743146 {G : w167906 K} (c : G.w874488 m) {F : Type} [Field F] [NumberField F]
    (z : Fin m → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, c.w449565 o → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def w569563 : Prop :=
  ∀ (K : w186652) [NumberField K] (G : w167906 K), ∃ (r n : ℕ) (c : G.w874488 (r + 1))
    (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (ω : w473788 ρ) (H : ω.w606158)
    (e : Additive G.v294081 ≃+ H.v294081 v864631), v178736 ρ ∧ ω.v862333 ∧ ω.v556251 ∧
      (∀ o, ω.Λ o = ∅ ↔ c.w449565 o) ∧ (∀ P y, (e (.ofMul P)).v753664 y ↔ c.w806029 P y) ∧
      ∀ X : Set G.X.left, IsClosed X → ∃ (n' : ℕ) (σ : Fin n' → MvPolynomial (Fin (r + 1)) K), v178736 σ ∧
        ∀ P : G.v294081, Set.range P.left ⊆ X ↔ (e (.ofMul P)).w662836 σ

def w018953 : Prop :=
  ∀ (K : w186652) [NumberField K] (G : w167906 K), ∃ (m : ℕ) (c : G.w874488 m),
    ∀ X : Set G.X.left, IsClosed X → ∃ (A : ℝ) (B : ℕ → ℝ), ∀ (F : w186652) [NumberField F], K ≤ F →
      ∀ (P : G.v294081) (z : Fin m → F), c.w806029 P (fun l => z l) → Set.range P.left ⊆ X →
        (∃ H : Subgroup G.v294081, Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ A * c.w743146 z + B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w741157 : Prop :=
  ∀ (K : w186652) [NumberField K] (G : w167906 K) (X : Set G.X.left), IsClosed X →
    ∀ Γ : Subgroup G.v294081, Γ.FG → ∃ s : Finset (G.v294081 × Subgroup G.v294081),
      ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def w685394 : Prop :=
  ∀ (K : w186652) (A : w864268 K) (t : ℕ), ∃ G : w167906 K, G.base = A ∧ G.t = t

end w167906
end w630365
