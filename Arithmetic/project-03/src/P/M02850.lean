import P.M85181
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section
namespace w439130.w611278.w732448
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open w681870 w439130.w611278.Dual Module

abbrev w873680 (R : Type) [CommRing R] : Type 1 := Grp (Over (Spec (.of R)))

abbrev v288993 {R S : Type} [CommRing R] [CommRing S] (e : R →+* S) (G : w873680 R) : w873680 S :=
  (Over.pullback (Spec.map (CommRingCat.ofHom e))).mapGrp.obj G

def w593393 (R : Type) [CommRing R] (r : ℕ) : w873680 R :=
  .mk ((Spec (.of (AddMonoidAlgebra R (Fin r → ℤ)))).asOver (Spec (.of R)))

variable {k : Type} [Field k]

def w267092 (T : w873680 k) : Prop :=
  ∃ r, Nonempty (v288993 (algebraMap k (AlgebraicClosure k)) T ≅ w593393 _ r)

def w635878 (G : w873680 k) : Prop := ∃ (T : w873680 k) (B : w864268 k) (i : T ⟶ G)
  (π : G ⟶ .mk B.toOver), w267092 T ∧ Surjective π.hom.hom.left ∧ IsPullback i.hom.hom (toUnit _) π.hom.hom η

def w240320 (G : w873680 k) : Prop :=
  ∃ (G₀ : w873680 k) (j : G₀ ⟶ G), IsOpenImmersion j.hom.hom.left ∧ w635878 G₀

variable {R : Type} [CommRing R] [Algebra R k] {A : w864268 k}

def w408901 (𝒩 : w611878 A R) (_ : GrpObj (Over.mk 𝒩.hom)) : Prop :=
  ∃ φ : Grp.mk A.toOver ⟶ v288993 (algebraMap R k) (.mk (Over.mk 𝒩.hom)),
    φ.hom.hom.left ≫ pullback.fst _ _ = 𝒩.w630204

def w478529 (𝒩 : w611878 A R) : Prop := ∃ law : GrpObj (Over.mk 𝒩.hom), w408901 𝒩 law ∧
  ∀ (κ : Type) [Field κ] (e : R →+* κ), Function.Surjective e →
    w240320 (v288993 e (.mk (Over.mk 𝒩.hom)))

def w483221 [NumberField k] (m : w219925 k A.v777681 A.dim) : Set ℝ := {H |
  v133500 k A.v777681 fun L' K' _ _ _ _ _ => w249072 m (w170831 L' (𝓞 L') (m.w876779 L' K')) H}

def w512736 [NumberField k] (m : w219925 k A.v777681 A.dim) : ℝ := sInf (w483221 m)

def w314513 : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra R k] (A : w864268 k)
  (𝒩 : w611878 A R), 𝒩.w119823 → ∃! law, w408901 𝒩 law

def v162989 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : w864268 K) (𝒩 : w611878 A (𝓞 K)),
  w478529 𝒩 → w561494.w481522 𝒩

def w170821 : Prop := ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
  (A : w864268 K) (m : w219925 K A.v777681 A.dim) (b : K →+* L) (A' : w864268 L)
  [Algebra A.v777681 A'.v777681], m.v703907 →
  w765773 b (algebraMap K _) (algebraMap L _) (algebraMap A.v777681 A'.v777681) →
    ∀ 𝒢 𝒩 : w611878 A' (𝓞 L), w478529 𝒢 → 𝒩.w119823 ∨ 𝒩 = 𝒢 →
      ∀ H, w249072 m (𝒩.w036980 (m.w876779 L A'.v777681)) H ↔ w512736 m ≤ H

def w545183 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  w988404 C fun _ _ _ _ m H => IsGLB (w483221 m) (w512736 m) ∧ w512736 m ≤ H

def w219145 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (g : ℕ) (a C : ℝ),
  0 < g → a < g / 2 → ∃ (A : w864268 K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (m : w219925 K A.v777681 A.dim), A.dim = g ∧ (∀ w ∉ S, A.w428201 w) ∧ m.v703907 ∧
      a * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) + C < w512736 m

def w731238 : Prop := ∀ (k : Type) [Field k], (∀ r, w635878 (w593393 k r)) ∧
  ∀ B : w864268 k, w635878 (.mk B.toOver)

def w710469 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : w864268 K)
  (𝒩 : w611878 A (𝓞 K)), A.dim = g ∧ 𝒩.w119823 ∧ w478529 𝒩

end w439130.w611278.w732448
