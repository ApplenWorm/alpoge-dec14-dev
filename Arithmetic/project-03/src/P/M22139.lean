module
public import P.M60675

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry NumberField Module MvPolynomial w596018

def w125597 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k],
    ∃ θ : 𝓞 k, θ ≠ 0 ∧ IntermediateField.adjoin ℚ {(θ : k)} = ⊤

def w777174 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    IntermediateField.adjoin ℚ (Set.range (V.w335257 θ)) = ⊤

def w840435 : Prop :=
  ∀ (k : Type) [Field k] (V : w596018 k), Module.rank V.K Ω[V.K⁄k] = V.dim

def w281955 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → Nonempty (Basis (Fin n) K (Derivation ℚ K K))

def w179014 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → ∀ w107538 : Basis (Fin n) K (Derivation ℚ K K),
    ∃ E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K, w721826 w107538 E ∧ Function.Injective E

def w559421 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → ∀ j : Fin (2 * V.M + 1 + 1),
    ((Algebra.adjoin ℚ (Set.range fun i => V.w335257 θ i / V.w335257 θ j) : Subalgebra ℚ V.K) :
        Set V.K) =
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩)

def w641662 : Prop :=
  ∀ (k : Type) [Field k] (V : w596018 k) (b : Fin (V.M + 1))
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b))),
    ∃ x ∈ (V.w667821 b).1, ∀ y : V.K,
      (∃ s : Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b), s ∉ q.asIdeal ∧
        (s : V.K) * y ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) ↔
      w078076 x y

def w813242 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k)
    (D : V.X.IdealSheafData) (d : V.w001041 D) (j : Fin (2 * V.M + 1 + 1))
    (q : PrimeSpectrum (d.v399641.w667821 j)),
    ∃ x ∈ (V.w667821 ⟨j / 2, by have := j.isLt; omega⟩).1, ∀ y : V.K,
      d.v399641.w317210 j q y ↔ w078076 x y

def w368768 : Prop := w559421 → w641662 → w813242

def w360520 : Prop :=
  ∀ (k : Type) [Field k] (V : w596018 k) (x : V.X) (U : V.X.Opens), x ∈ U →
    ∃ x' ∈ U, x ⤳ x' ∧ IsClosed ({x'} : Set V.X)

def w280299 : Prop :=
  ∀ (k : Type) [Field k] (V : w596018 k) (x : V.X),
    ∃ b : Fin V.dim → V.X.presheaf.stalk x,
      (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
          ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))) ∧
      LinearIndependent V.K fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))

def w890880 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    w013894 (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ a : V.X.presheaf.stalk x, ∃ e : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (e i) •
          KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i)))

def w486553 : Prop :=
  ∀ (k K O : Type) [Field k] [Field K] [Algebra k K] [CommRing O] [Algebra O K] (n : ℕ)
    (y : Fin n → O), (∀ a : O, ∃ c : Fin n → O,
      KaehlerDifferential.D k K (algebraMap O K a) =
        ∑ i, algebraMap O K (c i) • KaehlerDifferential.D k K (algebraMap O K (y i))) →
    ∀ (T : ℕ) (c : Fin T → O) (a : Fin T → Fin n → O), ∃ s : O,
      ∑ τ, algebraMap O K (c τ) • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (a τ i))) =
        algebraMap O K s • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (y i)))

def w015145 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    w013894 (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ ω, V.w303648 x ω → ∃ s : V.X.presheaf.stalk x,
      ω = algebraMap _ V.K s • exteriorPower.ιMulti V.K V.dim
        (fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i))))

def w279274 : Prop :=
  w280299 → w890880 → w486553 → w015145

def w976416 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k)
    (D : V.X.IdealSheafData), w628910 D → ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]),
    V.w670745 D a ω → ∀ (x : V.X) (b : Fin (V.M + 1)),
    IsClosed ({x} : Set V.X) → x ∈ (V.w667821 b).1 →
    ∃ (T : ℕ) (c : Fin T → V.K) (u : Fin T → Fin V.dim → V.K),
      (∀ τ, w078076 x (c τ)) ∧ (∀ τ i, V.w865612 D x (u τ i)) ∧
      (V.coord 0 / V.coord b) ^ a • ω = ∑ τ, c τ • exteriorPower.ιMulti V.K V.dim
        (fun i => (u τ i)⁻¹ • KaehlerDifferential.D k V.K (u τ i))

def w496560 : Prop := w015145 → w976416

def w089030 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k)
    (D : V.X.IdealSheafData), w628910 D → ∀ (d : V.w001041 D)
    (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), w721826 d.w107538 E →
    ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]), V.w670745 D a ω →
    d.v399641.w248041 1 a (E ω)

def w154873 : Prop :=
  w813242 → w360520 → w976416 → w089030

def w378706 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k)
    (D : V.X.IdealSheafData) (x : V.X), x ∉ D.support →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.w936987 D G ∧
      ∀ b, x ∈ (V.w667821 b).1 → ∃ c : V.X.presheaf.stalk x, IsUnit c ∧
        algebraMap _ V.K c = aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k))

def w573405 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k), θ ≠ 0 → IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    ∃ (N L : ℕ), 0 < N ∧ ∀ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ),
      G.IsHomogeneous e → V.w936987 D G → ∀ b : Fin (V.M + 1),
      ∃ g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, g.IsHomogeneous (e + L) ∧
        V.w799776 θ D g ∧ ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (V.M + 1) → F),
          aeval (w741981 V.M θ y) g = N * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k))

def w482833 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k),
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) (deg : Fin r → ℕ),
      (∀ j, (g j).IsHomogeneous (deg j)) ∧ (∀ j, V.w799776 θ D (g j)) ∧
      ∀ G e, G.IsHomogeneous e → V.w799776 θ D G → G ∈ Ideal.span (Set.range g)

def w246217 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k)
    (D : V.X.IdealSheafData), w628910 D → Nonempty (V.w001041 D)

def w984743 : Prop :=
  w125597 → w777174 → w840435 → w281955 →
    w378706 → w573405 → w482833 → w246217

def w845206 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k)
    (D : V.X.IdealSheafData) (d : V.w001041 D), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧
        V.w936987 D G ∧ aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) →
      (finrank ℚ k : ℝ) * d.v399641.w372658 (w741981 V.M d.θ y) ≤
        V.w371612 D y + C

def w193988 : Prop := w573405 → w845206

def w961652 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k)
    (D : V.X.IdealSheafData) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F)
    (y : Fin (V.M + 1) → F), P.pt ∉ D.support → w223183 P V.coord y →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.w936987 D G ∧
      aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0

def w704565 : Prop := w378706 → w961652

def w150255 : Prop :=
  ∃ V : w596018 ℚ, V.dim = 1 ∧ Nonempty (V.v294081 ℚ) ∧
    ∃ ω, ω ≠ 0 ∧ V.w670745 ⊤ 2 ω

def w658089 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (M : ℕ) (y : Fin (M + 1) → F), y ≠ 0 →
      Height.logHeight (w741981 M θ y) ≤ Height.logHeight y + C * finrank k F

def w483439 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k) (A : Subalgebra ℚ V.K),
    A.FG → ∃ Z : TopologicalSpace.Closeds V.X, Z ≠ ⊤ ∧ ∀ x : V.X, x ∉ Z → ∀ a ∈ A, w078076 x a

def w223250 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k) (A : Subalgebra ℚ V.K)
    (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F),
    (∀ a ∈ A, w078076 P.pt a) → ∃ φ : A →ₐ[ℚ] F, ∀ (a : A) (c : V.X.presheaf.stalk P.pt),
      algebraMap _ V.K c = (a : V.K) → φ a = P.iso ((V.X.residue P.pt).hom c)

def w005298 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k)
    (D : V.X.IdealSheafData), w628910 D → ∀ (d : V.w001041 D) (a N : ℕ)
    (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]), (∀ i, V.w670745 D a (ω i)) →
    ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
    ∀ P : V.v294081 F, P.pt ∉ Z →
    ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), w223183 P V.coord y → w223183 P ω z →
      Height.logHeight z / finrank k F ≤
        (finrank ℚ k : ℝ) * d.v399641.w372658 (w741981 V.M d.θ y) +
        Real.log |(discr F : ℝ)| / finrank k F +
        (a + ε) * (Height.logHeight (w741981 V.M d.θ y) / finrank k F) + C

def w799370 : Prop :=
  w840435 → w179014 → w089030 → w483439 →
    w223250 → w351061.w818979 → w005298

end w439130.V.w052580
