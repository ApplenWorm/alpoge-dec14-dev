module
public import P.M66442

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry NumberField Module MvPolynomial

def w741981 {k F : Type} [Field k] [NumberField k] [Field F] [Algebra k F] (M : ℕ) (θ : 𝓞 k)
    (y : Fin (M + 1) → F) (j : Fin (2 * M + 1 + 1)) : F :=
  y ⟨j / 2, by have := j.isLt; omega⟩ * algebraMap k F (θ : k) ^ (j.val % 2)

def w721826 {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    (w107538 : Basis (Fin n) K (Derivation ℚ K K)) (E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K) : Prop :=
  ∀ v : Fin n → K, E (exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (v i)) =
    (Matrix.of fun i j => w107538 j (v i)).det

namespace w596018

variable {k : Type} [Field k] [NumberField k] (V : w596018 k)

instance v398430 : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

noncomputable def w335257 (θ : 𝓞 k) : Fin (2 * V.M + 1 + 1) → V.K :=
  w741981 V.M θ fun i => V.coord i / V.coord 0

theorem w475210 (θ : 𝓞 k) : V.w335257 θ 0 = 1 := by
  simp [w335257, w741981, div_self (V.w979042 0)]

theorem w323021 (θ : 𝓞 k) (hθ : θ ≠ 0) (j : Fin (2 * V.M + 1 + 1)) :
    V.w335257 θ j ≠ 0 := by
  have h : (θ : k) ≠ 0 := by exact_mod_cast hθ
  exact mul_ne_zero (div_ne_zero (V.w979042 _) (V.w979042 0))
    (pow_ne_zero _ ((map_ne_zero (algebraMap k V.K)).2 h))

def w799776 (θ : 𝓞 k) (D : V.X.IdealSheafData)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) : Prop :=
  ∀ x ∈ D.support, ∀ j : Fin (2 * V.M + 1 + 1),
    x ∈ (V.w667821 ⟨j / 2, by have := j.isLt; omega⟩).1 →
    ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk x),
      algebraMap _ V.K c = aeval (fun i => V.w335257 θ i / V.w335257 θ j) g

def w865612 (D : V.X.IdealSheafData) (x : V.X) (u : V.K) : Prop :=
  u ≠ 0 ∧ w078076 x u ∧ ∀ f : V.K, w078076 x f →
    (∀ z : V.X, z ⤳ x → z ∈ D.support →
      ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z), algebraMap _ V.K c = f) →
    w078076 x (f * u⁻¹)

structure w001041 (D : V.X.IdealSheafData) where
  θ : 𝓞 k
  w633198 : θ ≠ 0
  w743562 : IntermediateField.adjoin ℚ {(θ : k)} = ⊤
  w225076 : IntermediateField.adjoin ℚ (Set.range (V.w335257 θ)) = ⊤
  w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  w314307 : ∀ j, V.w799776 θ D (g j)
  span : ∀ G e, G.IsHomogeneous e → V.w799776 θ D G → G ∈ Ideal.span (Set.range g)
  proper : ∃ j, aeval (V.w335257 θ) (g j) ≠ 0

variable {V}

noncomputable def w001041.v399641 {D : V.X.IdealSheafData} (d : V.w001041 D) : w351061.Pair where
  K := V.K
  M := 2 * V.M + 1
  x := V.w335257 d.θ
  x_zero := V.w475210 d.θ
  x_ne := V.w323021 d.θ d.w633198
  w501751 := d.w225076
  n := V.dim
  w107538 := d.w107538
  r := d.r
  g := d.g
  deg := d.deg
  homogeneous := d.homogeneous
  proper := d.proper

end w596018

end w439130.V.w052580
