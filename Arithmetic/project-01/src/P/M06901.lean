module
public import P.M60335

@[expose] public section

noncomputable section

namespace w439130.w611278.w141474

open MvPolynomial w439130.v587466 TensorProduct v160468

def w278623 : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] (g : ℕ) (y : ι → K)
    (P : w126505 B ν g y), Function.Injective (algebraMap B K) →
    (∀ E E' j f, algebraMap B K (P.minor E) * P.field E' j f =
      ∑ i, algebraMap B K (P.minor (Function.update E' j (E i))) * P.field E i f) ∧
    (∀ E E' j e, P.minor E * P.minor (Function.update E' j e) =
      ∑ i, P.minor (Function.update E' j (E i)) * P.minor (Function.update E i e)) ∧
    (∀ E i j, P.minor (Function.update E j (E i)) = if i = j then P.minor E else 0) ∧
    ∀ E E', (Matrix.of fun b i => P.minor (Function.update E' b (E i))).det * P.minor E' =
      P.minor E' ^ g * P.minor E

def w963287 : Prop :=
  ∀ (B K ι : Type) [CommRing B] [Field K] [Algebra B K] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι),
    (∀ c (v : w208618 B y), v ∈ w709580 B (w475831 B hy o) c ↔ (v : K) ∈ w667821 B y c) ∧
    Algebra.adjoin B (Set.range (fun a => (w475831 B hy o a : w208618 B y)) ∪
      Set.range fun a => (((w475831 B hy o a)⁻¹ : (w208618 B y)ˣ) : w208618 B y)) = ⊤ ∧
    ∀ c, Algebra.Smooth B (w667821 B y c) →
      Algebra.FormallySmooth B (w709580 B (w475831 B hy o) c)

def w137135 {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}
    (P : w126505 B ν g y) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → w208618 B y), (∀ j, ∑ i, (u i : K) * P.deriv j (v i) = 0) →
    ∑ i, u i • KaehlerDifferential.D B (w208618 B y) (v i) = 0

def w749713 : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] (g : ℕ) (y : ι → K)
    (P : w126505 B ν g y) (c : ι), (∀ a, y a ≠ 0) → P.v577474 c → w137135 P

def w979054 : Prop :=
  ∀ (B K ι ν : Type) [CommRing B] [Field K] [Algebra B K] [Nonempty ι] (g : ℕ) (y : ι → K)
    (P : w126505 B ν g y) (E : Fin g → ν), (∀ a, y a ≠ 0) → IsUnit (P.minor E) →
    w137135 P → ∃ e : Module.Basis (Fin g) (w208618 B y) Ω[w208618 B y⁄B],
      (∀ (v : w208618 B y) i, algebraMap B K (w678951 (P.minor E) i) *
        (e.repr (KaehlerDifferential.D B (w208618 B y) v) i : K) = P.field E i v) ∧
      ∀ c a, ∃ (m : ℕ) (u v : Fin m → w208618 B y),
        (∀ i, (u i : K) ∈ w667821 B y c ∧ (v i : K) ∈ w667821 B y c) ∧
          e a = ∑ i, u i • KaehlerDifferential.D B (w208618 B y) (v i)

def v001272 : Prop :=
  ∀ (A K : Type) [CommRing A] [Field K] [CharZero K] (i : A →+* K) (σ : K →+* K),
    Function.Injective i →
    AddSubgroup.closure (⋃ d : ℤ, {v : A | σ (i v) = 2 ^ d * i v}) = ⊤ →
    ∀ (V : Type) [CommRing V] (ξ : A →+* V) (τ : Vˣ), ∃ w005195 : A →+* V,
      ∀ (d : ℤ) (v : A), σ (i v) = 2 ^ d * i v → w005195 v = (τ ^ d : Vˣ) * ξ v

def w530900 : Prop :=
  ∀ (k A L : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Field L] [Algebra A L]
    [IsFractionRing A L] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (t : kˣ),
    ∃ (s : A →ₐ[k] A) (σ : L →+* L), (∀ d, ∀ a ∈ 𝒜 d, s a = (t : k) ^ d • a) ∧
      ∀ a, σ (algebraMap A L a) = algebraMap A L (s a)

def w408109 : Prop :=
  ∀ (B T S V : Type) [CommRing B] [CommRing T] [CommRing S] [CommRing V] [Algebra B T]
    [Algebra B S] (α : T →+* V) (γ : S →+* V),
    (∀ b, α (algebraMap B T b) = γ (algebraMap B S b)) →
      ∃ ψ : T ⊗[B] S →+* V, ∀ t s, ψ (t ⊗ₜ s) = α t * γ s

theorem w931597 : w408109 := fun B T S V _ _ _ _ _ _ α γ h => by
  let := (α.comp (algebraMap B T)).toAlgebra
  exact ⟨(Algebra.TensorProduct.lift (R := B) (S := B) ⟨α, fun _ => rfl⟩ ⟨γ, fun b => (h b).symm⟩
    fun _ _ => .all _ _).toRingHom, fun _ _ => rfl⟩

end w439130.w611278.w141474
