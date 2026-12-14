import P.M50898
import P.M62731

noncomputable section

open Polynomial IntermediateField

namespace w341306

def w827422 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (σ : Ω → Ω) : Prop := ∀ x ∈ O, O.valuation (σ x - x) < 1

def w581013 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : Set K) (y : Ω) : Prop :=
  ∀ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) → ∀ σ : Ω ≃ₐ[K] Ω, w827422 O σ → σ y = y

def v452669 (K : Type) [Field K] : Prop := ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (T : Set K) (r : ℕ),
  T.Finite → ∃ M : IntermediateField K Ω, FiniteDimensional K M ∧
    ∀ y : Ω, (minpoly K y).natDegree ≤ r → w581013 T y → y ∈ M

def w436154 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] : IntermediateField (RatFunc k) Ω :=
  adjoin (RatFunc k) {c : Ω | IsAlgebraic k c}

def w557376 : Prop := ∀ (K E Ω : Type) [Field K] [Field E] [CharZero E] [Field Ω] [Algebra K E] [Algebra K Ω]
  [Algebra E Ω] [IsScalarTower K E Ω] [IsAlgClosure E Ω] (w848696 : ValuationSubring E) (σ₀ : E ≃ₐ[K] E), w827422 w848696 σ₀ →
    ∃ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω), O.comap (algebraMap E Ω) = w848696 ∧ w827422 O σ ∧
      ∀ x, σ (algebraMap E Ω x) = algebraMap E Ω (σ₀ x)

def v212767 : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (T : Set K)
  (s : Finset Ω), (∀ y ∈ s, w581013 T y) → ∃ M : IntermediateField K Ω, M = adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω) ∧
    FiniteDimensional K M ∧ IsGalois K M ∧ Module.finrank K M ≤ ∏ y ∈ s, (minpoly K y).natDegree.factorial ∧
    (∀ y ∈ M, w581013 T y) ∧
      ∀ O : ValuationSubring M, (∀ t ∈ T, algebraMap K M t ∈ O) → ∀ σ : M ≃ₐ[K] M, w827422 O σ → σ = 1

def w156412 : Prop := v452669 ℚ

def w308315 : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [Algebra K₀ K] [FiniteDimensional K₀ K],
  v452669 K₀ → v452669 K

def w209440 : Prop := ∀ S : Set ℂ, S.Finite →
  (∃ (s : ℕ) (U : Fin s → Set ℂ), (∀ a, IsOpen (U a) ∧ Convex ℝ (U a)) ∧ ⋃ a, U a = Sᶜ) ∧
  ∀ (f : ℂ → ℂ) (P : ℂ[X][X]), DifferentiableOn ℂ f Sᶜ → P.Monic → (∀ t ∉ S, P.eval₂ (evalRingHom t) (f t) = 0) →
    ∃ p : ℂ[X], ∀ t ∉ S, f t = p.eval t

structure v372544 (k : Type) {B G : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G]
    (ρ : G →* B ≃ₐ[k] B) (x : B) (V : Set ℂ) : Prop where
  w863557 : Transcendental k x
  fixed : ∀ b, (∀ g, ρ g b = b) ↔ b ∈ Algebra.adjoin k {x}
  free : ∀ (φ : B →ₐ[k] ℂ) (g : G), φ x ∈ V → (∀ b, φ (ρ g b) = φ b) → g = 1

def w590808 {k B : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] (x : B) (U : Set ℂ)
    (Φ : ℂ → B →ₐ[k] ℂ) : Prop := (∀ t ∈ U, Φ t x = t) ∧ ∀ b, DifferentiableOn ℂ (fun t => Φ t b) U

def w619014 : Prop := ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G]
  (ρ : G →* B ≃ₐ[k] B) (x : B) (V : Set ℂ), v372544 k ρ x V →
  (∀ t ∈ V, ∃ (U : Set ℂ) (Φ : ℂ → B →ₐ[k] ℂ), IsOpen U ∧ t ∈ U ∧ w590808 x U Φ) ∧
    ∀ φ ψ : B →ₐ[k] ℂ, φ x ∈ V → ψ x = φ x → ∃ g, ∀ b, ψ b = φ (ρ g b)

def w938926 : Prop := ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] [Group G] [Finite G]
  (ρ : G →* B ≃ₐ[k] B) (x : B) (V U : Set ℂ), v372544 k ρ x V → IsOpen U → Convex ℝ U → U ⊆ V →
  (U.Nonempty → ∃ Φ : ℂ → B →ₐ[k] ℂ, w590808 x U Φ) ∧
    ∀ Φ Ψ : ℂ → B →ₐ[k] ℂ, w590808 x U Φ → w590808 x U Ψ → ∃ g, ∀ t ∈ U, ∀ b, Ψ t b = Φ t (ρ g b)

def w399528 : Prop := ∀ S : Set ℂ, S.Finite → ∃ s : ℕ, ∀ (k B G : Type) [Field k] [Algebra k ℂ] [CommRing B]
  [Algebra k B] [Group G] [Finite G] (ρ : G →* B ≃ₐ[k] B) (x : B), v372544 k ρ x Sᶜ → ∃ g : Fin s → G, ∀ b,
    (∀ i, ρ (g i) b = b) → ∃ p : ℂ[X], ∀ t ∉ S, ∃ φ : B →ₐ[k] ℂ, φ x = t ∧ φ b = p.eval t

def v707951 : Prop := ∀ (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)), T.Finite → ∃ s : ℕ,
    ∀ (M : IntermediateField (RatFunc k) Ω) [FiniteDimensional (RatFunc k) M] [IsGalois (RatFunc k) M],
      (∀ O : ValuationSubring M, (∀ t ∈ T, algebraMap (RatFunc k) M t ∈ O) →
        ∀ σ : M ≃ₐ[RatFunc k] M, w827422 O σ → σ = 1) →
      ∃ g : Fin s → M ≃ₐ[RatFunc k] M, ∀ y : M, (∀ i, g i y = y) → (y : Ω) ∈ w436154 k Ω

def w327982 : Prop := ∀ s r : ℕ, ∃ b : ℕ, ∀ (G : Type) [Group G] [Finite G] (g : Fin s → G),
  (∀ a : G, a ≠ 1 → ∃ (X : Type) (_ : Finite X) (f : G →* Equiv.Perm X), Nat.card X ≤ r ∧ f a ≠ 1) →
    Nat.card (Subgroup.closure (Set.range g)) ≤ b

def v775441 : Prop := ∀ (k Ω : Type) [Field k] [Algebra k ℂ] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)) (r : ℕ), T.Finite →
    ∃ s : Finset Ω, (∀ y ∈ s, w581013 T y) ∧ ∀ y : Ω, (minpoly (RatFunc k) y).natDegree ≤ r → w581013 T y →
      y ∈ adjoin (RatFunc k) (s : Set Ω) ⊔ w436154 k Ω

def v745445 : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] (T : Set (RatFunc k)), T.Finite → ∃ T' : Set k,
    T'.Finite ∧ ∀ c : algebraicClosure k Ω, (w581013 T (c : Ω) → w581013 T' c) ∧
      (minpoly k c).natDegree = (minpoly (RatFunc k) (c : Ω)).natDegree

def v226618 : Prop := ∀ (k K Ω : Type) [Field k] [CharZero k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower k K Ω] [IsAlgClosed Ω] (M₁ M₂ : IntermediateField K Ω) (y : Ω), M₁ ≤ M₂ → y ∈ M₂ →
    y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c} → y ∈ M₁ ⊔ adjoin K {c : Ω | IsAlgebraic k c ∧ c ∈ M₂}

def w097548 : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ], v452669 k → v452669 (RatFunc k)

def w840555 : Prop := ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG → v452669 K

def w564828 : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
  (g : GL (Fin n) L), 3 ≤ d → F.IsHomogeneous d → w966096 O F → w966096 O (subst g.val F) →
    ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O

def w378233 : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (F : MvPolynomial (Fin n) L), 3 ≤ d → F.IsHomogeneous d →
  w209013 F → {g : GL (Fin n) L | subst g.val F = F}.Finite

def w423808 : Prop := ∀ (n d : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Set K) (𝓕 : Set (MvPolynomial (Fin n) K)), 3 ≤ d → v452669 K → T.Finite →
  (∀ F ∈ 𝓕, F.IsHomogeneous d ∧ ∀ O : ValuationSubring K, T ⊆ O → w966096 O F) →
  (∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, ∃ g : GL (Fin n) Ω,
    MvPolynomial.map (algebraMap K Ω) F' = subst g.val (MvPolynomial.map (algebraMap K Ω) F)) →
      ∃ s ⊆ 𝓕, s.Finite ∧ ∀ F ∈ 𝓕, ∃ F₀ ∈ s, ∃ γ : GL (Fin n) K, F = subst γ.val F₀

structure w996035 : Prop where
  w083932 : w557376
  hull : w557376 → v212767
  w619765 : w187995 → v212767 → w156412
  w992276 : w308315
  w284285 : w209440
  w990459 : w619014
  w096112 : w619014 → w938926
  monodromy : w209440 → w938926 → w399528
  generation : w399528 → v707951
  w608670 : w327982
  w386139 : v212767 → v707951 → w327982 → v775441
  constants : w557376 → v745445
  irrational : v226618
  w176679 : v212767 → v775441 → v745445 → v226618 → w097548
  w237596 : w156412 → w308315 → w097548 → w840555
  w771921 : w711768 → w564828
  w151085 : w711768 → w564828 → w378233
  w530158 : w711768 → w564828 → w378233 → w423808
  generated : w711768 → w449748 → w840555 → w564828 → w423808 → v690086.w730643

theorem w628332 (l : w996035) (s : w711768) (t : w187995) (p : w449748) : w840555 ∧ v690086.w730643 :=
  have h := l.hull l.w083932
  have a := l.w237596 (l.w619765 t h) l.w992276 (l.w176679 h (l.w386139 h
    (l.generation (l.monodromy l.w284285 (l.w096112 l.w990459))) l.w608670) (l.constants l.w083932) l.irrational)
  ⟨a, l.generated s p a (l.w771921 s) (l.w530158 s (l.w771921 s) (l.w151085 s (l.w771921 s)))⟩

end w341306
