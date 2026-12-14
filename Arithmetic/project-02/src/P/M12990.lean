import P.M01751
import P.M08882
import P.M50454

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

section
variable {k d : ℕ}

def v294300 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : v167553 k → R) (φ f : S) : S :=
  f ^ k - φ ^ (k + 1) + ∑ p : v167553 k, c p • (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ))

def w060579 (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) : Prop :=
  (∀ y ∈ A, y.order ≤ 0) ∧ {j : ℕ | ∀ y ∈ A, y.order ≠ -j}.encard = γ

def w475692 (A B : Subalgebra ℂ ℂ⸨X⸩) : Prop := ∀ y, y ∈ B ↔ IsIntegral A y ∧ ∃ a ∈ A, a ≠ 0 ∧ a * y ∈ A

variable {A : Subalgebra ℂ ℂ⸨X⸩}

def v359387 (φ : A) (b : Fin k → A) : Prop := ∀ y, ∃! q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a

def w715738 (φ : A) (T : ℂ) : Set (A →ₐ[ℂ] ℂ) := {x | x φ = T}

def v376252 (φ : A) (h : Fin k → A) (T : ℂ) : ℂ := (Matrix.of fun a a' => ∑ᶠ x ∈ w715738 φ T, x (h a) * x (h a')).det

def w184541 (k : ℕ) (φ : A) (D : ℂ[X]) : Prop := ∃ (b : Fin k → A) (c : ℂ), v359387 φ b ∧ c ≠ 0 ∧
  ∀ᶠ T in cofinite, v376252 φ b T = c * D.eval T

def w486150 (φ f : A) (u : w209440 k d) : Prop :=
  w371391 k φ.1 ∧ w371391 (k + 1) f.1 ∧ v294300 u.1 φ f = 0 ∧ w184541 k φ (v730958 u.2)

def shift {R : Type} [CommRing R] {g : ℕ} (C : w569116 R g) (k : ℕ) (a : Fin k → R) : R⸨X⸩ := C.f k + ∑ j, a j • C.f j

end

def w325526 : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] (C : w569116 R g), C.v225906 →
  (∀ y, y ∈ C.ring ↔ y ∈ Submodule.span R (range C.f)) ∧
  (∀ y ∈ C.ring, ∀ m : ℕ, (∀ n < -(m : ℤ), y.coeff n = 0) → y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j) ∧
  (∀ (j : ℕ) (n : ℤ), n < -(j : ℤ) → n ≤ -(2 * g : ℕ) → (C.f j).coeff n = 0) ∧
  (∀ k ≥ 2 * g, ∀ y, (y ∈ C.ring ∧ w371391 k y) ↔ ∃ a, y = shift C k a) ∧
  ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).v225906 ∧ ∀ y ∈ C.ring, y.map ρ ∈ (C.map ρ).ring

def w223670 : Prop := (∀ (g : ℕ) (C : w569116 ℂ g), C.v225906 → w060579 C.ring g) ∧ ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ),
  w060579 A γ → (∀ j ≥ 2 * γ, ∃ y ∈ A, w371391 j y) ∧
  (γ = 0 → ∃ T, w371391 1 T ∧ A = Algebra.adjoin ℂ {T}) ∧
  (∀ A' ≤ A, ∀ δ : ℕ, Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (A'.comap A.val)) = δ →
    w060579 A' (γ + δ) ∧ ∀ y ∈ A, ∃ y' ∈ A', ∀ n : ℤ, n ≤ -(2 * (γ + δ) : ℕ) → (y - y').coeff n = 0) ∧
  ∃ B γ', w475692 A B ∧ A ≤ B ∧ w060579 B γ' ∧ IsIntegrallyClosed B ∧ (IsIntegrallyClosed A ↔ B = A)

def w443776 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A), w060579 A γ → 0 < k → w371391 k φ.1 →
  w371391 (k + 1) f.1 → (∃ b : Fin k → A, v359387 φ b) ∧ (∃! c : v167553 k → ℂ, v294300 c φ f = 0) ∧
  (∀ T, (w715738 φ T).Finite) ∧ ∀ (d : ℕ) (u : w209440 k d), v294300 u.1 φ f = 0 → (∀ᶠ T in cofinite, (u.F T).Separable) ∧
    ∀ T, (u.F T).Monic ∧ (u.F T).natDegree = k ∧ ((u.F T).Separable → BijOn (fun x => x f) (w715738 φ T) ((u.F T).rootSet ℂ))

def w042939 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A), w060579 A γ → 0 < k → w371391 k φ.1 →
  w371391 (k + 1) f.1 → (∃! D : ℂ[X], D.Monic ∧ w184541 k φ D) ∧
  (∀ (b h : Fin k → A) (M : Matrix (Fin k) (Fin k) ℂ[X]) (T : ℂ), (∀ a, h a = ∑ a', aeval φ (M a a') * b a') →
    v376252 φ h T = M.det.eval T ^ 2 * v376252 φ b T) ∧
  (∀ D (b : Fin k → A), w184541 k φ D → v359387 φ b → ∃ c ≠ (0 : ℂ), ∀ T, (w715738 φ T).ncard = k → v376252 φ b T = c * D.eval T) ∧
  ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ' : ℕ) (i : A ≤ B) (D D' : ℂ[X]), w060579 B γ' → D.Monic → D'.Monic → w184541 k φ D →
    w184541 k (Subalgebra.inclusion i φ) D' → ∃ η : ℂ[X], η.Monic ∧ D = D' * η ^ 2 ∧ γ' + η.natDegree = γ ∧
      ∀ y ∈ B, aeval φ.1 η * y ∈ A

def v973028 : Prop := ∀ (g k : ℕ) (R : Type) [CommRing R] (C : w569116 R g) (φ : R⸨X⸩), C.v225906 → 0 < k → φ ∈ C.ring →
  w371391 k φ → ∃ χ : R[X], χ.Monic ∧ (∀ y ∈ C.ring, ∃ q : Fin k → R[X],
    aeval φ χ * y = ∑ a, aeval φ (q a) * C.f (2 * g + a)) ∧ ∀ (ρ : R →+* ℂ) (φ' : (C.map ρ).ring)
      (b : Fin k → (C.map ρ).ring) (M : Matrix (Fin k) (Fin k) ℂ[X]), φ'.1 = φ.map ρ → v359387 φ' b →
      (∀ a : Fin k, (C.map ρ).f (2 * g + a) = ∑ a', aeval φ'.1 (M a a') * (b a').1) →
        (χ.map ρ).natDegree = g ∧ ∃ c ≠ (0 : ℂ), M.det = Polynomial.C c * χ.map ρ

def w969463 : Prop := ∀ k m : ℕ, 0 < k → ∃ c ≠ (0 : ℤ), ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) (φ f : A) (h : Fin k → A),
  w060579 A γ → w371391 k φ.1 → w371391 (k + 1) f.1 → (∀ a : Fin k, w371391 (m + a) (h a).1) → ∃ D : ℂ[X], D.Monic ∧
    D.natDegree + 1 = 2 * m + k ∧ ∀ T, (w715738 φ T).ncard = k → v376252 φ h T = c * D.eval T

def w578074 : Prop := ∀ g k d : ℕ, 0 < k → d + 1 = 2 * g + k → ∃ c ≠ (0 : ℤ), ∀ (R : Type) [CommRing R] (C : w569116 R g)
  (φ f : R⸨X⸩), C.v225906 → φ ∈ C.ring → f ∈ C.ring → w371391 k φ → w371391 (k + 1) f → ∃ (e : v167553 k → R) (D : R[X]),
    ∀ (ρ : R →+* ℂ) (φ' f' : (C.map ρ).ring), φ'.1 = φ.map ρ → f'.1 = f.map ρ → ∃ u : w209440 k d, w486150 φ' f' u ∧
      u.1 = ρ ∘ e ∧ D.map ρ = Polynomial.C (c : ℂ) * v730958 u.2

def w414254 : Prop := ∀ g k d : ℕ, 0 < k → ∃ c ≠ (0 : ℂ), ∀ (R : Type) [CommRing R] (C : w569116 R g) (φ f : R⸨X⸩)
  (h : Fin k → R⸨X⸩), C.v225906 → φ ∈ C.ring → f ∈ C.ring → w371391 k φ → w371391 (k + 1) f → (∀ a, h a ∈ C.ring) →
  ∃ (I E : R[X]) (P : Fin k → Fin k → R[X]), ∀ (ρ : R →+* ℂ) (φ' f' : (C.map ρ).ring) (h' : Fin k → (C.map ρ).ring)
    (u : w209440 k d), φ'.1 = φ.map ρ → f'.1 = f.map ρ → (∀ a, (h' a).1 = (h a).map ρ) → w486150 φ' f' u → ∀ T,
      (u.F T).Separable → v376252 φ' h' T = (v730958 u.2).eval T * (c * I.eval₂ ρ T) ^ 2 ∧ E.eval₂ ρ T ≠ 0 ∧
        ∀ x ∈ w715738 φ' T, ∀ a, E.eval₂ ρ T * x (h' a) = ∑ i, (P a i).eval₂ ρ T * x f' ^ (i : ℕ)

def v861911 : Prop := ∀ (g : ℕ) (P : Type) [Nonempty P] (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (C : P → w569116 ℂ g),
  (∀ p, (C p).v225906 ∧ (C p).w658876 = G) → (∀ j w, (fun p => (C p).c j w) ∈ S) → ∃ C₀ : w569116 S g, C₀.v225906 ∧
    ∀ p, C₀.map ((Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom) = C p

def w396321 : Prop := ∀ (g k d : ℕ) (P : Type) (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (C : P → w569116 ℂ g)
  (a : P → Fin k → ℂ) (a' : P → Fin (k + 1) → ℂ), 0 < k → 2 * g ≤ k → d + 1 = 2 * g + k →
  (∀ p, (C p).v225906 ∧ (C p).w658876 = G) → (∀ j w, (fun p => (C p).c j w) ∈ S) → (∀ j, (fun p => a p j) ∈ S) →
  (∀ j, (fun p => a' p j) ∈ S) → ∃ u : P → w209440 k d, (∀ i, (fun p => (u p).1 i) ∈ S) ∧ (∀ i, (fun p => (u p).2 i) ∈ S) ∧
    (fun p => (v730958 (u p).2).discr) ∈ S ∧ ∀ p (φ f : (C p).ring), φ.1 = shift (C p) k (a p) →
      f.1 = shift (C p) (k + 1) (a' p) → ∀ v, w486150 φ f v ↔ v = u p

def w924271 : Prop := ∀ (k d : ℕ) (κ : ℂ) (u : w209440 k d), κ ≠ 0 → 0 < k →
  ((v730958 (u.v563462 κ).2).Separable ↔ (v730958 u.2).Separable) ∧ ((u.v563462 κ).v645707 ↔ u.v645707) ∧
  ∀ (A A' : Subalgebra ℂ ℂ⸨X⸩) (Φ : A ≃ₐ[ℂ] A') (φ f : A) (φ' f' : A'), w371391 k φ.1 → w371391 (k + 1) f.1 →
    Φ φ = κ ^ k • φ' → Φ f = κ ^ (k + 1) • f' → w486150 φ' f' u → w486150 φ f (u.v563462 κ)

def w349048 {k d : ℕ} (u : w209440 k d) (Δ : MvPolynomial (Fin 1) ℂ) : w166840 (ℂ × ℂ) 1 := ⟨u.w482450 univ, fun z _ => z.1, Δ⟩

def v125222 : Prop := ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : B) (u : w209440 k d), w060579 B γ → 0 < k →
  w371391 k φ.1 → w371391 (k + 1) f.1 → v294300 u.1 φ f = 0 → IsIntegrallyClosed B →
  ∃ (Δ : MvPolynomial (Fin 1) ℂ) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), (w349048 u Δ).w169128 ∧ (w349048 u Δ).v957260 = k ∧
    (∀ z ∈ u.w482450 univ, x z φ = z.1 ∧ x z f = z.2) ∧ (∀ y, (∀ z ∈ u.w482450 univ, x z y = 0) → y = 0) ∧
    ∀ h : ℂ × ℂ → ℂ, (∃ y, ∀ z ∈ u.w482450 univ, h z = x z y) ↔
      (w349048 u Δ).w418478 h ∧ ∀ β : ℂ, ∃ r > 0, ∃ M, ∀ z ∈ u.w482450 (ball β r), ‖h z‖ ≤ M

def w735304 : Prop := ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : B) (u : w209440 k d) (D : ℂ[X]) (β : ℂ), w060579 B γ →
  0 < k → w371391 k φ.1 → w371391 (k + 1) f.1 → v294300 u.1 φ f = 0 → IsIntegrallyClosed B → w184541 k φ D →
  u.w744116 β (w715738 φ β).ncard ∧ D.rootMultiplicity β + (w715738 φ β).ncard = k ∧ ∀ x ∈ w715738 φ β, ∀ x' ∈ w715738 φ β, x ≠ x' →
    ∀ (h : Fin k → B), ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w w' : B →ₐ[ℂ] ℂ, w' φ = w φ ∧
      (w φ, w f) ∈ u.w482450 (ball β r \ {β}) ∧ (w' φ, w' f) ∈ u.w482450 (ball β r \ {β}) ∧
      (w' φ, w' f) ∉ connectedComponentIn (u.w482450 (ball β r \ {β})) (w φ, w f) ∧
      ∀ a, ‖w (h a) - x (h a)‖ < ε ∧ ‖w' (h a) - x' (h a)‖ < ε

def w122613 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : A) (u : w209440 k d), w060579 A γ → 0 < k →
  w486150 φ f u → (u.v645707 ↔ IsIntegrallyClosed A) ∧ ((v730958 u.2).Separable → u.w767388) ∧
    (IsIntegrallyClosed A → (∀ β, k ≤ (w715738 φ β).ncard + 1) → u.w767388)

def w615724 : Prop := ∀ (ι V : Type) [AddCommGroup V] [Module ℂ V] (e : Module.Basis ι ℂ V) (K₀ : Subfield ℂ)
  (K₁ : IntermediateField K₀ ℂ) (W : Set V) (s : Finset ι) (i₀ : ι) (a : s → ℂ) (c : ℕ), AlgebraicIndependent K₀ a →
  (∀ w ∈ W, ∀ i, e.repr w i ∈ K₁) → Algebra.trdeg K₀ K₁ < c → c ≤ Module.rank ℂ (V ⧸ Submodule.span ℂ W) →
  Submodule.span ℂ W ⊔ Submodule.span ℂ (e '' s) = ⊤ → e i₀ + ∑ i : s, a i • e i ∉ Submodule.span ℂ W

def v579857 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (φ : A) (b : Fin k → A) (β : ℂ), v359387 φ b →
  IsIntegrallyClosed A → (∀ x x' : A →ₐ[ℂ] ℂ, Module.rank ℂ (A ⧸ RingHom.ker x ^ 3) = 3 ∧
    Module.rank ℂ (A ⧸ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2) = 4) ∧ ((w715738 φ β).ncard + 1 < k → ∃ x x' : A →ₐ[ℂ] ℂ,
      φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 3 ∨ φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2)

def w553688 : Prop := ∀ (g k : ℕ) (C : w569116 ℂ g), C.v225906 → IsIntegrallyClosed C.ring → 2 * g + 6 ≤ k →
  ∃ φ : C.ring, w371391 k φ.1 ∧ ∀ β, k ≤ (w715738 φ β).ncard + 1

def w099034 : Prop := ∀ (g : ℕ) (A : Subalgebra ℂ ℂ[X]), Module.rank ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A) = g →
  {t : ℂ | ∀ y : ℂ[X], (∀ z, y * z ∈ A) → y.eval t = 0}.Subsingleton → ∃ t : ℂ, ∀ j ≥ 2 * g, (X - C t) ^ j ∈ A

def w531101 (A B : Subalgebra ℂ ℂ⸨X⸩) : Set (A →ₐ[ℂ] ℂ) := {x | ∀ y : A, (∀ z ∈ B, y.1 * z ∈ A) → x y = 0}

def w281528 : Prop := ∀ (g k : ℕ) (C : w569116 ℂ g) (B : Subalgebra ℂ ℂ⸨X⸩), C.v225906 → w475692 C.ring B →
  2 * g + 2 ≤ k → ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (φ : C.ring), MvPolynomial.eval a Q ≠ 0 →
    φ.1 = shift C k a → InjOn (fun x => x φ) (w531101 C.ring B)

def w505523 {g k d : ℕ} (C : ℂ → w569116 ℂ g) (a : Fin k → ℂ) (u : ℂ → w209440 k d) : Prop := ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r)) ∧ ∀ s ∈ ball (0 : ℂ) r, (C s).w658876 = (C 0).w658876 ∧
    (C s).v225906 ∧ ∀ φ f : (C s).ring, φ.1 = shift (C s) k a → f.1 = (C s).f (k + 1) → w486150 φ f (u s)

def v249888 : Prop := ∀ (g k d : ℕ) (C : ℂ → w569116 ℂ g) (a : Fin k → ℂ) (u : ℂ → w209440 k d) (β : ℂ) (φ f : (C 0).ring),
  0 < k → 2 * g ≤ k → w505523 C a u → φ.1 = shift (C 0) k a → f.1 = (C 0).f (k + 1) →
  ∃ (b : ℂ × ℂ × ℂ → Fin k → ℂ) (h : Fin k → (C 0).ring), w209440.w012146 u β b ∧
    ∀ w : (C 0).ring →ₐ[ℂ] ℂ, ((u 0).F (w φ)).Separable → ∀ i, b (0, w φ, w f) i = w (h i)

def w498032 : Prop := ∀ (g k d : ℕ) (C : ℂ → w569116 ℂ g) (a : Fin k → ℂ) (u : ℂ → w209440 k d) (B : Subalgebra ℂ ℂ⸨X⸩), 0 < k →
  2 * g ≤ k → d + 1 = 2 * g + k → w505523 C a u → w475692 (C 0).ring B →
  (∀ φ : (C 0).ring, φ.1 = shift (C 0) k a → InjOn (fun x => x φ) (w531101 (C 0).ring B)) → w209440.w519440 u → (C 0).w839332

def w588000 : Prop := ∀ (g k d N : ℕ) (e : ℤ) (C C' : ℂ → w569116 ℂ g) (a : Fin k → ℂ) (y : ℂ → w209440 k d),
  2 * g + 2 ≤ k → d + 1 = 2 * g + k → w887255 C N e C' → ¬ (C' 0).w839332 → (∀ s, (C s).v225906 ∧ (y s).w767388 ∧
    ∀ φ f : (C s).ring, φ.1 = shift (C s) k a → f.1 = (C s).f (k + 1) → w486150 φ f (y s)) →
  ∃ u, w209440.w887255 y N (-e) u ∧ ¬ w209440.w519440 u ∧ ((u 0).v645707 ↔ IsIntegrallyClosed (C' 0).ring)

def w899387 : Prop := ∀ (g k d : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] (C : w569116 R g),
  C.v225906 → C.v374654 → 2 * g + 6 ≤ k → d + 1 = 2 * g + k → ∃ (a : Fin k → ℤ) (h : R), h ≠ 0 ∧ ∀ (ρ : R →+* ℂ)
    (φ f : (C.map ρ).ring) (u : w209440 k d), ρ h ≠ 0 → φ.1 = shift (C.map ρ) k (fun j => a j) → w486150 φ f u → u.w767388

structure w900437 : Prop where
  w019635 : v028199.w899838
  w108954 : v028199.w000456

def w742130 : Prop := w325526 → w223670

def w059762 : Prop := w223670 → w443776 → w042939

def w214733 : Prop := w325526 → v973028

def w326747 : Prop := w443776 → w042939 → w969463

def w769037 : Prop := w325526 → w223670 → w443776 → w042939 → v973028 → w969463 → w578074

def w621213 : Prop := w325526 → w223670 → w443776 → w042939 → v973028 → w969463 → w414254

def w258784 : Prop := w325526 → v861911

def w566644 : Prop := w325526 → w223670 → w443776 → w042939 → w578074 → v861911 → w396321

def w288960 : Prop := v602443 → w443776 → v125222

def w282798 : Prop := v602443 → w900437 → w307671 → w443776 → w042939 → v125222 → w735304

def w850705 : Prop := w223670 → w042939 → w735304 → w122613

def w431482 : Prop := w325526 → w223670 → w443776 → w615724 → v579857 → w553688

def w878989 : Prop := w325526 → w223670 → w443776 → w042939 → w281528

def w295280 : Prop := w325526 → w223670 → w443776 → w042939 → w414254 → v861911 → v249888

def w475883 : Prop := w325526 → w223670 → w042939 → w735304 → w099034 → v249888 → w498032

def w161555 : Prop := w325526 → w223670 → w396321 → w924271 → w122613 → w281528 → w498032 → w588000

def w024539 : Prop := w325526 → w223670 → w042939 → w578074 → w396321 → w122613 →
    w553688 → w899387

def w530263 : Prop := w325526 → w223670 → w396321 → w588000 → w899387 → w279173 →
    w752969

structure w836271 : Prop where
  w357698 : w325526
  w474180 : w443776
  w049599 : w924271
  avoid : w615724
  degenerate : v579857
  w235981 : w099034
  w340082 : w742130
  w670793 : w059762
  lattice : w214733
  leading : w326747
  w547350 : w769037
  w832548 : w621213
  family : w258784
  w551642 : w566644
  w918602 : w288960
  w064923 : w282798
  w173104 : w850705
  w621419 : w431482
  w346957 : w878989
  frames : w295280
  w013419 : w475883
  w361645 : w161555
  w446382 : w024539
  w047851 : w530263

theorem w836271.top (s : w836271) (l : v602443) (e : w900437) (b : w307671) (t : w279173) :
    w752969 := by
  have w340082 := s.w340082 s.w357698
  have w670793 := s.w670793 w340082 s.w474180
  have lattice := s.lattice s.w357698
  have leading := s.leading s.w474180 w670793
  have w547350 := s.w547350 s.w357698 w340082 s.w474180 w670793 lattice leading
  have w832548 := s.w832548 s.w357698 w340082 s.w474180 w670793 lattice leading
  have family := s.family s.w357698
  have w551642 := s.w551642 s.w357698 w340082 s.w474180 w670793 w547350 family
  have w918602 := s.w918602 l s.w474180
  have w064923 := s.w064923 l e b s.w474180 w670793 w918602
  have w173104 := s.w173104 w340082 w670793 w064923
  have w621419 := s.w621419 s.w357698 w340082 s.w474180 s.avoid s.degenerate
  have w346957 := s.w346957 s.w357698 w340082 s.w474180 w670793
  have frames := s.frames s.w357698 w340082 s.w474180 w670793 w832548 family
  have w013419 := s.w013419 s.w357698 w340082 w670793 w064923 s.w235981 frames
  have w361645 := s.w361645 s.w357698 w340082 w551642 s.w049599 w173104 w346957 w013419
  have w446382 := s.w446382 s.w357698 w340082 w670793 w547350 w551642 w173104 w621419
  have w047851 := s.w047851 s.w357698 w340082 w551642 w361645 w446382 t
  exact w047851

end w439130.w705092.w742786
