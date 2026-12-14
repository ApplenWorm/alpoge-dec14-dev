import P.M94713

noncomputable section

open MvPolynomial Topology w341306 MeasureTheory
open Filter hiding map
open scoped InnerProductSpace

namespace w675311

structure v088177 where
  (N n d N' d' r q e : ℕ)
  l : Fin q → Fin r → Fin N
  S : Fin q → Fin r → Fin n → Fin N

structure w689945 (σ : v088177) (A : Type) [CommRing A] where
  h : Fin σ.q → v288669 σ.N' A
  u : Fin σ.q → v288669 σ.N' A
  ψ : Fin σ.q → Fin σ.r → Fin σ.N → v288669 σ.N' A

variable {σ : v088177} {A J J' : Type} [CommRing A] {p : ℕ}

def w689945.w910061 {B : Type} [CommRing B] (φ : A →+* B) (P : w689945 σ A) : w689945 σ B :=
  ⟨fun β => map φ (P.h β), fun β => map φ (P.u β), fun β i j => map φ (P.ψ β i j)⟩

def w689945.v749107 (P : w689945 σ A) {k : Type} [Field k] (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k) (i : Fin σ.r) :
    Fin σ.N → k := fun j => eval₂ φ x (P.ψ β i j) / eval₂ φ x (P.h β)

def w689945.v489398 (P : w689945 σ A) {k : Type} [Field k] (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k)
    (w : Fin σ.r × Fin σ.n → Fin σ.N' → k) : k := eval₂ φ x (P.u β) / eval₂ φ x (P.h β) *
  (Matrix.of fun a b : Fin σ.r × Fin σ.n => ∑ m, eval₂ φ x (P.h β * pderiv m (P.ψ β b.1 (σ.S β b.1 b.2)) -
    P.ψ β b.1 (σ.S β b.1 b.2) * pderiv m (P.h β)) / eval₂ φ x (P.h β) ^ 2 * w a m).det

structure w039318 (G : J → v288669 σ.N A) (G' : J' → v288669 σ.N' A) (P : w689945 σ A) : Prop where
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  w715738 : ∀ (k : Type) [Field k] (φ : A →+* k) x, w662836 (gen G') φ x → (∃ β, eval₂ φ x (P.h β) ≠ 0) ∧
    ∀ β, eval₂ φ x (P.h β) ≠ 0 → (∀ i, w662836 (gen G) φ (P.v749107 φ β x i)) ∧ ∀ β', eval₂ φ x (P.h β') ≠ 0 →
      (∀ i, ∃ t : k, P.v749107 φ β' x i = t • P.v749107 φ β x i) ∧
        ∀ w, (∀ a, w a ∈ v466447 (gen G') φ x) → P.v489398 φ β' x w = P.v489398 φ β x w

structure v372544 (U : Set (Fin p → ℂ)) (G : (Fin p → ℂ) → J → w704041 σ.N) (G' : (Fin p → ℂ) → J' → w704041 σ.N')
    (P : (Fin p → ℂ) → w689945 σ ℂ) : Prop where
  base : w505523 σ.n σ.d 0 0 U G
  top : w505523 (σ.r * σ.n) σ.d' 0 0 U G'
  holo : ∀ β, w577132 U (fun y => (P y).h β) ∧ w577132 U (fun y => (P y).u β) ∧ ∀ i j, w577132 U fun y => (P y).ψ β i j
  patch : ∀ y ∈ U, w039318 (G y) (G' y) (P y)

abbrev v512374 (σ : v088177) (J' : Type) : Type :=
  (J' → w704041 σ.N') → w689945 σ ℂ → ∀ j : ℕ, MultilinearMap ℂ (fun _ : Fin j => J' → w704041 σ.N') w807669

def v858917 (ϑ : v512374 σ J') (G' : (Fin p → ℂ) → J' → w704041 σ.N') (P : (Fin p → ℂ) → w689945 σ ℂ) (y : Fin p → ℂ) {j : ℕ}
    (v : Fin j → Fin p → ℂ) : w807669 := ϑ (G' y) (P y) j fun i => w219778 σ.d' G' y (v i)

def w507061 (J J' : Type) (Q : ∀ (p : ℕ) (_ : Set (Fin p → ℂ)) (_ : (Fin p → ℂ) → J → w704041 σ.N)
    (_ : (Fin p → ℂ) → J' → w704041 σ.N') (_ : (Fin p → ℂ) → w689945 σ ℂ), Prop) : Prop :=
  ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G G' P, v372544 U G G' P → Q p U G G' P

structure w146806 (J : Type) (u u' : ℕ) (θ : v821188 σ.N' J') (ϑ : v512374 σ J') (ν : (J' → w704041 σ.N') → w689945 σ ℂ → ℝ) : Prop where
  nil : w507061 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ v : Fin (σ.r * σ.n + 1) → _, v858917 ϑ G' P y v = 0
  const : w507061 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, ν (G' y') (P y') = ν (G' y) (P y)
  step : w507061 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ (j : ℕ) (v₀) (v : Fin j → _),
    ‖v858917 ϑ G' P y (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤ ν (G' y) (P y) * ‖w456816 σ.d' θ G' y v₀‖ * ‖v858917 ϑ G' P y v‖
  w499379 : w507061 J J' fun p U _ G' P => ∀ y ∈ U, ∃ (m : ℕ) (T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] w807669),
    (∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) ∧ Function.Injective (T y) ∧ ∀ (j : ℕ) (v : Fin j → _),
      ∃ η : (Fin p → ℂ) → Fin m → ℂ, AnalyticAt ℂ η y ∧ ∀ᶠ y' in 𝓝 y, v858917 ϑ G' P y' v = T y' (η y')
  last : w507061 J J' fun p U _ G' P => ∀ y ∈ U, ∀ (j m : ℕ) (v : Fin m → Fin j → Fin p → ℂ),
    (∀ a v₀, v858917 ϑ G' P y (Fin.cons v₀ (v a) : Fin (j + 1) → _) = 0) → 0 < w923969 (fun a => v858917 ϑ G' P y (v a)) → ∀ w,
      v788731 (fun t => w923969 fun a => v858917 ϑ G' P (y + t • w) (v a)) 0 0
  first : w507061 J J' fun _ U _ G' P => ∀ y ∈ U, v858917 ϑ G' P y ![] ≠ 0 → ∀ w,
    v788731 (fun t => ‖v858917 ϑ G' P (y + t • w) ![]‖ ^ 2) 0 (-(‖v858917 ϑ G' P y ![w]‖ ^ 2 / ‖v858917 ϑ G' P y ![]‖ ^ 2))
  ne : w507061 J J' fun _ U _ G' P => ∀ y ∈ U, v858917 ϑ G' P y ![] = 0 → ∀ x ∈ v439092 (G' y), ∀ β w,
    (∀ a, w a ∈ v466447 (gen (G' y)) (RingHom.id ℂ) x) → (P y).v489398 (RingHom.id ℂ) β x w = 0
  link : ∃ B : ℝ, w507061 J J' fun p U G G' P => ∀ (G₁ : (Fin p → ℂ) → J → w704041 σ.N)
    (g : (Fin p → ℂ) → Matrix (Fin σ.N) (Fin σ.N) ℂ), w505523 σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ v439092 (G₁ y) ↔ (g y).mulVec x ∈ v439092 (G y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 ≤ ρ →
      (∀ m α, ‖(G₁ y m).coeff α‖ ≤ R ∧ ∀ i, ‖(w219778 σ.d G₁ y (v i) m).coeff α‖ ≤ 1) →
      (∀ x ∈ v439092 (G₁ y), ‖x‖ = 1 → ∃ (ι : Fin (σ.N - (σ.n + 1)) → J) (κ : Fin (σ.N - (σ.n + 1)) → Fin σ.N),
        ρ ≤ ‖eval x (v015178 (G₁ y) ι κ)‖) →
      ‖v858917 ϑ G' P y v‖ * ρ ^ (u' * j) ≤ (B * R ^ u) ^ j * ‖v858917 ϑ G' P y ![]‖
  sup : w507061 J J' fun _ U G G' P => ∀ y ∈ U, ∀ s : ℝ, (∀ x ∈ v439092 (G' y), ∀ β, eval x ((P y).h β) ≠ 0 →
      ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
        (∀ i, (∀ a, w i a ∈ v466447 (gen (G y)) (RingHom.id ℂ) ((P y).v749107 (RingHom.id ℂ) β x i)) ∧
          ∀ S : Fin (σ.n + 1) → Fin σ.N,
            ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖(P y).v749107 (RingHom.id ℂ) β x i‖ ^ (σ.n + 1)) →
        ‖eval x ((P y).u β) / eval x ((P y).h β) *
          ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ s) →
    ‖v858917 ϑ G' P y ![]‖ ^ 2 ≤ ν (G' y) (P y) * s ^ 2
  mass : w507061 J J' fun p U _ G' P => Nonempty (Fin σ.q) →
    ∃ (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
      (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q),
      (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval (x i z) ((P z.1).h (β i)) ≠ 0 ∧
        (∀ᶠ z' in 𝓝 z, x i z' ∈ v439092 (G' z'.1)) ∧
        ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) ∧
      ∀ y ∈ U, ENNReal.ofReal (‖v858917 ϑ G' P y ![]‖ ^ 2) ≤ ∑' i, ∫⁻ z in {z | (y, z) ∈ D i},
        ‖(P y).v489398 (RingHom.id ℂ) (β i) (x i (y, z)) fun a => fderiv ℂ (x i) (y, z) (0, Pi.single a 1)‖ₑ ^ 2

def w983438 : Prop := ∀ N n d : ℕ, ∃ u u' : ℕ, ∀ (σ : v088177) (J J' : Type) [Fintype J] [Fintype J'], σ.N = N → σ.n = n →
  σ.d = d → ∃ (c : ℝ) (θ : v821188 σ.N' J') (ϑ : v512374 σ J') (ν : (J' → w704041 σ.N') → w689945 σ ℂ → ℝ),
    w869881 (σ.r * σ.n) σ.d' 0 0 c θ ∧ w146806 J u u' θ ϑ ν

end w675311
