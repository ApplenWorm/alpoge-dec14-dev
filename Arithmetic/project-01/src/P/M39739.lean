import P.M99354
import P.M82759

noncomputable section

open MvPolynomial Topology w341306 MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped InnerProductSpace ContDiff ComplexOrder

namespace w675311

variable {σ : v088177} {J' : Type}

def w056596.v509967 (J : Type) (ϑ : v512374 σ J') : Prop :=
  w507061 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ v : Fin (σ.r * σ.n + 1) → _, v858917 ϑ G' P y v = 0
def w056596.const (J : Type) (ν : (J' → w704041 σ.N') → w689945 σ ℂ → ℝ) : Prop :=
  w507061 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, ν (G' y') (P y') = ν (G' y) (P y)
def w056596.v791119 (J : Type) (θ : v821188 σ.N' J') (ϑ : v512374 σ J') (ν : (J' → w704041 σ.N') → w689945 σ ℂ → ℝ) : Prop :=
  w507061 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ (j : ℕ) (v₀) (v : Fin j → _),
    ‖v858917 ϑ G' P y (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤ ν (G' y) (P y) * ‖w456816 σ.d' θ G' y v₀‖ * ‖v858917 ϑ G' P y v‖
def w056596.w499379 (J : Type) (ϑ : v512374 σ J') : Prop :=
  w507061 J J' fun p U _ G' P => ∀ y ∈ U, ∃ (m : ℕ) (T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] w807669),
    (∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) ∧ Function.Injective (T y) ∧ ∀ (j : ℕ) (v : Fin j → _),
      ∃ η : (Fin p → ℂ) → Fin m → ℂ, AnalyticAt ℂ η y ∧ ∀ᶠ y' in 𝓝 y, v858917 ϑ G' P y' v = T y' (η y')
def w056596.v761359 (J : Type) (ϑ : v512374 σ J') : Prop :=
  w507061 J J' fun p U _ G' P => ∀ y ∈ U, ∀ (j m : ℕ) (v : Fin m → Fin j → Fin p → ℂ),
    (∀ a v₀, v858917 ϑ G' P y (Fin.cons v₀ (v a) : Fin (j + 1) → _) = 0) → 0 < w923969 (fun a => v858917 ϑ G' P y (v a)) → ∀ w,
      v788731 (fun t => w923969 fun a => v858917 ϑ G' P (y + t • w) (v a)) 0 0
def w056596.first (J : Type) (ϑ : v512374 σ J') : Prop :=
  w507061 J J' fun _ U _ G' P => ∀ y ∈ U, v858917 ϑ G' P y ![] ≠ 0 → ∀ w,
    v788731 (fun t => ‖v858917 ϑ G' P (y + t • w) ![]‖ ^ 2) 0 (-(‖v858917 ϑ G' P y ![w]‖ ^ 2 / ‖v858917 ϑ G' P y ![]‖ ^ 2))
def w056596.v164908 (J : Type) (ϑ : v512374 σ J') : Prop :=
  w507061 J J' fun _ U _ G' P => ∀ y ∈ U, v858917 ϑ G' P y ![] = 0 → ∀ x ∈ v439092 (G' y), ∀ β w,
    (∀ a, w a ∈ v466447 (gen (G' y)) (RingHom.id ℂ) x) → (P y).v489398 (RingHom.id ℂ) β x w = 0
def w056596.v796793 (J : Type) (u u' : ℕ) (ϑ : v512374 σ J') : Prop :=
  ∃ B : ℝ, w507061 J J' fun p U G G' P => ∀ (G₁ : (Fin p → ℂ) → J → w704041 σ.N)
    (g : (Fin p → ℂ) → Matrix (Fin σ.N) (Fin σ.N) ℂ), w505523 σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ v439092 (G₁ y) ↔ (g y).mulVec x ∈ v439092 (G y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 ≤ ρ →
      (∀ m α, ‖(G₁ y m).coeff α‖ ≤ R ∧ ∀ i, ‖(w219778 σ.d G₁ y (v i) m).coeff α‖ ≤ 1) →
      (∀ x ∈ v439092 (G₁ y), ‖x‖ = 1 → ∃ (ι : Fin (σ.N - (σ.n + 1)) → J) (κ : Fin (σ.N - (σ.n + 1)) → Fin σ.N),
        ρ ≤ ‖eval x (v015178 (G₁ y) ι κ)‖) →
      ‖v858917 ϑ G' P y v‖ * ρ ^ (u' * j) ≤ (B * R ^ u) ^ j * ‖v858917 ϑ G' P y ![]‖
def w056596.v479243 (J : Type) (ϑ : v512374 σ J') (ν : (J' → w704041 σ.N') → w689945 σ ℂ → ℝ) : Prop :=
  w507061 J J' fun _ U G G' P => ∀ y ∈ U, ∀ s : ℝ, (∀ x ∈ v439092 (G' y), ∀ β, eval x ((P y).h β) ≠ 0 →
      ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
        (∀ i, (∀ a, w i a ∈ v466447 (gen (G y)) (RingHom.id ℂ) ((P y).v749107 (RingHom.id ℂ) β x i)) ∧
          ∀ S : Fin (σ.n + 1) → Fin σ.N,
            ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖(P y).v749107 (RingHom.id ℂ) β x i‖ ^ (σ.n + 1)) →
        ‖eval x ((P y).u β) / eval x ((P y).h β) *
          ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ s) →
    ‖v858917 ϑ G' P y ![]‖ ^ 2 ≤ ν (G' y) (P y) * s ^ 2
def w056596.v296260 (J : Type) (ϑ : v512374 σ J') : Prop :=
  w507061 J J' fun p U _ G' P => Nonempty (Fin σ.q) →
    ∃ (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
      (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q),
      (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval (x i z) ((P z.1).h (β i)) ≠ 0 ∧
        (∀ᶠ z' in 𝓝 z, x i z' ∈ v439092 (G' z'.1)) ∧
        ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) ∧
      ∀ y ∈ U, ENNReal.ofReal (‖v858917 ϑ G' P y ![]‖ ^ 2) ≤ ∑' i, ∫⁻ z in {z | (y, z) ∈ D i},
        ‖(P y).v489398 (RingHom.id ℂ) (β i) (x i (y, z)) fun a => fderiv ℂ (x i) (y, z) (0, Pi.single a 1)‖ₑ ^ 2

end w675311

namespace w675311.w776185
open w341306.w776185

variable {σ : v088177} {J J' : Type}

def w676138 (p : E (σ.r * σ.n) → E σ.N') (y : E (σ.r * σ.n)) (a : Fin σ.r × Fin σ.n) : E σ.N' := v078156 p y (finProdFinEquiv a)

def w644578 (G' : J' → w704041 σ.N') (P : w689945 σ ℂ) {Z : w990568 (σ.r * σ.n)} (ε : Z.M → w427199 σ.N') (Ω : Z.M → ℂ) : Prop :=
  v256876 (n := σ.r * σ.n) Ω ∧ ∀ (c : w289150 (σ.r * σ.n) Z.M) p x β, w660551 c → w478944 G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
    w229792 Ω c (c x) = P.v489398 (RingHom.id ℂ) β (p (c x)) (w676138 p (c x))
def w224216 (G' : J' → w704041 σ.N') (P : w689945 σ ℂ) {M : Type} (ε : M → w427199 σ.N') (g : w427199 σ.N) (e : Fin σ.r → M → w427199 σ.N) :
    Prop := ∀ x ∈ v439092 G', ∀ β z i, eval x (P.h β) ≠ 0 → ε z = w314679 x → e i z = w314679 (g *ᵥ P.v749107 (RingHom.id ℂ) β x i)

structure v999155 (σ : v088177) (J' : Type) where
  m : ℕ
  𝒢 : w451715 (σ.r * σ.n) (Fin m → ℂ)
  Z : (J' → w704041 σ.N') → w990568 (σ.r * σ.n)
  ε : ∀ G', (Z G').M → w427199 σ.N'
  K : ∀ G', v827334 𝒢 (Z G')
  Ω : ∀ G', w689945 σ ℂ → (Z G').M → ℂ
  e : ∀ G', w689945 σ ℂ → Fin σ.r → (Z G').M → w427199 σ.N
  γ : ∀ G', w689945 σ ℂ → Fin σ.r → (Z G').M → w427199 (σ.r * σ.n)
  θ : v821188 σ.N' J'
  ϑ : v512374 σ J'

def v999155.ν (D : v999155 σ J') (G' : J' → w704041 σ.N') (P : w689945 σ ℂ) : ℝ := √((D.K G').v857391 : ℝ) +
  (σ.N : ℝ) ^ ((σ.n + 1) * σ.r) * |∫ x, (∑ i, D.γ G' P i x).det.re / ((D.Z G').g x).det.re ∂(D.K G').μ|

def v999155.v364617 (D : v999155 σ J') (J : Type) : Prop := ∀ G',
  (∃ (Z' : w990568 (σ.r * σ.n)) (ε' : Z'.M → w427199 σ.N'), v547096 σ.d' G' Z' ε') → v547096 σ.d' G' (D.Z G') (D.ε G') ∧
    (∀ k, (D.K G').v857391 = k → ∃ (b : Fin k → Completion (D.K G').S) (ι : EuclideanSpace ℂ (Fin k × Fin k) →ₗᵢ[ℂ] w807669)
      (ι' : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] w807669), (D.K G').P.w012146 b ∧
      (∀ ξ μ, w473805 σ.d' G' ξ (D.ε G') μ → D.θ G' ξ = ((√(k : ℝ) : ℝ) : ℂ)⁻¹ • ι (v821038 (w718061 b ((D.K G').w076561 μ)))) ∧
      ∀ P (j : ℕ) (ξ : Fin j → _) (μ : Fin j → _), (∀ i, w473805 σ.d' G' (ξ i) (D.ε G') (μ i)) →
        D.ϑ G' P j ξ = ι' (ev ((D.K G').v500975 b (List.ofFn μ) (D.Ω G' P)))) ∧
    ∀ (G : J → w704041 σ.N) P, w039318 G G' P → w644578 G' P (D.ε G') (D.Ω G' P) ∧ w224216 G' P (D.ε G') 1 (D.e G' P) ∧
      ∀ i, w365094 (D.e G' P i) (D.γ G' P i)

def w334738 (q : ∀ (σ : v088177) (J J' : Type) [Fintype J] [Fintype J'] (w925879 : v999155 σ J'), Prop) : Prop :=
  ∀ (σ : v088177) (J J' : Type) [Fintype J] [Fintype J'] (D : v999155 σ J'), D.v364617 J → q σ J J' D

def w755918 (q : ∀ (σ : v088177) (J J' : Type) (_G : J → w704041 σ.N) (w095260 : J' → w704041 σ.N') (_P : w689945 σ ℂ)
    (Z : w990568 (σ.r * σ.n)) (_ε : Z.M → w427199 σ.N'), Prop) : Prop := ∀ (σ : v088177) (J J' : Type) (G : J → w704041 σ.N)
  (G' : J' → w704041 σ.N') (P : w689945 σ ℂ) (Z : w990568 (σ.r * σ.n)) (ε : Z.M → w427199 σ.N'), w039318 G G' P → v547096 σ.d' G' Z ε →
    q σ J J' G G' P Z ε

def w496235 : Prop := ∀ (σ : v088177) (J J' : Type), w675311.w507061 (σ := σ) J J' fun p U _ _ P => ∀ y ∈ U, ∀ x β,
  AnalyticAt ℂ (fun q : E σ.N' × E p => eval q.1 ((P q.2).h β)) (x, y) ∧
  (∀ a : ℂ, a ≠ 0 → eval (a • x) ((P y).h β) = a ^ σ.e * eval x ((P y).h β) ∧
    (P y).v749107 (RingHom.id ℂ) β (a • x) = (P y).v749107 (RingHom.id ℂ) β x) ∧
  (eval x ((P y).h β) ≠ 0 → (∀ i, AnalyticAt ℂ (fun q : E σ.N' × E p => (P q.2).v749107 (RingHom.id ℂ) β q.1 i) (x, y)) ∧
    ∀ w, AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') =>
      (P q.1.2).v489398 (RingHom.id ℂ) β q.1.1 q.2) ((x, y), w))

def w439796 : Prop := w755918 fun σ _ _ _ G' P _ ε => (∃ Ω, w644578 G' P ε Ω) ∧
  (w644578 G' P ε 0 → ∀ x ∈ v439092 G', ∀ β w, (∀ a, w a ∈ v466447 (gen G') (RingHom.id ℂ) x) →
    P.v489398 (RingHom.id ℂ) β x w = 0) ∧
  ∀ (p : E (σ.r * σ.n) → E σ.N') y β, AnalyticAt ℂ p y → eval (p y) (P.h β) ≠ 0 →
    (∀ i, AnalyticAt ℂ (fun z => P.v749107 (RingHom.id ℂ) β (p z) i) y) ∧ P.v489398 (RingHom.id ℂ) β (p y) (w676138 p y) =
      eval (p y) (P.u β) / eval (p y) (P.h β) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        v078156 (fun z => P.v749107 (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det
def w132432 : Prop := w755918 fun σ _ _ _ G' P Z ε => ∀ g : w427199 σ.N, g.det ≠ 0 → (∃ e, w224216 G' P ε g e) ∧
  ∀ e, w224216 G' P ε g e → (∀ i x, ∃ c q, v436660 (e i) c q x) ∧
    ∀ (c : w289150 (σ.r * σ.n) Z.M) p x β i, w660551 c → w478944 G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
      v436660 (e i) c (fun y => g *ᵥ P.v749107 (RingHom.id ℂ) β (p y) i) x

def w134279 : Prop := ∀ (σ : v088177) (J J' : Type), ∃ D : v999155 σ J', D.v364617 J

def w281085 : Prop := w334738 fun σ J J' _ _ D => w675311.w507061 J J' fun p U _ G' P => ∀ (s : E p) (O : Set (E p)) Φ A c₀ c φ Q,
  O ⊆ U → w678736 G' O (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) s Φ A c₀ c φ Q → ∀ q ∈ A, ∃ A', IsOpen A' ∧ q ∈ A' ∧
    A' ⊆ A ∧ ∃ F : E (σ.r * σ.n) × E p → ℂ, ContDiffOn ℝ ∞ F A' ∧
      (∀ q ∈ A', DifferentiableAt ℂ (fun t => F (q.1, t)) q.2) ∧
      ∀ (t : O) y, (y, t.1) ∈ A' → w229792 (D.Ω (G' t) (P t)) (c t) (φ (y, t)) = F (y, t)
def w507662 : Prop := w334738 fun _ J J' _ _ D => w675311.w507061 J J' fun p U _ G' P => ∀ (s : E p) (O : Set (E p)) (hs : s ∈ O)
  (Φ : ∀ t : O, (D.Z (G' s)).M ≃ₜ (D.Z (G' t)).M), O ⊆ U → Φ ⟨s, hs⟩ = Homeomorph.refl _ →
  (∀ x, ∃ A c₀ c φ Q, w678736 G' O (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) s Φ A c₀ c φ Q ∧ x ∈ c₀.source ∧
    (c₀ x, s) ∈ A) →
  ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (D.e (G' s) (P s) i x * D.e (G' t) (P t) i (Φ ⟨t, ht⟩ x)) ≠ 0

def w125679 : Prop := w334738 fun σ J J' _ _ D => w675311.w507061 J J' fun p U _ G' P => ∀ s ∈ U, ∃ O : Set (E p), s ∈ O ∧
  O ⊆ U ∧ ∃ Φ μ', w111623 O (fun t => D.Z (G' t)) (D.Z (G' s)) Φ μ' {fun t => D.Ω (G' t) (P t)} ∧
    (∀ t ∈ O, ∀ v μ, w473805 σ.d' (G' t) (w219778 σ.d' G' t v) (D.ε (G' t)) μ → w148085 (μ' t v - μ)) ∧
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (D.e (G' s) (P s) i x * D.e (G' t) (P t) i (Φ ⟨t, ht⟩ x)) ≠ 0
def w014990 : Prop := w334738 fun σ J J' _ _ D => w675311.w507061 J J' fun p U _ G' P => ∀ s ∈ U, ∃ (k : ℕ) (O : Set (E p))
  (θ' : E p → E p →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (x : E p → Fin k → ℂ), s ∈ O ∧
    w467075 (σ.r * σ.n) k O θ' (fun _ => {x}) ∧ ∀ t ∈ O, (D.K (G' t)).v857391 = k ∧
      (∀ v, ‖v821038 (θ' t v)‖ = √(k : ℝ) * ‖w456816 σ.d' D.θ G' t v‖) ∧ ∃ ι' : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] w807669,
        ∀ (j : ℕ) (v : Fin j → E p), v858917 D.ϑ G' P t v = ι' (ev ((List.ofFn fun i => θ' t (v i)).prod *ᵥ x t))

def w206557 : Prop := w334738 fun _ J J' _ _ D => w675311.w507061 J J' fun _ U _ G' P => ∀ y ∈ U,
  Continuous (fun x => ‖D.Ω (G' y) (P y) x‖ ^ 2 / ((D.Z (G' y)).g x).det.re) ∧ ‖v858917 D.ϑ G' P y ![]‖ ^ 2 =
    ∫ x, ‖D.Ω (G' y) (P y) x‖ ^ 2 / ((D.Z (G' y)).g x).det.re ∂(D.K (G' y)).μ

def w656071 : Prop := ∀ (σ : v088177) (J J' : Type) [Fintype J'], w675311.w507061 (σ := σ) J J' fun p U _ G' P =>
  Nonempty (Fin σ.q) → ∃ (Q : ℕ → E (σ.r * σ.n) × E p → E σ.N') (β : ℕ → Fin σ.q) (A : ℕ → Set (E (σ.r * σ.n) × E p)),
    (∀ i, MeasurableSet (A i) ∧ (∃ Ω D O l L, w127666 G' Ω D O l L (Q i) ∧ O ⊆ U ∧ A i ⊆ D ×ˢ O) ∧ ∀ z ∈ A i,
      eval (Q i z) ((P z.2).h (β i)) ≠ 0 ∧ ∀ i', ∀ z' ∈ A i', ∀ a : ℂ, z'.2 = z.2 → Q i' z' = a • Q i z → i' = i ∧ z' = z) ∧
    ∀ t ∈ U, ∀ x ∈ v439092 (G' t), ∃ i y, ∃ a : ℂ, (y, t) ∈ A i ∧ x = a • Q i (y, t)

def w185333 : Prop := w755918 fun σ J _ G G' P Z ε => ∀ (G₁ : J → w704041 σ.N) (X : w990568 σ.n) (ε₁ : X.M → w427199 σ.N) (g : w427199 σ.N) Ω,
  v547096 σ.d G₁ X ε₁ → g.det ≠ 0 → (∀ x, x ∈ v439092 G₁ ↔ g *ᵥ x ∈ v439092 G) → w644578 G' P ε Ω →
    ∃ ψ : Fin σ.r → Z.M → X.M, w224216 G' P ε g⁻¹ (fun i z => ε₁ (ψ i z)) ∧ w863118 ψ Ω

def push {p : ℕ} (P : E p → w689945 σ ℂ) (g : E p → w427199 σ.N) (β : Fin σ.q) (i : Fin σ.r) (q : E σ.N' × E p) : E σ.N :=
  (g q.2)⁻¹ *ᵥ (P q.2).v749107 (RingHom.id ℂ) β q.1 i

def w698218 {N : ℕ} (G ξ : J → w704041 N) (x ν : E N) : Prop :=
  x ∈ v439092 G ∧ (∀ j, w327731 G x ν j + eval x (ξ j) = 0) ∧ ∀ w, w327731 G x w = 0 → w815918 x ν w = 0

def w603452 (q : ∀ (σ : v088177) (Z : w990568 (σ.r * σ.n)) (X : w990568 σ.n) (w523038 : Fin σ.r → Z.M → X.M)
    (_μ : Z.M → E (σ.r * σ.n) →L[ℝ] E (σ.r * σ.n)) (w275265 : X.M → E σ.n →L[ℝ] E σ.n)
    (w566556 : (Fin σ.r → Z.M → E σ.n) → Prop), Prop) : Prop :=
  ∀ (σ : v088177) (J J' : Type) [Fintype J] [Fintype J'], w675311.w507061 (σ := σ) J J' fun p U G G' P =>
  ∀ (G₁ : E p → J → w704041 σ.N) (g : E p → w427199 σ.N), w675311.w505523 σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ v439092 (G₁ y) ↔ g y *ᵥ x ∈ v439092 (G y)) → ∀ y ∈ U,
    ∀ (Z : w990568 (σ.r * σ.n)) (ε : Z.M → w427199 σ.N') (X : w990568 σ.n) (ε₁ : X.M → w427199 σ.N) (ψ : Fin σ.r → Z.M → X.M) v μ ν,
      v547096 σ.d' (G' y) Z ε → v547096 σ.d (G₁ y) X ε₁ → w224216 (G' y) (P y) ε (g y)⁻¹ (fun i z => ε₁ (ψ i z)) →
      (∀ i, Continuous (ψ i)) → w473805 σ.d' (G' y) (w219778 σ.d' G' y v) ε μ → w473805 σ.d (G₁ y) (w219778 σ.d G₁ y v) ε₁ ν →
      q σ Z X ψ μ ν fun w => ∀ z i x η β (c' : w289150 σ.n X.M) p₁ (s : ℂ), ε z = w314679 x →
        w698218 (G' y) (w219778 σ.d' G' y v) x η → eval x ((P y).h β) ≠ 0 → w660551 c' → w478944 (G₁ y) ε₁ c' p₁ (ψ i z) →
        push P g β i (x, y) = s • p₁ (c' (ψ i z)) → w255332 c' (c' (ψ i z)) (w i z) =
          w142141 p₁ (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c' (ψ i z))

def w208993 : Prop := ∀ (σ : v088177) (J J' : Type) [Fintype J] [Fintype J'], w675311.w507061 (σ := σ) J J' fun p U G G' P =>
  ∀ (G₁ : E p → J → w704041 σ.N) (g : E p → w427199 σ.N), w675311.w505523 σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ v439092 (G₁ y) ↔ g y *ᵥ x ∈ v439092 (G y)) → ∀ y ∈ U, ∀ x ∈ v439092 (G' y), ∀ β i,
      eval x ((P y).h β) ≠ 0 → AnalyticAt ℂ (push P g β i) (x, y) ∧ push P g β i (x, y) ∈ v439092 (G₁ y) ∧ ∀ v η,
        (∀ j, w327731 (G' y) x η j + eval x (w219778 σ.d' G' y v j) = 0) →
        (∀ j, w327731 (G₁ y) (push P g β i (x, y)) (fderiv ℂ (push P g β i) (x, y) (η, v)) j +
          eval (push P g β i (x, y)) (w219778 σ.d G₁ y v j) = 0) ∧
        ∀ β' (a b : ℂ), a ≠ 0 → eval (a • x) ((P y).h β') ≠ 0 → ∃ a' b' : ℂ,
          push P g β' i (a • x, y) = a' • push P g β i (x, y) ∧ fderiv ℂ (push P g β' i) (a • x, y) (a • η + b • x, v) =
            a' • fderiv ℂ (push P g β i) (x, y) (η, v) + b' • push P g β i (x, y)
def w598930 : Prop := w603452 fun _ _ _ _ _ _ H => ∃ w, H w
def w590407 : Prop := w603452 fun _ _ _ ψ μ ν _ => w455481 ψ μ ν

structure w248145 : Prop extends w042025 where
  (w752523 : w496235) (w970999 : w439796) (w749787 : w132432) (w700015 : w125679) (w284653 : w014990) (w276141 : w206557) (w027281 : w656071) (w038967 : w185333) (w999878 : w590407)

structure w599300 : Prop where
  w752523 : w496235
  w970999 : w042025 → w439796
  w749787 : w042025 → w439796 → w132432
  w778720 : w042025 → w439796 → w132432 → w134279
  w322304 : w042025 → w496235 → w281085
  w685948 : w042025 → w496235 → w507662
  w700015 : w042025 → w281085 → w507662 → w125679
  w284653 : w042025 → w125679 → w014990
  w276141 : w042025 → w206557
  w027281 : w042025 → w496235 → w656071
  w038967 : w042025 → w439796 → w132432 → w185333
  w999878 : w042025 → w496235 → w208993
  w621919 : w042025 → w208993 → w598930
  w966159 : w042025 → w208993 → w598930 → w590407
  w341589 : w248145 → w334738 fun _ J _ _ _ D => w056596.v509967 J D.ϑ ∧ w056596.v791119 J D.θ D.ϑ D.ν ∧ w056596.w499379 J D.ϑ
  w222120 : w248145 → w334738 fun _ J _ _ _ D => w056596.v761359 J D.ϑ ∧ w056596.first J D.ϑ
  w444335 : w248145 → w334738 fun _ J _ _ _ D => w056596.const J D.ν ∧ w056596.v164908 J D.ϑ
  w387822 : w248145 → w334738 fun _ J _ _ _ D => w056596.v479243 J D.ϑ D.ν
  w980207 : w248145 → w334738 fun _ J _ _ _ D => w056596.v296260 J D.ϑ
  w413045 : w248145 → ∀ N n d : ℕ, ∃ u u' : ℕ, w334738 fun σ J _ _ _ D => σ.N = N → σ.n = n → σ.d = d → w056596.v796793 J u u' D.ϑ

theorem w599300.w573381 (R : w599300) (o : w042025) (tm : w668057) : w675311.w983438 := by
  have w617143 := R.w970999 o
  have w020316 := R.w749787 o w617143
  have w574720 := R.w700015 o (R.w322304 o R.w752523) (R.w685948 o R.w752523)
  have w513169 := R.w999878 o R.w752523
  have q : w248145 := ⟨o, R.w752523, w617143, w020316, w574720, R.w284653 o w574720, R.w276141 o, R.w027281 o R.w752523, R.w038967 o w617143 w020316, R.w966159 o w513169 (R.w621919 o w513169)⟩
  intro N n d
  obtain ⟨u, u', hl⟩ := R.w413045 q N n d
  refine ⟨u, u', fun σ J J' _ _ hN hn hd => ?_⟩
  obtain ⟨D, hD⟩ := R.w778720 o w617143 w020316 σ J J'
  obtain ⟨κ, hκ⟩ := tm (σ.r * σ.n) σ.N' σ.d' J' D.θ ⟨D.m, D.𝒢, D.Z, D.ε, D.K, fun G' hG => ⟨(hD G' hG).1, fun k hk =>
    let ⟨b, ι, _, h1, h2, _⟩ := (hD G' hG).2.1 k hk; ⟨b, ι, h1, h2⟩⟩⟩ 0 0
  have a := R.w341589 q σ J J' D hD
  have b := R.w222120 q σ J J' D hD
  have e := R.w444335 q σ J J' D hD
  exact ⟨κ, D.θ, D.ϑ, D.ν, hκ, a.1, e.1, a.2.1, a.2.2, b.1, b.2, e.2, hl σ J J' D hD hN hn hd, R.w387822 q σ J J' D hD,
    R.w980207 q σ J J' D hD⟩

end w675311.w776185
