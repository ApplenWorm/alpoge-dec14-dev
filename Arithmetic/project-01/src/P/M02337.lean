import P.M83125
import P.M63090

noncomputable section

open MvPolynomial Filter Topology MeasureTheory Matrix
open scoped InnerProductSpace

namespace w341306.w776185

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def size (F : w704041 n) : ℝ := ∑ α ∈ F.support, ‖F.coeff α‖

def w428741 (F : w704041 n) : Prop := ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i F) = 0) → x = 0

def w064238 : Prop := ∀ n d : ℕ, (∀ (F G : w704041 n) (a : ℂ) α, ‖F.coeff α‖ ≤ size F ∧ size (F + G) ≤ size F + size G ∧
    size (a • F) = ‖a‖ * size F) ∧
  (∃ s : Finset (Fin n →₀ ℕ), (∀ α ∈ s, (monomial α (1 : ℂ)).IsHomogeneous d) ∧ ∀ F : w704041 n, F.IsHomogeneous d →
    F = ∑ α ∈ s, F.coeff α • monomial α (1 : ℂ) ∧ size F = ∑ α ∈ s, ‖F.coeff α‖) ∧
  (∀ (T : Type) (l : Filter T) (Φ : T → w704041 n) (F : w704041 n), F.IsHomogeneous d → (∀ᶠ t in l, (Φ t).IsHomogeneous d) →
    (w714145 d l Φ F ↔ Tendsto (fun t => size (Φ t - F)) l (𝓝 0))) ∧
  ∀ (Φ : ℂ → w704041 n) (t₀ : ℂ), w214054 d Φ t₀ → w714145 d (𝓝 t₀) Φ (Φ t₀) ∧ (∃ η : ℂ → w704041 n, w214054 d η t₀ ∧
    ∀ᶠ t in 𝓝 t₀, w398064 Φ (η t) t) ∧ ∀ η, w398064 Φ η t₀ → η.IsHomogeneous d ∧
      ∃ C : ℝ, ∀ᶠ t in 𝓝 t₀, size (Φ t - Φ t₀ - (t - t₀) • η) ≤ C * ‖t - t₀‖ ^ 2

def v330102 : Prop := ∀ (n d : ℕ) (B₀ : w704041 n →ₗ[ℂ] ℂ) (B₁ : w704041 n →ₗ[ℂ] w704041 n →ₗ[ℂ] ℂ)
  (B₂ : w704041 n →ₗ[ℂ] w704041 n →ₗ[ℂ] w704041 n →ₗ[ℂ] ℂ), (∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ξ : w704041 n, ζ.IsHomogeneous d → ξ.IsHomogeneous d →
    ‖B₀ ξ‖ ≤ C * size ξ ∧ ‖B₁ ζ ξ‖ ≤ C * size ζ * size ξ ∧ ‖B₂ ζ ζ ξ‖ ≤ C * size ζ ^ 2 * size ξ) ∧
  ∀ (ζ ξ : ℂ → w704041 n) (t₀ : ℂ), w214054 d ζ t₀ → w214054 d ξ t₀ →
    AnalyticAt ℂ (fun t => B₀ (ξ t) + B₁ (ζ t) (ξ t) + B₂ (ζ t) (ζ t) (ξ t)) t₀

def w838211 : Prop := ∀ (n d : ℕ) (F : w704041 n), 1 ≤ d → F.IsHomogeneous d → (w209013 F ↔ w428741 F) ∧
  (w428741 F → ∀ i, ∃ N : ℕ, (X i : w704041 n) ^ N ∈ Ideal.span (Set.range fun j => pderiv j F))

def w296456 : Prop := ∀ (n d : ℕ) (F : w704041 n), 1 ≤ d → w232148 d F → ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ ζ : w704041 n,
  ζ.IsHomogeneous d → size ζ < δ → w232148 d (F + ζ) ∧
    ∀ x : Fin n → ℂ, ε * ‖x‖ ^ (d - 1) * ‖x‖ ≤ ‖fun i => eval x (pderiv i (F + ζ))‖ * ‖x‖

def w819484 : Prop := ∀ (n d : ℕ) (r : w704041 n → ℕ), 1 ≤ d → (∀ F, w232148 d F → ∃ δ > (0 : ℝ), ∀ ζ : w704041 n,
  ζ.IsHomogeneous d → size ζ < δ → r (F + ζ) = r F) → ∀ F G, w232148 d F → w232148 d G → r F = r G

def w024822 : Prop := ∀ (A : Type) [CommRing A] (n d : ℕ) (g g' : Matrix (Fin n) (Fin n) A)
  (F : MvPolynomial (Fin n) A), subst 1 F = F ∧ subst g (subst g' F) = subst (g' * g) F ∧
  (F.IsHomogeneous d → (subst g F).IsHomogeneous d) ∧ (IsUnit g → w209013 F → w209013 (subst g F)) ∧
  (∀ j, pderiv j (subst g F) = ∑ i, g i j • subst g (pderiv i F)) ∧ (∀ x, eval x (subst g F) = eval (g *ᵥ x) F) ∧
  ∀ (B : Type) [CommRing B] (φ : A →+* B), map φ (subst g F) = subst (g.map φ) (map φ F)

def w924852 : Prop := ∀ n d : ℕ, (∀ (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → w704041 n) (t₀ : ℂ),
    (∀ i j, AnalyticAt ℂ (fun t => g t i j) t₀) → w214054 d Φ t₀ → w214054 d (fun t => subst (g t) (Φ t)) t₀) ∧
  (∀ (T : Type) (l : Filter T) (g : T → Matrix (Fin n) (Fin n) ℂ) (g₀ : Matrix (Fin n) (Fin n) ℂ) (Φ : T → w704041 n)
    (F : w704041 n), Tendsto g l (𝓝 g₀) → w714145 d l Φ F → w714145 d l (fun t => subst (g t) (Φ t)) (subst g₀ F)) ∧
  ∀ (g Y : Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → w704041 n) (η : w704041 n) (t₀ : ℂ), w214054 d Φ t₀ → w398064 Φ η t₀ →
    w398064 (fun t => subst g (Φ t)) (subst g η) t₀ ∧
    w398064 (fun t => subst (1 + (t - t₀) • Y) (Φ t)) (η + ∑ i, ∑ j, Y i j • (X j * pderiv i (Φ t₀))) t₀

def v688080 : Prop := ∀ (n d : ℕ) (F g : w704041 n), 2 ≤ d → w232148 d F → g.totalDegree ≤ d - 1 →
  ∃ C ≥ (0 : ℝ), ∀ x, ‖eval x g‖ ^ 2 ≤ C * ∑ i, ‖eval x (pderiv i F)‖ ^ 2 + C

def w063982 : Prop := ∀ (σ R : Type) [Ring R] [Algebra ℂ R] (z : σ → R), (∀ i j, Commute (z i) (z j)) →
  ∃ φ : MvPolynomial σ ℂ →ₐ[ℂ] R, ∀ i, φ (X i) = z i

variable (n S) in
structure v827334 where
  (c c' e e' : Fin n ⊕ Fin n → Module.End ℂ S)
  π : ℕ → Module.End ℂ S
  m : w704041 n →ₐ[ℂ] Module.End ℂ S
  m' : w704041 n → Module.End ℂ S
  w : S
  l : S →ₗ[ℂ] ℂ
  alg : w684124 c c' π
  top : w738401 c c' π
  w172687 : w631000 c
  w133764 : w799406 e e'
  w382967 : ∀ i j, Commute (e i) (c j) ∧ Commute (e i) (c' j) ∧ Commute (e' i) (c j) ∧ Commute (e' i) (c' j)
  w593980 : ∀ i, m (X i) = c' (.inl i) + c (.inr i)
  w818296 : ∀ g, v393366 (m g) (m' g)
  w644704 : ∀ i, c i w = 0
  e_w : ∀ i, e (.inr i) w = 0
  w421816 : l w = 1
  w715953 : ∀ i u, l (e (.inl i) u) = 0
  w548963 : ∀ i u, l (c (.inr i) u) = l (c' (.inl i) u)

namespace v827334
variable (M : v827334 n S)

def p (i : Fin n) : Module.End ℂ S := (1 / 2 : ℂ) • (M.c (.inl i) - M.c' (.inr i))
def p' (i : Fin n) : Module.End ℂ S := (1 / 2 : ℂ) • (M.c' (.inl i) - M.c (.inr i))
def A (ζ : w704041 n) : Module.End ℂ S := ∑ i, M.e (.inl i) * M.m (pderiv i ζ)
def A' (ζ : w704041 n) : Module.End ℂ S := ∑ i, M.e' (.inl i) * M.m' (pderiv i ζ)
def D (F : w704041 n) : Module.End ℂ S := M.A F - ∑ i, M.e (.inr i) * M.p' i
def D' (F : w704041 n) : Module.End ℂ S := M.A' F - ∑ i, M.e' (.inr i) * M.p i
def P (F : w704041 n) : Module.End ℂ S := ∑ i, M.e (.inl i) * M.p i + ∑ i, M.e (.inr i) * M.m' (pderiv i F)
def P' (F : w704041 n) : Module.End ℂ S := ∑ i, M.e' (.inl i) * M.p' i + ∑ i, M.e' (.inr i) * M.m (pderiv i F)

structure w725893 : Prop where
  w521627 : ∀ i, v393366 (M.p i) (M.p' i)
  add' : ∀ g h, M.m' (g + h) = M.m' g + M.m' h
  w687812 : ∀ (a : ℂ) g, M.m' (a • g) = starRingEnd ℂ a • M.m' g
  mul' : ∀ g h, M.m' (g * h) = M.m' g * M.m' h
  one' : M.m' 1 = 1
  X' : ∀ i, M.m' (X i) = M.c (.inl i) + M.c' (.inr i)
  mm : ∀ g h, Commute (M.m g) (M.m h) ∧ Commute (M.m g) (M.m' h) ∧ Commute (M.m' g) (M.m' h)
  cm : ∀ i g, M.c (.inl i) * M.m g - M.m g * M.c (.inl i) = M.m (pderiv i g) ∧ Commute (M.c (.inr i)) (M.m g) ∧
    Commute (M.c' (.inl i)) (M.m g) ∧ M.m g * M.c' (.inr i) - M.c' (.inr i) * M.m g = M.m (pderiv i g)
  w738687 : ∀ i g, M.c (.inr i) * M.m' g - M.m' g * M.c (.inr i) = M.m' (pderiv i g) ∧ Commute (M.c (.inl i)) (M.m' g) ∧
    Commute (M.c' (.inr i)) (M.m' g) ∧ M.m' g * M.c' (.inl i) - M.c' (.inl i) * M.m' g = M.m' (pderiv i g)
  pm : ∀ i g, M.p i * M.m g - M.m g * M.p i = M.m (pderiv i g) ∧ Commute (M.p' i) (M.m g) ∧
    Commute (M.p i) (M.m' g) ∧ M.m' g * M.p' i - M.p' i * M.m' g = M.m' (pderiv i g)
  pp : ∀ i j, Commute (M.p i) (M.p j) ∧ Commute (M.p i) (M.p' j) ∧ Commute (M.p' i) (M.p' j)
  em : ∀ s g, Commute (M.e s) (M.m g) ∧ Commute (M.e s) (M.m' g) ∧ Commute (M.e' s) (M.m g) ∧ Commute (M.e' s) (M.m' g)
  f670928 : ∀ s i, Commute (M.e s) (M.p i) ∧ Commute (M.e s) (M.p' i) ∧ Commute (M.e' s) (M.p i) ∧ Commute (M.e' s) (M.p' i)
  enorm : ∀ s u, ‖M.e s u‖ ≤ ‖u‖ ∧ ‖M.e' s u‖ ≤ ‖u‖
  w901410 : ∀ g u, ‖M.m' g u‖ = ‖M.m g u‖
  w103188 : ∀ i u, ‖M.p' i u‖ = ‖M.p i u‖

def v702672 (d : ℕ) (F : w704041 n) : Prop :=
  (∀ g : w704041 n, g.totalDegree ≤ d - 1 → ∃ C, ∀ u, ‖M.m g u‖ ≤ C * w687516 (M.D F) (M.D' F) u) ∧
    ∀ i, ∃ C, ∀ u, ‖M.p i u‖ ≤ C * w687516 (M.D F) (M.D' F) u

end v827334

def w434178 (Q : ∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S], v827334 n S → Prop) : Prop :=
  ∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (M : v827334 n S), Q n S M

def w016441 : Prop := ∀ n : ℕ, ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S),
  Nonempty (v827334 n S)

def v602443 : Prop := w434178 fun _ _ _ _ M => M.w725893

def v917016 : Prop := w434178 fun n _ _ _ M => ∀ F : w704041 n, ∀ L, L = ∑ i, M.p' i * M.p i +
    ∑ i, M.m' (pderiv i F) * M.m (pderiv i F) + ∑ i, ∑ j, (M.e (.inl i) * M.e' (.inr j) * M.m (pderiv i (pderiv j F)) +
      M.e (.inr i) * M.e' (.inl j) * M.m' (pderiv i (pderiv j F))) →
  M.D F * M.D' F + M.D' F * M.D F = L ∧ M.P F * M.P' F + M.P' F * M.P F = L

def w383703 : Prop := w434178 fun n _ _ _ M => ∀ F : w704041 n, w156362 (M.D F) (M.D' F) (M.P F) (M.P' F)

def w556306 : Prop := w434178 fun n _ _ _ M => ∀ F ζ : w704041 n,
  w473735 (M.D F) (M.D' F) (M.P F) (M.P' F) (M.m ζ) (M.m' ζ) (M.A ζ) (M.A' ζ) ∧ M.D (F + ζ) = M.D F + M.A ζ ∧
    M.D' (F + ζ) = M.D' F + M.A' ζ ∧ (∀ i, M.m (pderiv i F) = M.D F * M.e' (.inl i) + M.e' (.inl i) * M.D F) ∧
      ∀ u, M.l (M.D F u) = 0

def v878938 : Prop := ∀ n : ℕ, ∃ μ : Measure (Fin n → ℂ), ∀ α β : Fin n → ℕ,
  Integrable (fun x => ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i)) μ ∧
    ∫ x, ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i) ∂μ = if α = β then ∏ i, ((α i).factorial : ℂ) else 0

def w721673 : Prop := w434178 fun n _ _ _ M => ∀ (α β : Fin n →₀ ℕ) u v, (∀ i, M.c i u = 0) → (∀ i, M.c i v = 0) →
  ⟪M.m (monomial β 1) v, M.m (monomial α 1) u⟫_ℂ = (if α = β then ∏ i, ((α i).factorial : ℂ) else 0) * ⟪v, u⟫_ℂ

def v611333 : Prop := w434178 fun n S _ _ M => (∀ k u, ∃ (s : ℕ) (g h : Fin s → w704041 n) (v : Fin s → S),
  (∀ a i, M.c i (v a) = 0) ∧ M.π k u = ∑ a, M.m (g a) (M.m' (h a) (v a))) ∧
    ∀ (g : w704041 n) u, Tendsto (fun k => M.m g (M.π k u)) atTop (𝓝 (M.m g u))

def w353862 : Prop := w434178 fun n _ _ _ M => ∀ (g : w704041 n) (h : Fin n → w704041 n) (a b : ℝ),
  (∀ x, ‖eval x g‖ ^ 2 ≤ a * ∑ i, ‖eval x (h i)‖ ^ 2 + b) → ∀ u, ‖M.m g u‖ ^ 2 ≤ a * ∑ i, ‖M.m (h i) u‖ ^ 2 + b * ‖u‖ ^ 2

def w095208 : Prop := w434178 fun n _ _ _ M => ∀ (d : ℕ) (F : w704041 n), 2 ≤ d → w232148 d F → M.v702672 d F

def v419420 : Prop := w434178 fun n _ _ _ M => ∀ (d : ℕ) (F : w704041 n), 2 ≤ d → M.v702672 d F → ∃ C > (0 : ℝ),
  ∀ ζ : w704041 n, ζ.IsHomogeneous d → ∀ u v, ‖M.A ζ u‖ ≤ C * size ζ * w687516 (M.D F) (M.D' F) u ∧
    ‖M.A' ζ u‖ ≤ C * size ζ * w687516 (M.D F) (M.D' F) u ∧
      ‖⟪v, M.m ζ u⟫_ℂ‖ ≤ C * size ζ * w687516 (M.D F) (M.D' F) v * w687516 (M.D F) (M.D' F) u

def w325652 : Prop := w434178 fun n S _ _ M => ∀ (d : ℕ) (F : w704041 n), 2 ≤ d → F.IsHomogeneous d → M.v702672 d F →
  ∃ h : w303889 S, h.D = M.D F ∧ h.D' = M.D' F

def w894234 : Prop := w434178 fun n S _ _ M => ∀ (d : ℕ) (F ξ : w704041 n) (φ : w704041 n →ₐ[ℂ] Module.End ℂ S), 1 ≤ d →
  (∀ i, φ (X i) = (2 : ℂ) • M.c (.inr i)) → F.IsHomogeneous d → ξ.IsHomogeneous d → ξ ∉ v466447 F →
    ∃ q, (∀ i, M.e (.inr i) q = 0 ∧ φ (pderiv i F) q = 0) ∧ φ ξ q = M.w

def v556251 : Prop := w434178 fun n _ _ _ M => ∀ (d : ℕ) (F ξ : w704041 n), 1 ≤ d → F.IsHomogeneous d → ξ.IsHomogeneous d →
  ξ ∉ v466447 F → ∃ u, M.D F u = 0 ∧ M.l (M.m ξ u) = 1

def w012146 {r : ℕ} (h : w303889 S) (b : Fin r → S) : Prop :=
  Orthonormal ℂ b ∧ ∀ u, h.H u = ∑ i, ⟪b i, u⟫_ℂ • b i

def v152324 {r : ℕ} (b : Fin r → S) (Y : Module.End ℂ S) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => ⟪b i, Y (b j)⟫_ℂ

def w142498 {r : ℕ} (v : Fin r → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

def w101243 {r : ℕ} (T U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ) : Prop := Vᴴ * U = 1 ∧
  (∀ β, w142498 (U *ᵥ β) ≤ w142498 β + w142498 (Tᴴ *ᵥ β) - w142498 (T *ᵥ β) + ε * w142498 β) ∧
    ∀ β, w142498 (V *ᵥ β) ≤ w142498 β + w142498 (T *ᵥ β) - w142498 (Tᴴ *ᵥ β) + ε * w142498 β

def v821188 : Prop := w434178 fun n S _ _ M => ∀ (d r : ℕ) (F : w704041 n) (h : w303889 S) (b : Fin r → S), 1 ≤ d → w232148 d F →
  h.D = M.D F → w012146 h b → (∀ ξ η, Commute (v152324 b (M.m ξ)) (v152324 b (M.m η))) ∧
    ∀ ξ : w704041 n, ξ.IsHomogeneous d → IsNilpotent (v152324 b (M.m ξ)) ∧ (v152324 b (M.m ξ) = 0 ↔ ξ ∈ v466447 F)

def v249888 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S],
  (∀ (h : w303889 S) (r : ℕ), Module.finrank ℂ (LinearMap.range h.H) = r → ∃ b : Fin r → S, w012146 h b) ∧
  ∀ (h h₁ : w303889 S) (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), w056892 h h₁ P P' x x' A A' δ →
    Module.finrank ℂ (LinearMap.range h₁.H) = Module.finrank ℂ (LinearMap.range h.H) ∧
    ∀ (r : ℕ) (b b₁ : Fin r → S), w012146 h b → w012146 h₁ b₁ → ∃ U V, w101243 (v152324 b x) U V (20 * δ ^ 3) ∧
      ∀ (y : Module.End ℂ S) (c : ℝ), Commute y h₁.D → (∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * w687516 h.D h.D' v * w687516 h.D h.D' u) →
        ∀ i j, ‖(Vᴴ * v152324 b₁ y * U - v152324 b (w324956 (h.D' * h.G) A y)) i j‖ ≤ 20 * c * δ ^ 3

structure w467075 (d r : ℕ) (θ : w704041 n → w704041 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) : Prop where
  comm : ∀ F ξ η, w232148 d F → Commute (θ F ξ) (θ F η)
  nil : ∀ F ξ, w232148 d F → ξ.IsHomogeneous d → IsNilpotent (θ F ξ)
  ker : ∀ F ξ, w232148 d F → ξ.IsHomogeneous d → (θ F ξ = 0 ↔ ξ ∈ v466447 F)
  frame : ∀ F, w232148 d F → ∃ (B₁ : w704041 n →ₗ[ℂ] w704041 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (B₂ : w704041 n →ₗ[ℂ] w704041 n →ₗ[ℂ] w704041 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (C δ : ℝ), 0 ≤ C ∧ 0 < δ ∧
    ∀ ζ : w704041 n, ζ.IsHomogeneous d → size ζ < δ → ∃ U V, w101243 (θ F ζ) U V (C * size ζ ^ 3) ∧
      ∀ ξ : w704041 n, ξ.IsHomogeneous d → ∀ i j,
        ‖(Vᴴ * θ (F + ζ) ξ * U - (θ F ξ + B₁ ζ ξ + B₂ ζ ζ ξ)) i j‖ ≤ C * size ζ ^ 3 * size ξ

def w715792 : Prop := ∀ n d : ℕ, 2 ≤ d → ∃ (r : ℕ) (θ : w704041 n → w704041 n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), w467075 d r θ

end w341306.w776185
