import P.M76444
import P.M86133
import P.M63603

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 MvPolynomial
open scoped Classical

variable {k k' K K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']

def w479701 {r M : ℕ} (Q : Fin M → w877358 k K) (f : Fin r → K) : Matrix (Fin r) (Fin M) k := .of fun i j => (Q j).val (f i)

def wt (v : k → ℝ) {s M : ℕ} (b : Fin s → k) (ξ : Fin M → k) (w : ℕ) (j : Fin M) : ℝ := (⨅ l, v (ξ j - b l)) ^ w

def w514595 (X : Frame k K) (s w L : ℕ) : Prop := s * w * v957260 X + s + v957260 X ≤ L

def w673959 {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → k) (u : Fin r → Fin s → k) : Prop :=
  n' + r = s ∧ LinearIndependent k u ∧ LinearIndependent k (fun j i => aeval b (pderiv i (p j))) ∧
    ∀ j, aeval b (p j) = 0 ∧ ∀ a, ∑ i, u a i * aeval b (pderiv i (p j)) = 0

theorem w279223 {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → w848704.w687479)
    (u : Fin r → Fin s → w848704.w687479) : w678714 p b u ↔ w673959 p b u := Iff.rfl

structure v088177 where
  (g n₀ n₁ A m s r M M' M₁ L L' L₁ : ℕ)
  σ : Fin (dim g (2 * n₀ + n₁ + 1)) → Fin M
  σ' : Fin (dim g m) → Fin M'
  σ₁ : Fin g → Fin M₁

variable (S : v088177)

variable (k) in
structure v476208 where
  q : k
  A : Matrix (Fin (dim S.g 2)) (Fin S.M) k
  (B B' : Matrix (Fin (dim S.g S.n₀)) (Fin S.M) k)
  C : Matrix (Fin (dim S.g S.n₁)) (Fin S.M) k
  D : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ - 1))) (Fin S.M) k
  E : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) (Fin S.M) k
  p : Matrix (Fin S.r) (Fin (dim S.g 2)) k

abbrev w941028 : Type := (Fin (dim S.g S.n₀) × Fin (dim S.g S.n₀) × Fin (dim S.g S.n₁)) ⊕
  (Fin (dim S.g 2) × Fin (dim S.g (2 * S.n₀ + S.n₁ - 1))) ⊕ Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))

abbrev w860363 : Type := Fin (dim S.g 2) ⊕ (Fin (dim S.g (2 * S.n₀ + S.n₁ - 1)) ×
  (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) → w941028 S) × Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)))

variable (k) in
structure v037641 where
  b : Fin S.s → k
  u : Fin S.r → Fin S.s → k
  ξ : Fin S.M → k
  w005195 : Fin S.M' → k
  ξ₁ : Fin S.M₁ → k
  V : Matrix (Fin (dim S.g S.m)) (Fin S.M') k
  V₁ : Matrix (Fin S.g) (Fin S.M₁) k
  c : Fin S.g → v476208 k S

variable (k K) in
structure w194980 where
  X : Frame k K
  b : Fin S.s → k
  u : Fin S.r → Fin S.s → k
  q : Fin S.g → k
  G : Fin S.g → ∀ w, Fin (dim S.g w) → K
  f : Fin (dim S.g S.m) → K
  f₁ : Fin S.g → K
  Q : Fin S.M → w877358 k K
  Q' : Fin S.M' → w877358 k K
  Q₁ : Fin S.M₁ → w877358 k K

variable {S}

namespace v476208

variable (z : v476208 k S) (v : k → ℝ) (ν : ℕ)

def map (φ : k → k') : v476208 k' S :=
  ⟨φ z.q, z.A.map φ, z.B.map φ, z.B'.map φ, z.C.map φ, z.D.map φ, z.E.map φ, z.p.map φ⟩

def v251885 (T : Set k) : Prop := z.q ∈ T ∧ (∀ i j, z.A i j ∈ T) ∧ (∀ i j, z.B i j ∈ T ∧ z.B' i j ∈ T) ∧
  (∀ i j, z.C i j ∈ T) ∧ (∀ i j, z.D i j ∈ T) ∧ (∀ i j, z.E i j ∈ T) ∧ ∀ i j, z.p i j ∈ T

def w083519 : Matrix (Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) (w941028 S) k := .of fun j => Sum.elim
  (fun t => (z.B t.1 (S.σ j) * z.B' t.2.1 (S.σ j) - z.B t.2.1 (S.σ j) * z.B' t.1 (S.σ j)) * z.C t.2.2 (S.σ j))
  (Sum.elim (fun t => if ν ≤ t.1 then z.A t.1 (S.σ j) * z.D t.2 (S.σ j) else 0) fun t => z.q * z.E t (S.σ j))

def w722740 : Matrix (Fin (dim S.g 2)) (w860363 S) k := .of fun a => Sum.elim (fun j => if a = j then 1 else 0)
  fun t => (((z.w083519 ν).submatrix id t.2.1).updateCol t.2.2 fun j => z.A a (S.σ j) * z.D t.1 (S.σ j)).det

def w676237 : w860363 S → ℝ := Sum.elim (fun _ => 1) fun _ => (w085440 v (z.w083519 ν) 1)⁻¹

def v384309 : ℝ := Real.log (max 1 (⨆ a, w955998 v (z.w722740 ν) (z.w676237 v ν) (z.p a)))

def delta (ω : ℕ → Fin S.M → ℝ) : ℝ := Real.log (v887172 v z.A (ω 2) * v887172 v z.B (ω S.n₀) * v887172 v z.C (ω S.n₁) *
  v887172 v z.D (ω (2 * S.n₀ + S.n₁ - 1)) * v887172 v z.E (ω (2 * S.n₀ + S.n₁ + 1)))

end v476208

namespace v037641

variable (z : v037641 k S) (v : k → ℝ)

def map (φ : k → k') : v037641 k' S := ⟨fun i => φ (z.b i), fun a i => φ (z.u a i), fun j => φ (z.ξ j), fun j => φ (z.w005195 j),
  fun j => φ (z.ξ₁ j), z.V.map φ, z.V₁.map φ, fun ν => (z.c ν).map φ⟩

def v251885 (T : Set k) : Prop := (∀ i, z.b i ∈ T) ∧ (∀ a i, z.u a i ∈ T) ∧ (∀ j, z.ξ j ∈ T) ∧ (∀ j, z.w005195 j ∈ T) ∧
  (∀ j, z.ξ₁ j ∈ T) ∧ (∀ i j, z.V i j ∈ T) ∧ (∀ i j, z.V₁ i j ∈ T) ∧ ∀ ν, (z.c ν).v251885 T

def v272779 (ν : Fin S.g) : ℝ := (2 * S.g - 2) * ((z.c ν).v384309 v ν + v798554 v z.b z.u S.r - v798554 v z.b z.u 1) +
  3 * ν * v918804 v (z.c ν).q + S.A * (z.c ν).delta v (wt v z.b z.ξ)

def w353121 : ℝ := min ((2 * S.g - 2) * v798554 v z.b z.u S.r) (⨅ ν, z.v272779 v ν)

def w907786 : ℝ := Real.log (w085440 v z.V (wt v z.b z.w005195 S.m))

def w352048 : ℝ := Real.log (w085440 v z.V₁ (wt v z.b z.ξ₁ 1))

def w464261 : ℝ := S.m * (S.m - 1) / 2 * z.w353121 v + z.w907786 v - z.w352048 v

end v037641

namespace w194980

variable (D : w194980 k K S)

def v382616 (ν : Fin S.g) : v476208 k S := ⟨D.q ν, w479701 D.Q (D.G ν _), w479701 D.Q (D.G ν _),
  w479701 D.Q fun i => D.X.D (D.G ν _ i), w479701 D.Q (D.G ν _), w479701 D.Q (D.G ν _), w479701 D.Q (D.G ν _),
  .of fun a i => v908891 D.X D.b (D.u a) (D.G ν 2 i)⟩

def v952775 : v037641 k S := ⟨D.b, D.u, fun j => (D.Q j).val D.X.x, fun j => (D.Q' j).val D.X.x,
  fun j => (D.Q₁ j).val D.X.x, w479701 D.Q' D.f, w479701 D.Q₁ D.f₁, D.v382616⟩

def push (X : Frame k' K') (φ : k → k') (Φ : K → K') (sp : w877358 k K → w877358 k' K') : w194980 k' K' S :=
  ⟨X, fun i => φ (D.b i), fun a i => φ (D.u a i), fun ν => φ (D.q ν), fun ν w i => Φ (D.G ν w i), fun i => Φ (D.f i),
    fun i => Φ (D.f₁ i), fun j => sp (D.Q j), fun j => sp (D.Q' j), fun j => sp (D.Q₁ j)⟩

structure w619450 : Prop where
  low : 2 ≤ S.g ∧ 2 ≤ S.n₀ ∧ 2 ≤ S.n₁ ∧ 2 ≤ S.m
  w236986 : w236986 k K = S.g
  branch : v782116 D.X D.b
  w623496 : Set.range D.Q = w623496 D.X D.b S.L ∧ Set.range D.Q' = w623496 D.X D.b S.L' ∧
    Set.range D.Q₁ = w623496 D.X D.b S.L₁
  w253013 : w514595 D.X S.s (2 * S.n₀ + S.n₁ + 1) S.L ∧ w514595 D.X S.s S.m S.L' ∧ w514595 D.X S.s 1 S.L₁
  cell : ∀ ν, D.q ν ≠ 0 ∧ ((D.v382616 ν).E.submatrix id S.σ).det ≠ 0 ∧ ∀ w ∈ v673867 S.n₀ S.n₁, v359387 D.X w (D.G ν w)
  basis : v359387 D.X S.m D.f ∧ v359387 D.X 1 D.f₁
  unit : D.v952775.V.submatrix id S.σ' = 1 ∧ D.v952775.V₁.submatrix id S.σ₁ = 1

end w194980

structure v414455 (g n₀ n₁ N L : ℕ) (z : Fin 2 → K) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (e : ∀ w, Fin (dim g w) → K) : Prop where
  low : 2 ≤ g ∧ 2 ≤ n₀ ∧ 2 ≤ n₁
  w236986 : w236986 k K = g
  x : ∃ (j : Fin 2) (l l' : ℕ), l ≤ N ∧ l' ≤ N ∧ X.x = l' + (z j - l)⁻¹
  branch : v782116 X b
  ne : ∀ i, b i ≠ 0
  w253013 : w514595 X s (2 * n₀ + n₁ + 1) L ∧ L ≤ N
  basis : ∀ w ∈ v673867 n₀ n₁, v359387 X w (e w) ∧ ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ,
    (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧ ∀ i j, w664351 X z (J j) (e w i) = if i = j then 1 else 0

def w670288 (g n₀ n₁ A : ℕ) : Prop := w000803 fun L Ω F _ _ _ _ _ X β s b => w236986 Ω F = g →
  ∀ (r ν : ℕ) (u : Fin r → Fin s → Ω) (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (δ θ : ℝ),
    0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = v908891 X b (u a) η) → v692232 (fun a => β a) X b n₀ n₁ G q ν u δ θ →
      w767491 L X β ξ ((2 * g - 2) * (θ + v798554 (fun a => β a) b u r - v798554 (fun a => β a) b u 1) +
        3 * ν * v918804 (fun a => β a) q + A * δ)

end w439130.w893729.v999155
