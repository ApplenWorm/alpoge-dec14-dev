import P.M01546
import P.M97857

noncomputable section

namespace w439130.w893729.w135607.v193216

open Module w902588 v425721 v234420 v999155

variable {k k' K K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K'] {g s M r : ℕ}

abbrev w415338 (r M : ℕ) : Type := (Fin r → Fin M) × Fin r

def v054026 (A A' : Matrix (Fin r) (Fin M) k) (x : w415338 r M) (j : Fin M) : k :=
  ((A.submatrix id x.1).updateCol x.2 fun l => A' l j).det

def v179057 (A : Matrix (Fin r) (Fin M) k) (x : w415338 r M) : Fin r → k := (A.submatrix id x.1).adjugate x.2

def v482476 (v : k → ℝ) (A : Matrix (Fin r) (Fin M) k) (ω : Fin M → ℝ) (x : w415338 r M) : ℝ := (⨆ j, v (v054026 A A x j) * ω j)⁻¹

abbrev w279396 (g M : ℕ) : Type := w415338 (dim g 7) M × w415338 (dim g 7) M × w415338 (dim g 17) M

variable (k g s M) in
structure w189047 where
  b : Fin s → k
  ξ : Fin M → k
  V₁ : Matrix (Fin g) (Fin M) k
  V₂ : Matrix (Fin (dim g 2)) (Fin M) k
  (B B' : Matrix (Fin (dim g 7)) (Fin M) k)
  C : Matrix (Fin (dim g 17)) (Fin M) k

namespace w189047

variable (z : w189047 k g s M) (v : k → ℝ)

def map (φ : k → k') : w189047 k' g s M :=
  ⟨fun i => φ (z.b i), fun j => φ (z.ξ j), z.V₁.map φ, z.V₂.map φ, z.B.map φ, z.B'.map φ, z.C.map φ⟩

def row : Matrix (w279396 g M) (Fin M) k := .of fun t j =>
  (v054026 z.B z.B t.1 j * v054026 z.B z.B' t.2.1 j - v054026 z.B z.B t.2.1 j * v054026 z.B z.B' t.1 j) * v054026 z.C z.C t.2.2 j

def w021575 (t : w279396 g M) : ℝ :=
  v482476 v z.B (wt v z.b z.ξ 7) t.1 * v482476 v z.B (wt v z.b z.ξ 7) t.2.1 * v482476 v z.C (wt v z.b z.ξ 17) t.2.2

def w641148 : ℝ := ⨆ a : Fin (dim g 32) → w279396 g M, w085440 v (z.row.submatrix a id) (wt v z.b z.ξ 32) * ∏ i, z.w021575 v (a i)

def v498322 : ℝ := max 0 (-Real.log (z.w641148 v))

def w273849 : ℝ := -Real.log (w085440 v z.V₁ (wt v z.b z.ξ 1))

def w468718 : ℝ := -Real.log (w085440 v z.V₂ (wt v z.b z.ξ 2))

end w189047

variable (k K g s M) in
structure w885523 where
  X : Frame k K
  b : Fin s → k
  Q : Fin M → w877358 k K
  f₁ : Fin g → K
  f₂ : Fin (dim g 2) → K
  p : Fin (dim g 7) → K
  q : Fin (dim g 17) → K

namespace w885523

variable (D : w885523 k K g s M)

def w939384 : w189047 k g s M := ⟨D.b, fun j => (D.Q j).val D.X.x, w479701 D.Q D.f₁, w479701 D.Q D.f₂, w479701 D.Q D.p,
  w479701 D.Q fun i => D.X.D (D.p i), w479701 D.Q D.q⟩

def push (X : Frame k' K') (φ : k → k') (Φ : K → K') (sp : w877358 k K → w877358 k' K') : w885523 k' K' g s M :=
  ⟨X, fun i => φ (D.b i), fun j => sp (D.Q j), fun i => Φ (D.f₁ i), fun i => Φ (D.f₂ i), fun i => Φ (D.p i),
    fun i => Φ (D.q i)⟩

structure w619450 (N : ℕ) : Prop where
  two : 2 ≤ g
  w236986 : w236986 k K = g
  branch : v782116 D.X D.b
  w623496 : Set.range D.Q = w623496 D.X D.b N
  w253013 : w514595 D.X s 32 N
  one : v359387 D.X 1 D.f₁
  w098123 : v359387 D.X 2 D.f₂
  p : v359387 D.X 7 D.p
  q : v359387 D.X 17 D.q

def v778588 (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) : K :=
  ((∑ i, a i • D.p i) * D.X.D (∑ i, a' i • D.p i) - (∑ i, a' i • D.p i) * D.X.D (∑ i, a i • D.p i)) * ∑ i, c i • D.q i

def gen (t : w279396 g M) : K := D.v778588 (v179057 D.w939384.B t.1) (v179057 D.w939384.B t.2.1) (v179057 D.w939384.C t.2.2)

end w885523

end w439130.w893729.w135607.v193216
