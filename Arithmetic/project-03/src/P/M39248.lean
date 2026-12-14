module
public import P.M56525
public import P.M64703

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

@[ext] structure w559672 (s : w119141) where
  infinite : Bool
  good : Bool
  lines : Set s.w114624
  line : Fin (w406514 s.σ.g 4) → s.w114624
  w986759 : Fin (w406514 s.σ.g 4) → w852238 s.σ.g → Fin s.w252263
  w818079 : Fin (w406514 s.σ.g 4) → Fin (w406514 s.σ.g 4) → w852238 s.σ.g → Fin s.w252263
  index : Fin (w406514 s.σ.g 4) → Fin (s.w387067 + 1)
  w138903 : ∀ l, line l ∈ lines
  w472522 : ∀ l c i, (w818079 l c i : ℕ) = w986759 l i + if i = s.w158312 c then 1 else 0

namespace w559672

variable {s : w119141}

instance : Finite (w559672 s) :=
  Finite.of_injective (fun t : w559672 s => (t.infinite, t.good, t.lines, t.line, t.w986759, t.w818079, t.index))
    fun t t' h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
      exact w559672.ext h₁ h₂ h₃ h₄ h₅ h₆ h₇

def v495401 (t : w559672 s) : ℕ := if t.infinite then 1 else 0

def v563462 {R : Type} [CommRing R] (t : w559672 s) (A : ℕ) (w775520 : w962455 s.σ.g → R) (w389306 : R) :
    w852238 s.σ.g → R
  | .inl i => if t.infinite then (if i.1.1 = 4 then w775520 i else w389306 ^ A) else 1
  | .inr true => 1
  | .inr false => if t.good then 1 else 0

def v022429 (Λ : Set (w559672 s)) (A : ℕ) (pivot : Fin (w406514 s.σ.g 4)) : w972627 s Λ where
  lines f := f.1.lines
  ε f := f.1.v495401
  w421817 f := by unfold v495401; split_ifs <;> simp
  A := A
  pivot := pivot
  line f := f.1.line
  w138903 f := f.1.w138903
  w986759 f := f.1.w986759
  w818079 f := f.1.w818079
  w472522 f := f.1.w472522
  index f l := f.1.index l

end w559672

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} (C : w433795 la X e) (f : w962455 s.σ.g → X.K) (t : w559672 s)
  (sc : w852238 s.σ.g → X.F)

def w205987 : Matrix (Fin (w406514 s.σ.g 4)) (Fin (w406514 s.σ.g 4)) X.F := Matrix.of fun l a =>
  ((C.v761929 (t.line l)).w021049 (∏ c, (sc c • C.w116414 f (t.line l) c) ^ (t.w818079 l a c : ℕ))).coeff (t.index l)

variable (z : X.F) (pivot : Fin (w406514 s.σ.g 4))

structure w054021 (l : HeightOneSpectrum (𝓞 X.F)) : Prop where
  finite : t.infinite = false
  mem : ∀ η ∈ t.lines, ∀ c, sc c • C.w116414 f η c ∈ (C.v761929 η).v942309 l
  inverse : ∃ N, N * C.w205987 f t sc = 1 ∧ ∀ j, l.valuation X.F (z * sc (s.w158312 pivot) * N pivot j) ≤ 1

structure w040397 (v : InfinitePlace X.F) (B : ℝ) : Prop where
  infinite : t.infinite = true
  norm_le : ∀ η ∈ t.lines, ∀ c, (C.v761929 η).v232916 v s.w387067 (sc c • C.w116414 f η c) ≤ (s.β.r + 2) ^ s.β.r
  inverse : ∃ N, N * C.w205987 f t sc = 1 ∧ ∀ j, v (z * sc (s.w158312 pivot) * N pivot j) ≤ B

end w433795

variable {hT : w177396} {s : w119141} {d : ℕ} {Ω : Type}

structure w785510 (V : w084521 hT s d Ω) (pivot : Fin (w406514 s.σ.g 4)) (A : ℕ) (c δ : ℝ) (o : Ω) where
  q : ℕ
  U : ℕ
  t : w962455 s.σ.g → (V.X o).F
  w931462 : HeightOneSpectrum (𝓞 (V.X o).F) → w559672 s
  w404215 : InfinitePlace (V.X o).F → w559672 s
  q_pos : 0 < q
  w222319 : 0 < U
  w796742 : ∀ i, t i ≠ 0
  w141350 : Real.log q ≤ c * V.J o
  w417486 : Real.log U ≤ c * V.J o
  w687456 : ∀ i, ht (t i) ≤ c * V.J o
  w887930 : δ * V.J o / 8 ≤ Real.log q
  w431075 : ∀ (v : InfinitePlace (V.X o).F) a,
    v (t ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩ * (q : (V.X o).F)⁻¹ ^ 8) ≤ 2
  w409131 : ∀ l, (V.C o).w054021 (V.f o) (w931462 l)
    ((w931462 l).v563462 A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) U pivot l
  w517418 : ∀ v, (V.C o).w040397 (V.f o) (w404215 v)
    ((w404215 v).v563462 A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
    (Real.exp (c * (V.X o).size))

namespace w785510

variable {V : w084521 hT s d Ω} {pivot : Fin (w406514 s.σ.g 4)} {A : ℕ} {c δ : ℝ} {o : Ω}
  (h : w785510 V pivot A c δ o)

def w351979 : Set (w559672 s) := Set.range h.w931462 ∪ Set.range h.w404215

abbrev v563462 (t : w559672 s) : w852238 s.σ.g → (V.X o).F :=
  t.v563462 A (fun i => (h.t i)⁻¹) (h.q : (V.X o).F)⁻¹

structure w012522 {Λ : Set (w559672 s)} (D : w189896 s Λ (V.X o).F) : Prop where
  w622650 : D.base.w622650 = (h.U : (V.X o).F)⁻¹
  w389306 : D.base.w389306 = (h.q : (V.X o).F)⁻¹
  table : ∀ f η, (D.classes.table f η).w487496 ((V.C o).v761929 η)
    fun i => h.v563462 f.1 i • (V.C o).w116414 (V.f o) η i
  θ : ∀ f a, D.θ f a =
    if f.1.infinite then h.t ⟨v413650.v715385 s.σ.g s.σ.two_le, a⟩ * (h.q : (V.X o).F)⁻¹ ^ 8 else 1
  M : ∀ f N, N * (V.C o).w205987 (V.f o) f.1 (h.v563462 f.1) = 1 → ∀ j, D.M f j =
    h.U * (h.q : (V.X o).F) ^ (8 * f.1.v495401) * h.v563462 f.1 (s.w158312 pivot) * N pivot j

end w785510

end w439130.w250134
