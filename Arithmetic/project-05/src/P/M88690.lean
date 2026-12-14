module
public import P.M29544
public import P.M93004
public import P.M53298

@[expose] public section

noncomputable section
namespace w387988.w430892.w698835
open NumberField Height Module MvPolynomial w439130.V.w618655

structure v861911 (r p : ℕ) (γ K : Type) [Field K] [CharZero K] where
  W : γ ⊕ Fin (r + 1) → K
  U : Finset γ
  T : Finset (Fin (r + 1))
  D : T → Derivation ℚ K K
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  o : Fin (r + 1)
  q : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ
  J : Option T → T → Fin p

namespace v861911
variable {r p : ℕ} {γ K : Type} [Field K] [CharZero K] (X : v861911 r p γ K)

def v : X.U ⊕ X.T → K := Sum.elim (fun j => X.W (.inl j)) fun t => X.W (.inr t)

def v932159 (l : Fin (r + 1)) : K := X.W (.inr l)

def v204373 (i : Fin p) (t : X.T) : K := ∑ l, aeval X.W (X.q i X.o l) * X.D t (X.v932159 l)

def f (s : Option X.T) : K := (Matrix.of fun t t' : X.T => X.v204373 (X.J s t) t').det

structure v724991 [Fintype γ] (g : ℕ) : Prop where
  card_le : Fintype.card γ + r + p + 1 ≤ g
  w553629 : gen X.W = ⊤
  indep : AlgebraicIndependent ℚ X.v
  size : ∀ i, w854558 g X.v (X.W i)
  dual : ∀ t, (∀ j, X.D t (X.W (.inl j)) = 0) ∧ ∀ t' : X.T, X.D t (X.v932159 t') = if t = t' then 1 else 0
  bounded : ∀ i b l, v992012 g (X.q i b l)
  w089682 : X.v932159 X.o = 1
  w667821 : ∀ b, X.v932159 b ≠ 0 → (∀ l ∈ X.Λ b, X.v932159 l ≠ 0) ∧ ∀ i t, X.v204373 i t = w252018 (X.Λ b) b X.v932159
    (fun l => aeval (Sum.elim (fun j => X.W (.inl j)) fun j => X.v932159 j / X.v932159 b) (X.q i b l)) (X.D t)
  w884789 : X.f none ≠ 0
  jacobian : (Matrix.of fun s t : X.T => X.D t (X.f (some s) / X.f none)).det ≠ 0

def v455516 (b l : Fin (r + 1)) : K := X.v932159 l / X.v932159 b

def coeff (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : K :=
  aeval (Sum.elim (fun j => X.W (.inl j)) (X.v455516 b)) (X.q i b l)

def w185648 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  if l ∉ X.Λ b ∧ ε l = true then 1 + X.v455516 b l else X.v455516 b l

def v668546 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  if l ∈ X.Λ b then 1 else X.w185648 b ε l

def v761929 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) : X.U ⊕ X.T → K :=
  Sum.elim (fun j => X.W (.inl j)) fun t => X.w185648 b ε (φ t)

open Classical in
def w945519 (w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : Prop :=
  (∀ j a, w107538 (.inl j) (X.v a) = if a = .inl j then 1 else 0) ∧ ∀ t, w107538 (.inr t) = X.D t

variable {F : Type} [Field F]

def w577403 (x : Fin (r + 1) → F) (b l : Fin (r + 1)) : F := x l / x b

def w112503 (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : F :=
  aeval (Sum.elim c (w577403 x b)) (X.q i b l)

def w823159 (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : F :=
  if l ∉ X.Λ b ∧ ε l = true then 1 + w577403 x b l else w577403 x b l

def w586339 (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : F :=
  if l ∈ X.Λ b then 1 else X.w823159 x b ε l

def w930586 (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool)
    (φ : X.T → Fin (r + 1)) : X.U ⊕ X.T → F :=
  Sum.elim (fun j => c j) fun t => X.w823159 x b ε (φ t)

section Pair
variable [Fintype γ] {g : ℕ}

abbrev v812463 : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1) → K := w870462.w335607 X.W

def index (a : X.U ⊕ X.T) : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1) :=
  (Fintype.equivFin (γ ⊕ Fin (r + 1)) (Sum.map Subtype.val Subtype.val a)).succ

def v908891 (hX : X.v724991 g) (w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : w351061.Pair where
  K := K
  M := Fintype.card (γ ⊕ Fin (r + 1))
  x := X.v812463
  x_zero := by simp [w870462.w335607]
  x_ne b h := by
    induction b using Fin.cases with
    | zero => simp [w870462.w335607] at h
    | succ b => exact w870462.w880010 X.W _ (by simpa [w870462.w335607] using h)
  w501751 := (w870462.w938025 X.W).trans hX.w553629
  n := Fintype.card (X.U ⊕ X.T)
  w107538 := w107538.reindex (Fintype.equivFin _)
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def w037091 (hX : X.v724991 g) (w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) :
    Fin (X.v908891 hX w107538).n → Fin ((X.v908891 hX w107538).M + 1) :=
  fun i => X.index ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

def w446290 (hX : X.v724991 g) (w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) : Fin (X.v908891 hX w107538).n → (X.v908891 hX w107538).K :=
  fun i => X.v761929 b ε φ ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

end Pair

end v861911

end w387988.w430892.w698835
