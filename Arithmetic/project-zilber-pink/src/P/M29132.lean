module

public import P.M57832
public import P.M32970
public import P.M07174

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w560388
open w075803

abbrev w436387 (R : w913560) (n : ℕ) : w913560 := { R with n := n }

structure w839332 (R : w913560) (δ : ℝ) (a b c : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < a i ∧ a i < b i
  add : ∀ i, a i + b i = c i
  w073250 : ∀ i, Nat.Coprime (a i) (b i)
  scale : ∀ i, R.J i = 2 * Real.log (c i)
  w570589 : ∀ i, Real.log (UniqueFactorizationMonoid.radical (a i * b i * c i) : ℕ) ≤ (1 - δ) * Real.log (c i)

structure w143184 (R : w913560) (r₀ : ℕ) (a b c : ℕ → ℕ) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  v : ι → Fin 3
  e : ι → ℕ
  u : ι → ℕ → ℕ
  u' : ι → ℕ → ℕ
  he : ∀ f, 1 ≤ e f ∧ e f ≤ r₀ ^ 2
  eq : ∀ f i, ![a, b, c] (v f) i = u f i ^ e f * u' f i
  ok : ∀ f, (v921748.fin (u f)).v364617 R ∧ 0 < (v921748.fin (u f)).depth R
  w821279 : Pairwise fun f f' => (v921748.fin (u f)).w712102 R (.fin (u f'))

attribute [instance] w143184.fin

def w016332.τ (k : w016332) : Fin 7 → ℝ≥0 := ![k.w230125, k.w683657, k.w230125, k.w683657, 1, 1, 3 / 2]

section Points
variable (a b c : ℕ → ℕ)
def z₁ : w300491 v998482 := ![w220534 a, w220534 b, 0, 0, 0, 0, 0]
def z₂ : w300491 v998482 := ![w220534 a, w220534 b, w220534 a, w220534 b, 0, 0, 0]
def w733844 (u u' : ℕ → ℕ) : w300491 v998482 := ![w220534 a, w220534 b, 0, 0, w220534 u, w220534 u', w220534 u]
def w011396 (u : ℕ → ℕ) : w300491 v998482 := ![w220534 a, w220534 b, w220534 a, w220534 b, 0, 0, w220534 u]
end Points

abbrev w051766 (V : Type) := w689164 (w667447 V) × w689164 (w667447 V)

namespace w016332
variable (k : w016332) {R : w913560} {a b c : ℕ → ℕ}
def S₁ (a b : ℕ → ℕ) : w689164 (w667447 (w300491 v998482)) := .atom (.t (z₁ a b) v122109 (3 * k.θ))
def S₂ (a b : ℕ → ℕ) : w689164 (w667447 (w300491 v998482)) := .atom (.t (z₂ a b) Finset.univ k.θ)
def w042858 (F : w143184 R k.r₀ a b c) (f : F.ι) : List (w051766 (w300491 v998482)) :=
  let z := w733844 a b (F.u f) (F.u' f)
  [(k.S₁ a b, .atom (.t z v122109 (3 * k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z v122109 (3 * k.θ + k.θ)), up _ (k.a (F.v f) (F.e f))),
    (.atom (.t z v122109 (3 * k.θ + k.θ)), .atom (.t z {6} (3 * k.θ + k.θ)))]
def w524751 (a b c : ℕ → ℕ) (v : Fin 3) : List (w051766 (w300491 v998482)) :=
  let z := w011396 a b (![a, b, c] v)
  [(k.S₂ a b, .atom (.t z Finset.univ (k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z Finset.univ (k.θ + k.θ)), .atom (.t (z₁ a b) v122109 (k.θ + k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z Finset.univ (k.θ + k.θ)), up _ (k.d v)),
    (.atom (.t z Finset.univ (k.θ + k.θ)), .atom (.t z {6} (k.θ + k.θ)))]
open Classical in
def w140197 (F : w143184 R k.r₀ a b c) : List (w051766 (w300491 v998482)) :=
  ((Finset.univ.filter fun f => 0 < k.g (F.e f)).toList.flatMap (k.w042858 F)) ++ k.w524751 a b c 1 ++ k.w524751 a b c 2
def v761359 (a b : ℕ → ℕ) : w051766 (w300491 v998482) := (k.S₂ a b, up _ k.k₂)
structure w244226 : Prop where
  θ : 0 < k.θ
  w230125 : 0 < k.w230125 ∧ k.w230125 ≤ 1
  w683657 : 1 / 2 < k.w683657 ∧ k.w683657 ≤ 1
  γ₁ : 0 ≤ k.γ₁
  γ₂ : 0 ≤ k.γ₂ ∧ k.γ₂ < k.g₂
end w016332

def w667447.w668408 (R : w913560) (τ : Fin 7 → ℝ≥0) : w667447 (w300491 v998482) → Prop
  | .t z _ _ => w560388.w668408 R τ z
  | .c _ _ => True

def w380013.ev {X : w213904} {R : w913560} {τ} (W : w380013 X R τ) (s : w816080) (x : w689164 (w667447 (w300491 v998482))) : W.𝔏 :=
  (x.v011456 (s.S R.n)).eval W.val

end w357961.w560388
