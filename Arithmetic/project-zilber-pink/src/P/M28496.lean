import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w441269
open Matrix Finset
abbrev w719592 (r : ℕ) := Fin r → ℤ
abbrev w892880 (ι : Type) := Matrix ι ι ℂ

section
variable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (w719592 r)) (ϖ : w719592 r)
def w816339 (I : Finset (Fin r)) (v : w719592 r) : Prop := v ⬝ᵥ A *ᵥ v = 2 ∧ ∀ i ∉ I, v i = 0
def w875373 (I : Finset (Fin r)) (v : w719592 r) : ℤ := ∑ i ∈ Iᶜ, v i
def v542655 (I : Finset (Fin r)) : Prop := 2 ≤ #I ∧ ∀ S ⊆ I, S.Nonempty → (∀ i ∈ S, ∀ j ∈ I, A i j ≠ 0 → j ∈ S) → S = I
def wt (m : w719592 r) : w719592 r := ϖ - m ᵥ* A
structure w873598 (I : Finset (Fin r)) (I' : Fin 2 → Finset (Fin r)) (β : Finset (w719592 r)) : Prop where
  sub : ∀ i, I' i ⊆ I ∧ v542655 A (I' i)
  w645499 : ∀ b ∈ β, w816339 A I b ∧ (∀ μ ∈ 𝓜, b ⬝ᵥ μ = 0) ∧ (∀ i, Odd (w875373 (I' i) b)) ∧ ∀ b' ∈ β, b ≠ b' → b ⬝ᵥ A *ᵥ b' = 0
  w499190 : ∀ i v, ∀ μ ∈ 𝓜, w816339 A I v → v ⬝ᵥ μ ≠ 0 → Even (w875373 (I' i) v) → w816339 A (I' i) v
  tr : ∀ v, ∀ μ ∈ 𝓜, w816339 A I v → v ⬝ᵥ μ ≠ 0 → (∀ b ∈ β, v ⬝ᵥ A *ᵥ b = 0) → ∃ i, Even (w875373 (I' i) v)
  nd : ∀ i, ∃ μ ∈ 𝓜, (∃ j ∈ I' i, μ j ≠ 0) ∧ ∀ u u', u = 0 ∨ w816339 A I u → u' = 0 ∨ w816339 A I u' →
    (∀ j ∈ I' i, (A *ᵥ u) j = (A *ᵥ u') j) → u ⬝ᵥ μ = u' ⬝ᵥ μ
structure w977970 (s : Finset (w719592 r)) (col : Finset (Fin r)) : Prop where
  sym : Aᵀ = A
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∀ v : w719592 r, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v
  con : v542655 A univ
  z : 0 ∈ s ∧ ϖ ≠ 0
  w785338 : ∀ m ∈ s, ∀ i, m + Pi.single i (wt A ϖ m i) ∈ s
  w236842 : ∀ m ∈ s, ∀ i, |wt A ϖ m i| ≤ 1
  w807418 : ∀ m ∈ s, m ≠ 0 → ∃ i, wt A ϖ m i = -1
  col : ∀ i j, i ≠ j → A i j ≠ 0 → (i ∈ col ↔ j ∉ col)
def Std {n : ℕ} (g : Fin n → Fin r) (k : Fin (n + 1)) (m : w719592 r) : Prop :=
  ∀ i, wt A ϖ m (g i) = (if i.castSucc = k then 1 else 0) - if i.succ = k then 1 else 0
structure w151962 (s : Finset (w719592 r)) (I' : Finset (Fin r)) (π : ℤ) {n : ℕ} (g : Fin n → Fin r) : Prop where
  w133764 : A.submatrix g g = CartanMatrix.A n ∧ 2 ≤ n ∧ ∀ i, g i ∈ I'
  ex : ∃ m ∈ s, Even (w875373 I' m + π) ∧ Std A ϖ g 0 m
  sep : ∀ m ∈ s, ∀ m' ∈ s, (∀ j ∈ I', wt A ϖ m j = wt A ϖ m' j) → Even (w875373 I' m + w875373 I' m')
  iso : ∀ μ ∈ 𝓜, ∀ m ∈ s, ∀ m' ∈ s, Even (w875373 I' m + π) → Even (w875373 I' m' + π) → Std A ϖ g 0 m → Std A ϖ g 0 m' →
    m ⬝ᵥ μ = m' ⬝ᵥ μ
structure w229600 (s : Finset (w719592 r)) (col : Finset (Fin r)) (I' : Fin 2 → Finset (Fin r)) (β : Finset (w719592 r)) (π : Fin 2 → ℤ) :
    Prop where
  ws : w977970 A ϖ s col
  w130284 : w873598 A 𝓜 univ I' β
  mu : ∀ μ ∈ 𝓜, (∀ v, w816339 A univ v → |v ⬝ᵥ μ| ≤ 1) ∧ ∃ n, ∀ i, ∀ m ∈ s, Even (w875373 (I' i) m + π i) → m ⬝ᵥ μ = n ∨ m ⬝ᵥ μ = n + 1
  cd : #{m ∈ s | Even (w875373 (I' 0) m + π 0)} = #{m ∈ s | Even (w875373 (I' 1) m + π 1)}
  pr : ∃ o N, 0 < N ∧ ∀ i, o ∈ I' i ∧ #{m ∈ s | Even (w875373 (I' i) m + π i) ∧ wt A ϖ m o = 1} = N
  cr : (I' 0 = I' 1 ∧ π 0 = π 1 ∧ 2 * #{m ∈ s | Even (w875373 (I' 0) m + π 0)} ≠ #s) ∨ ∀ m ∈ s, ∀ m' ∈ s,
    (∀ b ∈ β, b ⬝ᵥ wt A ϖ m = 0 ∧ b ⬝ᵥ wt A ϖ m' = 0) → (∀ i, Even (w875373 (I' i) m + w875373 (I' i) m')) → m = m'
  w857745 : ∀ i, ∃ (n : ℕ) (g : Fin n → Fin r) (β' : Finset (w719592 r)), w873598 A 𝓜 (I' i) (fun _ => univ.image g) β' ∧
    w151962 A 𝓜 ϖ s (I' i) (π i) g
def w189047 : Prop := ∃ ϖ s col I' β π, w229600 A 𝓜 ϖ s col I' β π

variable (s : Finset (w719592 r)) (col : Finset (Fin r))
def v458770 (v m : w719592 r) : ℂ := (-1) ^ ∑ i ∈ col, v i * (wt A ϖ m i - 1)
def w248530 (v : w719592 r) : w892880 s := of fun p q => if q.1 = p.1 + v then v458770 A ϖ col v p else 0
def v817012 (I : Finset (Fin r)) : Submodule ℂ (w892880 s) :=
  Submodule.span ℂ (w248530 A ϖ s col '' {v | w816339 A I v} ∪ (fun i => diagonal fun p : s => (wt A ϖ p i : ℂ)) '' I)
def w938593 (I : Finset (Fin r)) (π : ℤ) : Finset s := {p | Even (w875373 I p.1 + π)}
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : IntermediateField ℚ ℂ) (h : ι → ℂ) {T : Type} (ν : T → ι → ℤ)
  (𝔪 w123794 : Submodule ℂ (w892880 ι))
def w853093 {a b : Type} (X : Matrix a b ℂ) : Prop := ∀ p q, X p q ∈ E
def v201174 (ν : ι → ℤ) : w892880 ι := diagonal fun p => (ν p : ℂ)
def v424999 (U : Finset ι) : w892880 ι := diagonal fun p => if p ∈ U then 1 else 0
def w514042 (U : Finset ι) : w892880 ι := diagonal fun p => if p ∈ U then -1 else 1
def v568754 (X : w892880 ι) (W : Submodule ℂ (w892880 ι)) : Prop := ∀ Z ∈ W, X * Z - Z * X ∈ W
def w728383 (ν : ι → ℤ) (X : w892880 ι) : Prop := ∀ p q, X p q ≠ 0 → (ν q - ν p) ^ 2 = 1
def w145145 (C : w892880 ι) : Prop := ∀ X ∈ 𝔪, C * X = X * C
structure w943200 : Prop where
  lie : ∀ X ∈ 𝔪, v568754 X 𝔪
  ne : ∃ X ∈ 𝔪, ¬ w145145 𝔪 X
  min : ∀ W ≤ 𝔪, (∀ X ∈ 𝔪, v568754 X W) → W = ⊥ ∨ W = 𝔪
structure w022185 (K K' : w892880 ι) : Prop where
  inv : K * K' = 1 ∧ w853093 E K ∧ w853093 E K' ∧ Kᴴ * diagonal h * K = diagonal h
  w067924 : ∀ σ, K * v201174 (ν σ) = v201174 (ν σ) * K
  w831843 : ∀ X ∈ 𝔪, K * X * K' ∈ 𝔪 ∧ K' * X * K ∈ 𝔪
structure v080436 (U : Finset ι) : Prop where
  w723876 : w022185 E h ν 𝔪 (w514042 U) (w514042 U)
  w942729 : w943200 w123794 ∧ w123794 ≤ 𝔪 ∧ w145145 w123794 (v424999 U)
  w499190 : ∀ σ, ∀ X ∈ 𝔪, w728383 (ν σ) X → v424999 U * X = X * v424999 U → X ∈ w123794
  nd : ∃ σ, ∀ W ≤ 𝔪, (∀ X ∈ w123794, w728383 (ν σ) X → v568754 X W) → v568754 (v201174 (ν σ)) W
  gen : ∃ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℤ) (e : Fin k → w892880 ι) (c : Fin k → ℂ) (μ : T → Fin k → ℤ), 2 ≤ k ∧ Bᵀ = B ∧
    B.PosDef ∧ (∀ S : Set (Fin k), S.Nonempty → (∀ i ∈ S, ∀ j, B i j ≠ 0 → j ∈ S) → S = Set.univ) ∧ (∃ σ, μ σ ≠ 0) ∧
    (∀ i, B i i = 2 ∧ e i ≠ 0 ∧ w853093 E (e i) ∧ (e i)ᴴ * diagonal h + c i • (diagonal h * (e i)ᵀ) = 0 ∧
      (∀ σ, e i * v201174 (ν σ) - v201174 (ν σ) * e i = μ σ i • e i) ∧ ∀ j, (i ≠ j → B i j ≤ 0 ∧ e i * (e j)ᵀ = (e j)ᵀ * e i) ∧
        (e j * (e j)ᵀ - (e j)ᵀ * e j) * e i - e i * (e j * (e j)ᵀ - (e j)ᵀ * e j) = B i j • e i) ∧
    IsLeast {W : Submodule ℂ (w892880 ι) | (∀ X ∈ W, v568754 X W) ∧ ∀ i, e i ∈ W ∧ (e i)ᵀ ∈ W} w123794
def w934137 (U : Fin 2 → Finset ι) (K K' : w892880 ι) : Prop := ∀ σ, ∀ X ∈ 𝔪, w728383 (ν σ) X → w514042 (U 0) * X = -(X * w514042 (U 0)) →
  w514042 (U 1) * (K' * X * K) = -(K' * X * K * w514042 (U 1)) → X = 0
def w230289 (U : Fin 2 → Finset ι) (K' : w892880 ι) : Prop := #(U 0) = #(U 1) ∧ ∀ V : Fin 2 → Finset ι,
  (∀ i, V i = U i ∨ (V i = (U i)ᶜ ∧ #(V i) = #(U i))) → #(U 0) ≤ (v424999 (V 1) * K' * v424999 (V 0)).rank + 1
structure w265173 (w389179 : Submodule ℂ (w892880 ι)) (U U' : Finset ι) : Prop where
  sub : U' ⊆ U ∧ w145145 w389179 (v424999 U') ∧ (∀ C, w145145 w123794 C → C * v424999 U' = v424999 U' * C) ∧ ∀ X ∈ w389179, X * v424999 U' = 0 → X = 0
  iso : ∀ σ C, w145145 w389179 C → v424999 U' * C * v424999 U' * v201174 (ν σ) = v201174 (ν σ) * (v424999 U' * C * v424999 U')
  ext : ∃ Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ), let G := fun g : w892880 ι => Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)
    G 1 = 1 ∧ ∀ g : w892880 ι, g * (1 - v424999 U') = 1 - v424999 U' → (∀ C, w145145 w389179 C → v424999 U' * C * v424999 U' * g = g * (v424999 U' * C * v424999 U')) →
      g.det = 1 → (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → G g * v424999 U' = g * v424999 U' ∧
        (∀ C, w145145 w389179 C → C * G g = G g * C) ∧ (∀ W : Submodule ℂ (w892880 ι), (∀ X ∈ w389179, v568754 X W) → ∃ G', G' * G g = 1 ∧
          ∀ X ∈ W, G g * X * G' ∈ W) ∧ ∀ g', g'ᵀ * diagonal h * g = diagonal h → (G g')ᵀ * diagonal h * G g = diagonal h
end

def w944105 (P : ∀ {r : ℕ} (_ : Matrix (Fin r) (Fin r) ℤ) (_ : Set (w719592 r)) (_ : w719592 r) (s : Finset (w719592 r)),
    IntermediateField ℚ ℂ → (s → ℂ) → ((ℂ ≃+* ℂ) → s → ℤ) → (Finset (Fin r) → Submodule ℂ (w892880 s)) → Prop) : Prop :=
  ∀ r A ϖ s col (E : IntermediateField ℚ ℂ) (η : Fin r → ℝ) (μ : (ℂ ≃+* ℂ) → w719592 r), w977970 A ϖ s col →
    (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ μ (.refl ℂ) i) → (∀ σ v, w816339 A univ v → |v ⬝ᵥ μ σ| ≤ 1) →
    P A (Set.range μ) ϖ s E (fun p => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ μ σ) (v817012 A ϖ s col)
def w249175 : Prop := w944105 fun A 𝓜 ϖ s E h ν 𝔪 => w943200 (𝔪 univ) ∧ (∀ C, w145145 (𝔪 univ) C → ∃ c : ℂ, C = c • 1) ∧
  (∀ (U : Finset s) C, (∀ X ∈ 𝔪 univ, X * v424999 U = v424999 U * X → C * X = X * C) → C * v424999 U = v424999 U * C) ∧ ∀ I I' β, w873598 A 𝓜 I I' β →
    ∀ i π, v080436 E h ν (𝔪 I) (𝔪 (I' i)) (w938593 s (I' i) π) ∧ ∀ o ∈ I' i, ∀ X ∈ 𝔪 (I' i),
      (X * X * v424999 (w938593 s (I' i) π)).trace * #{m ∈ s | wt A ϖ m o = 1} =
        (X * X).trace * #{m ∈ s | Even (w875373 (I' i) m + π) ∧ wt A ϖ m o = 1}
def w825550 : Prop := w944105 fun A 𝓜 ϖ s E h ν 𝔪 => ∀ I I' β π, w873598 A 𝓜 I I' β → ∃ K K', (∀ I₁, I ⊆ I₁ → w022185 E h ν (𝔪 I₁) K K') ∧
  (∀ C, w145145 (𝔪 I) C → C * K = K * C) ∧ w934137 ν (𝔪 I) (fun i => w938593 s (I' i) (π i)) K K' ∧
  ∀ col, w229600 A 𝓜 ϖ s col I' β π → w230289 (fun i => w938593 s (I' i) (π i)) K'
def w600981 : Prop := w944105 fun A 𝓜 ϖ s _ h ν 𝔪 => ∀ I' π n (g : Fin n → _), w151962 A 𝓜 ϖ s I' π g → v542655 A (univ.image g) →
  ∃ U', w265173 h ν (𝔪 I') (𝔪 (univ.image g)) (w938593 s I' π) U'

end w581521.w441269
