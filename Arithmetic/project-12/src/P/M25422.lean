module

public import P.M21712

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

structure w791443 (T : Type) [Preorder T] where
  o : T
  sh : ℝ → T → T
  w005267 : ∀ ϑ, Monotone (sh ϑ)
  w806064 : ∀ ϑ w769879 l, sh w769879 (sh ϑ l) ≤ sh (ϑ + w769879) l ∧ sh (ϑ + w769879) l ≤ sh w769879 (sh ϑ l)
  w842307 : ∀ l, sh 0 l ≤ l
  w836975 : ∀ ϑ, 0 ≤ ϑ → ∀ l, l ≤ sh ϑ l
  r : ℝ → ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], Matrix ρ κ ℤ → (κ → T) → ℝ
  w469113 : ∀ φ {ρ κ} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) l, r φ v l = 0
  w859505 : ∀ φ φ', φ ≤ φ' → ∀ {ρ κ} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => sh (-φ) o) = r φ v l + Fintype.card ρ * (φ' - φ)
  w243488 : ∀ φ ϑ {ρ κ} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r (φ - ϑ) v (fun i => sh ϑ (l i)) = r φ v l
  w622253 : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (v' : Matrix ρ' κ' ℤ) l', r φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r φ v l + r φ v' l'
  w376597 : ∀ φ {ρ κ κ'} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) l (q : Matrix κ κ' ℤ) l',
    (∀ i i', q i i' ≠ 0 → l' i' ≤ l i) → r φ (v * q) l' ≤ r φ v l
  w356993 : ∀ φ {ρ ρ' κ} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) l,
    r φ (p * v) l ≤ r φ v l
  w524226 : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) l',
    r φ v l + r φ v' l' ≤ r φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')
  w661447 : ∀ l, Tendsto (fun φ => r φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0)

def w738040.w206993 {R : Type} [CommRing R] (N : w738040.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.tov747052.Sub ι :=
  (N.shift (-φ) ι ⟨_, N.w217317 ι⟩).1
structure w738040.w733139 {R : Type} [CommRing R] (N : w738040.{u} R) : Prop where
  chain : ∀ s, 0 ≤ s → ∀ ι [Fintype ι] (A : N.L ι), A ≤ N.shift s ι A
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ N.L ι,
    Tendsto (fun φ : ℝ => N.rel A (N.w206993 (-φ) ι) + N.rel (N.w206993 φ ι) A) atTop (𝓝 0)

structure w738040.v463352 {R : Type} [CommRing R] (N N' : w738040.{u} R) where
  e : ∀ (ι : Type) [Fintype ι], N.L ι ≃o N'.L ι
  rel : ∀ ι [Fintype ι] (A B : N.L ι), N'.rel (e ι A).1 (e ι B).1 = N.rel A.1 B.1
  o : ∀ ι [Fintype ι], e ι ⟨_, N.w217317 ι⟩ = ⟨_, N'.w217317 ι⟩
  shift : ∀ s ι [Fintype ι] A, e ι (N.shift s ι A) = N'.shift s ι (e ι A)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (h : A.1.map t ∈ N.L κ), w446596 t →
    (e κ ⟨_, h⟩).1 = (e ι A).1.map t
  w088030 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (B : N.L κ),
    (e ι ⟨_, N.w911396 t A.1 A.2 B.1 B.2⟩).1 = (e ι A).1 ⊓ (e κ B).1.v663963 t
  w530411 : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : N.L ι) (B : N.L κ),
    (e (ι ⊕ κ) ⟨_, N.w529293 A.1 A.2 B.1 B.2⟩).1 = (e ι A).1.w530411 (e κ B).1

namespace w791443
variable {T : Type} [Preorder T] (τ : w791443 T)

structure w166518 where
  N : w961244.{0} ℤ
  U : T → N.tov747052.Sub Unit
  mono : Monotone U
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.rel (v747052.Sub.v814383 v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l)

structure w161366 where
  N : w738040.{0} ℤ
  w050328 : N.w733139
  U : T → N.tov747052.Sub Unit
  mono : Monotone U
  w231934 : ∀ φ, U (τ.sh (-φ) τ.o) = N.w206993 φ Unit
  gen : N.v893965 fun p : T × ℝ => U p.1 ⊔ N.w206993 p.2 Unit
  shift : ∀ ϑ φ l, (N.shift ϑ Unit ⟨_, gen.1 (l, φ)⟩).1 = U (τ.sh ϑ l) ⊔ N.w206993 (φ - ϑ) Unit
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.w907786 (v747052.Sub.v814383 v (fun i => U (l i)) ⊔ N.w206993 φ ρ) = τ.r φ v l - Fintype.card ρ * φ

structure Real where
  C : v556251
  U : T → C.Sub Unit
  mem : ∀ l, U l ∈ C.C Unit
  mono : Monotone U
  w231934 : U τ.o = C.o
  w565971 : ∀ ϑ l, U (τ.sh ϑ l) = C.w857491 (-ϑ) (U l)
  gen : C.tow738040.v893965 fun p : T × ℝ => C.w247121 p.2 (U p.1)
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    C.tow738040.w907786 (C.w247121 φ (v747052.Sub.v814383 v fun i => U (l i))) = τ.r φ v l - Fintype.card ρ * φ

end w791443

end w357961
