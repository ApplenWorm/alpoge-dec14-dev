module
public import P.M64109

@[expose] public section

namespace w439130.w611278.v160468

open MvPolynomial

structure w192698 (k : Type) [Field k] where
  Base : Type
  Red : Type
  w289150 : Type
  Func : Type
  w042895 : Type
  Frame : Type
  Coord : Type
  [w962523 : CommRing Base]
  [w729769 : CommRing Red]
  [w468759 : Algebra k Red]
  [w673313 : Fintype w042895]
  [w265403 : Fintype Func]
  [w957677 : Fintype Coord]
  [w773210 : DecidableEq Coord]
  dim : ℕ
  order : ℕ
  w987364 : ℕ
  rank : ℕ
  red : Base →+* Red
  grade : ℕ → Submodule k Red
  [w582376 : GradedAlgebra grade]
  frame : Frame → Coord → Base
  jacobian : Frame → Base
  w552726 : ℕ
  w382180 : ∀ f, red (jacobian f) ∈ grade w552726
  w044060 : ℤ
  w341637 : ℤ
  w463037 : ℤ

attribute [instance] w192698.w962523 w192698.w729769 w192698.w468759 w192698.w673313
  w192698.w265403 w192698.w957677 w192698.w773210 w192698.w582376

variable {k : Type} [Field k]

abbrev w192698.v493898 (𝒮 : w192698 k) : Type :=
  (Fin 𝒮.rank → 𝒮.Func) × (Fin 𝒮.dim ⊕ Fin 𝒮.rank → 𝒮.w042895)

def w192698.v668546 (𝒮 : w192698 k) (p : ℕ) : ℤ :=
  𝒮.rank * 𝒮.w044060 + (𝒮.dim + 𝒮.rank) * 𝒮.w341637 +
    p * (𝒮.w463037 + 𝒮.dim * 𝒮.w552726)

structure v827334 (𝒮 : w192698 k) (R : Type) [CommRing R] [Algebra k R] where
  w270233 : Type
  Lift : Type
  Total : Type
  [w660899 : CommRing w270233]
  [w846015 : CommRing Lift]
  [w942412 : CommRing Total]
  [w436563 : Algebra 𝒮.Base w270233]
  [liftAlgebra : Algebra w270233 Lift]
  [w830487 : Algebra R Total]
  w335355 : w194980 𝒮.dim 𝒮.order 𝒮.w987364 𝒮.w289150 w270233 Lift R Total
  coord : 𝒮.Red →ₐ[k] R
  w698718 : ∀ t, w335355.base (algebraMap 𝒮.Base w270233 t) = coord (𝒮.red t)
  smooth : Algebra.FormallySmooth ℤ w270233
  w778950 : Algebra.FormallySmooth 𝒮.Base w270233
  w802952 : ∀ f, w114334 ℤ (fun i => algebraMap 𝒮.Base w270233 (𝒮.frame f i))
    (algebraMap 𝒮.Base w270233 (𝒮.jacobian f))
  w823243 : w335355.w428298 𝒮.Func 𝒮.w042895
  w903289 : w823243.w003172 𝒮.rank

attribute [instance] v827334.w660899 v827334.w846015 v827334.w942412 v827334.w436563
  v827334.liftAlgebra v827334.w830487

structure v827334.v684367 {𝒮 : w192698 k} {R R' : Type} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] (M : v827334 𝒮 R) (M' : v827334 𝒮 R')
    extends M.w335355.w374186 M'.w335355 where
  w177226 : ∀ t, onBase (algebraMap _ _ t) = algebraMap 𝒮.Base M'.w270233 t
  w640002 : ∀ a, w830426 (M.coord a) = M'.coord a
  w968637 : Function.Injective w830426
  compatible : M.w823243.v414766 M'.w823243 tow556910 1 1
  w524762 : matrix.det = 1

structure v827334.w924271 {𝒮 : w192698 k} {R : Type} [CommRing R] [Algebra k R] (M : v827334 𝒮 R)
    (Γ : M.w335355.v700250) (t : kˣ) extends M.w335355.w556910 M.w335355 where
  w621966 : 𝒮.Red →ₐ[k] 𝒮.Red
  w375310 : ∀ d, ∀ a ∈ 𝒮.grade d, w621966 a = (t : k) ^ d • a
  w640002 : ∀ a, w830426 (M.coord a) = M.coord (w621966 a)
  w825704 : ∀ d, ∀ v ∈ Γ.degree d,
    onFun (M.w335355.red v) = algebraMap k R ((t : k) ^ d) • M.w335355.red v
  compatible : M.w823243.v414766 M.w823243 tow556910 (algebraMap k R (t ^ 𝒮.w044060))
    (algebraMap k R (t ^ 𝒮.w341637))
  w524762 : matrix.det = algebraMap k R (t ^ 𝒮.w463037)

structure v420879 (𝒮 : w192698 k) where
  Gen : Type
  Index : Type
  Loc : Index → Type
  [w685869 : CommRing Gen]
  [w868069 : Nontrivial Gen]
  [w312468 : Algebra k Gen]
  [w086452 : ∀ a, CommRing (Loc a)]
  [w186500 : ∀ a, Algebra k (Loc a)]
  gen : v827334 𝒮 Gen
  loc : ∀ a, v827334 𝒮 (Loc a)
  res : ∀ a, (loc a).v684367 gen
  w927926 : Function.Injective gen.coord
  w638511 : ∀ z : Gen, (∀ a, ∃ w, (res a).w830426 w = z) → ∃ w, gen.coord w = z
  w920673 : ∀ f, IsUnit (gen.coord (𝒮.red (𝒮.jacobian f)))
  split : ∀ a, (loc a).w823243.v265048
  w290419 : gen.w335355.v700250
  w028762 : ∀ f i, algebraMap _ gen.w270233 (𝒮.frame f i) ∈ w290419.w187836 1
  w049599 : ∀ t, gen.w924271 w290419 t

attribute [instance] v420879.w685869 v420879.w868069 v420879.w312468 v420879.w086452
  v420879.w186500

namespace v420879

variable {𝒮 : w192698 k} (𝒜 : v420879 𝒮) {A : Type} [CommRing A]

def v665085 (x : 𝒮.Red →+* A) : Prop :=
  ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ c ∈ s, ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* Localization.Away c),
    ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)

def v703907 (x : 𝒮.Red →+* A) : Prop :=
  ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* A), (∀ w, y ((𝒜.loc a).coord w) = x w) ∧
    (∃ e : (𝒜.loc a).w335355.w667821 (𝒜.loc a).w335355.origin →+* A,
      ∀ w, e (algebraMap _ _ w) = y w) ∧
    ∃ β : Fin 𝒮.rank → 𝒮.Func, LinearIndependent A fun b => (𝒜.loc a).w823243.v157218 y
      ((𝒜.loc a).w335355.v690442 ((𝒜.loc a).w823243.func (β b)))

end v420879

noncomputable def w192698.v080867 (𝒮 : w192698 k) {A : Type} [CommRing A] (x : 𝒮.Red →+* A)
    (δ : 𝒮.Base → A) (f : 𝒮.Frame) (P : MvPolynomial 𝒮.Coord 𝒮.Red) : A :=
  eval₂ x (fun i => δ (𝒮.frame f i)) P

structure v420879.w884518 {𝒮 : w192698 k} (𝒜 : v420879 𝒮) (p : ℕ)
    (P : 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop where
  totalDegree_le : ∀ f, (P f).totalDegree ≤ 𝒮.dim
  coeff_mem : ∀ f (I : 𝒮.Coord →₀ ℕ), (P f).coeff I = 0 ∨
    ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.v668546 p ∧ (P f).coeff I ∈ 𝒮.grade d
  translate : ∀ f (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
    eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P f) = eval₂ x t (P f)
  cross : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.v665085 x →
    w221475 p (x.comp 𝒮.red) 1 δ → ∀ f f',
      x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.v080867 x δ f (P f) =
        x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.v080867 x δ f' (P f')

def w150282 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : w192698 k)
    (𝒜 : v420879 𝒮), ∃ P : 𝒮.v493898 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red,
      (∀ l, 𝒜.w884518 p (P l)) ∧
      ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.v703907 x →
        x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def w699625 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : w192698 k)
    (𝒜 : v420879 𝒮) (D : Type) [Finite D] (A : D → Type) [∀ j, Field (A j)]
    [∀ j, Algebra k (A j)] (x : ∀ j, 𝒮.Red →ₐ[k] A j) (t : ∀ j, 𝒮.Coord → A j)
    (f : D → 𝒮.Frame), (∀ j, 𝒜.v703907 (x j : 𝒮.Red →+* A j)) →
    (∀ j, x j (𝒮.red (𝒮.jacobian (f j))) ≠ 0) →
      ∃ P, 𝒜.w884518 p P ∧ ∀ j, eval₂ (x j : 𝒮.Red →+* A j) (t j) (P (f j)) ≠ 0

end w439130.w611278.v160468
