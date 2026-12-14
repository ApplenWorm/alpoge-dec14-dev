module
public import P.M87544

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def w916766 (x y : K) (G : k[X][Y]) (n w : ℕ) (u : k[X][Y]) : K :=
  aevalAeval x y u / aevalAeval x y (derivative G) ^ (w * n)

namespace v088177

variable (σ : v088177) (ξ υ : K) (G : σ.Γ → k[X][Y]) (N : σ.w380327 → k[X][Y])

abbrev w777204 (w : ℕ) (u : k[X][Y]) : K := w916766 ξ υ (G σ.w827718) σ.w095456 w u

abbrev w000012 (s : σ.w380327) : K := σ.w777204 ξ υ G (σ.wt s) (N s)

def w462496 (c : σ.Γ) (j : Fin 3) : K := σ.w777204 ξ υ G 4 (N (σ.s c j))

abbrev w940468 (c : σ.Γ) : K := w125730 (σ.w462496 ξ υ G N c)

abbrev w225255 (c : σ.Γ) : K := w949413 (σ.w462496 ξ υ G N c)

def w598524 (c : σ.Γ) (w : ℕ) (u : k[X][Y]) : K :=
  w916766 (σ.w940468 ξ υ G N c) (σ.w225255 ξ υ G N c) (G c) σ.w095456 w u *
    w093574 k ξ (σ.w940468 ξ υ G N c) ^ w

abbrev w044132 (c : σ.Γ) (P : v921748 k K) : Prop := w966096 (σ.w940468 ξ υ G N c) (σ.w225255 ξ υ G N c) (G c) P

structure w163507 : Prop where
  monic : ∀ c, (G c).Monic
  natDegree_eq : ∀ c, (G c).natDegree = σ.w095456
  w639936 : ∀ c, w856334 σ.w095456 (G c)
  ne_zero : ∀ c, σ.w462496 ξ υ G N c 0 ≠ 0
  w284285 : ∀ c, w309741 (σ.w940468 ξ υ G N c) (σ.w225255 ξ υ G N c) (G c)
  w346957 : ∀ c, w903725 k (σ.w940468 ξ υ G N c)
  w598979 : σ.w940468 ξ υ G N σ.w827718 = ξ
  w739604 : σ.w225255 ξ υ G N σ.w827718 = υ

variable [IsAlgClosed k] [w523590 k K]

structure v420879 : Prop where
  w858492 : w236986 k K = σ.g
  natDegree_eq : ∀ c, (G c).natDegree = σ.w095456
  w667821 : ∀ c, w788771 (((4 : ℕ) : ℤ) • w963748 k ξ) (σ.w462496 ξ υ G N c) (G c)
  w598979 : σ.w940468 ξ υ G N σ.w827718 = ξ
  w739604 : σ.w225255 ξ υ G N σ.w827718 = υ
  mem : ∀ s, σ.w000012 ξ υ G N s ∈ w943667 k ξ (σ.wt s)
  cover : ∀ P, σ.w044132 ξ υ G N (σ.base 0) P ∨ σ.w044132 ξ υ G N (σ.base 1) P
  w595605 : ∀ P : v921748 k K, -1 ≤ P.v121985 ξ

variable {σ}

structure w847755 (x : σ.w420227 → k) (ξ υ : K) : Prop extends σ.v420879 ξ υ (w399135 x) (w872776 x) where
  value : ∀ c s, σ.w000012 ξ υ (w399135 x) (w872776 x) s =
    σ.w598524 ξ υ (w399135 x) (w872776 x) c (σ.wt s) (w136368 x c s)

end v088177

variable [IsAlgClosed k] [w523590 k K]

structure w609803.w565711 {σ : v088177} (β : w609803 σ) (ξ : K) (h : σ.w380327 → K) (π : k[X])
    (a : Fin β.r → k) : Prop where
  injective : Function.Injective a
  w346957 : w903725 k (aeval ξ π)
  w595605 : ∀ P : v921748 k K, P.1 ξ ≤ 1 → (∀ i, ¬P.1 (aeval ξ π - algebraMap k K (a i)) < 1) →
    w084503 k (aeval ξ π) P = 0
  w825250 : ∀ (P : v921748 k K) (i : Fin β.r), P.1 (aeval ξ π - algebraMap k K (a i)) < 1 →
    ∃ e : Fin (σ.w095456 * β.d), P.v121985 (aeval ξ π - algebraMap k K (a i)) = e.val + 1 ∧
      w084503 k (aeval ξ π) P = e.val ∧ h β.eta ≠ 0 ∧ P.v121985 (h β.eta) + σ.wt β.eta * w963748 k ξ P = 1 ∧
      w279540 ((σ.wt (β.top i e) : ℤ) • w963748 k ξ) (h (β.top i e)) P ∧
      w279540 ((σ.wt (β.bot i e) : ℤ) • w963748 k ξ) (h (β.bot i e)) P
  infinity : ∀ P : v921748 k K, ¬P.1 ξ ≤ 1 → P.v121985 ξ = -1 ∧ P.v121985 (aeval ξ π) = -β.d

end w439130.w250134
