module

public import P.M81153

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w827218

open MvPolynomial w439130.V.w618655 Fintype

variable {ι α β γ : Type} [Fintype α] [Fintype β]

def w223371 {K L : Type} [Field K] [Field L] [Algebra K L] (T : L) (w : ι → K) : Option ι → L :=
  fun o => o.elim T fun i => algebraMap K L (w i)

def w382262 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) {S : Type} [CommRing S]
    (x : Option ι → S) : Fin m → S :=
  fun j => ∑ q, (ℓ j q : S) * w335257 ρ θ u x q

structure Cone {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ : ℕ) (w : ι → K) (θ : α → ι)
    (u : β → ι) (T : L) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  y : L
  Y : MvPolynomial (Option ι) ℤ
  den : MvPolynomial ι ℤ
  size : n + wt + lead ≤ s ∧ w596923 s F ∧ (∀ j q, (ℓ j q).natAbs ≤ s) ∧ v992012 s Y ∧ v992012 s den
  ne_zero : 0 < wt ∧ 0 < lead ∧ aeval w den ≠ 0
  monic : F.Monic
  homogeneous : ∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)
  indep : AlgebraicIndependent ℚ (w382262 ℓ ρ θ u (w223371 T w))
  minimal : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
    P.eval₂ (aeval (w382262 ℓ ρ θ u (w223371 T w))).toRingHom y = 0 ↔ F ∣ P
  integral : ∀ q, ∃ W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ), W.Monic ∧ w596923 s W ∧
    W.eval₂ (aeval (w382262 ℓ ρ θ u (w223371 T w))).toRingHom ((lead : L) * w335257 ρ θ u (w223371 T w) q) = 0
  w151690 : (algebraMap K L (aeval w den)) * y = aeval (w223371 T w) Y ∧
    ∀ o, w223371 T w o ∈ IntermediateField.adjoin (gen (w382262 ℓ ρ θ u (w223371 T w))) {y}

structure v827334 {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ : ℕ) (w : ι → K) (θ : α → ι)
    (u : β → ι) (v : γ → ι) (T : L) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  Δ : MvPolynomial (Fin (n + 2)) ℤ
  num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  N : ℕ
  w083519 : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  base : Fin (n + 2) → Fin N
  product : β × α × α → Fin N
  rel : ℕ → MvPolynomial (Fin N) ℤ
  off : MvPolynomial ι ℤ
  y : L
  size : n + wt + lead ≤ s ∧ w596923 s F ∧ v992012 s Δ ∧ (∀ o, w596923 s (num o)) ∧
    (∀ j q, (ℓ j q).natAbs ≤ s) ∧ v992012 s off ∧ N ≤ s ∧ (∀ k, w596923 s (w083519 k) ∧ w596923 s (eqn k)) ∧
    (∀ i, v992012 s (rel i)) ∧ ∀ i, s ≤ i → rel i = 0
  ne_zero : 0 < wt ∧ 0 < lead ∧ Δ ≠ 0 ∧ aeval w off ≠ 0
  monic : F.Monic ∧ ∀ k, (eqn k).Monic
  homogeneous : Δ.IsHomogeneous Δ.totalDegree ∧
    (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) ∧
    ∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * wt = Δ.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d
  separable : Polynomial.C Δ ∈ Ideal.span {F, F.derivative}
  indep : AlgebraicIndependent ℚ (w382262 ℓ ρ θ u (w223371 T w))
  minimal : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
    P.eval₂ (aeval (w382262 ℓ ρ θ u (w223371 T w))).toRingHom y = 0 ↔ F ∣ P
  w488365 : ∀ o, (num o).eval₂ (aeval (w382262 ℓ ρ θ u (w223371 T w))).toRingHom y =
    aeval (w382262 ℓ ρ θ u (w223371 T w)) Δ * w223371 T w o
  unit : ∃ (i : β) (j : γ) (a : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (k : ℕ),
    a.eval₂ (aeval (w382262 ℓ ρ θ u (w223371 T w))).toRingHom y *
      (w223371 T w none * w223371 T w (some (u i)) * w223371 T w (some (v j))) =
        aeval (w382262 ℓ ρ θ u (w223371 T w)) Δ ^ k
  w964081 : (∀ j, (w083519 (base j)).eval₂ (aeval (w382262 ℓ ρ θ u (w223371 T w))).toRingHom y =
      aeval (w382262 ℓ ρ θ u (w223371 T w)) Δ * w382262 ℓ ρ θ u (w223371 T w) j) ∧
    ∀ q, (w083519 (product q)).eval₂ (aeval (w382262 ℓ ρ θ u (w223371 T w))).toRingHom y =
      aeval (w382262 ℓ ρ θ u (w223371 T w)) Δ * ((lead : L) * w335257 ρ θ u (w223371 T w) q)
  w275331 : ∀ k, (eqn k).eval₂ (aeval (w382262 ℓ ρ θ u (w223371 T w))).toRingHom
    ((w083519 k).eval₂ (aeval (w382262 ℓ ρ θ u (w223371 T w))).toRingHom y / aeval (w382262 ℓ ρ θ u (w223371 T w)) Δ) = 0
  relations : RingHom.ker (aeval (R := ℚ) fun k => (w083519 k).eval₂ (aeval (w382262 ℓ ρ θ u (w223371 T w))).toRingHom y /
      aeval (w382262 ℓ ρ θ u (w223371 T w)) Δ) =
    Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i))
  closed : IsIntegrallyClosed (w364882.w978860 fun k => (w083519 k).eval₂ (aeval (w382262 ℓ ρ θ u (w223371 T w))).toRingHom y /
      aeval (w382262 ℓ ρ θ u (w223371 T w)) Δ)
  w069986 : ∀ (L' : Type) [Field L'] (x : ι → L'), w440010 w x → aeval x off ≠ 0 →
    ∃ (t : Fin (n + 2) → L') (y : L'), aeval t Δ ≠ 0 ∧ F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x

section
variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {s ρ n : ℕ} {w : ι → K} {θ : α → ι}
  {u : β → ι} {v : γ → ι} {T : L}

def v827334.v080867 (M : v827334 s ρ w θ u v T n) : Fin M.N → L :=
  fun k => (M.w083519 k).eval₂ (aeval (w382262 M.ℓ ρ θ u (w223371 T w))).toRingHom M.y /
    aeval (w382262 M.ℓ ρ θ u (w223371 T w)) M.Δ

structure w838412 (s' : ℕ) (M : v827334 s ρ w θ u v T n) where
  res : MvPolynomial (Fin (n + 1)) ℤ
  rel : ℕ → MvPolynomial (Fin M.N) ℤ
  size : v992012 s' res
  ne_zero : res ≠ 0
  w018069 : ∀ i, aeval M.v080867 (rel i) = 0
  smooth : ∀ (k : Type) [Field k] (z : Fin M.N → k), (∀ i, aeval z (rel i) = 0) → aeval (z ∘ M.base) M.Δ = 0 →
    aeval (z ∘ M.base ∘ Fin.succ) res ≠ 0 → w106353 (n + 2) rel z (· ≠ 0)
end

def w183419 : Prop := ∀ G, w767388 G → w439130.w611278.w960669.v483322 G → ∀ (E : w198150) (s ρ : ℕ) (ι α β : Type) [Fintype ι]
  [Fintype α] [Fintype β] [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (T : E.τ → α), E.w889322 s w →
  card α + card β + ρ ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 →
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra E.K L) (X : L) (n : ℕ), Transcendental E.K X ∧
      Nonempty (Cone (G^[99 ^ 2] s) ρ w θ u X n)

def w795571 : Prop := ∀ G, w767388 G → w439130.w611278.w960669.v483322 G → ∀ (E : w198150) (s ρ n : ℕ) (ι α β γ L : Type)
  [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (X : L), E.w889322 s w → card α + card β + ρ ≤ s → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
    Transcendental E.K X →
    Cone s ρ w θ u X n → Nonempty (v827334 (G^[99 ^ 2] s) ρ w θ u v X n)

def w888031 : Prop := ∀ G, w767388 G → ∀ (s ρ n : ℕ) (ι α β γ K L : Type) [Fintype α] [Fintype β] [Field K]
  [Field L] [CharZero L] [Algebra K L] (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (X : L),
    v827334 s ρ w θ u v X n → ∃ M : v827334 (G^[99 ^ 2] s) ρ w θ u v X n,
      M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0

def w265599 : Prop := w824930 → ∀ G, w767388 G → w439130.w611278.w960669.v483322 G → ∀ (s ρ n : ℕ) (ι α β γ K L : Type)
  [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L] (w : ι → K) (θ : α → ι) (u : β → ι)
  (v : γ → ι) (X : L) (M : v827334 s ρ w θ u v X n), M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0 →
    Nonempty (w838412 (G^[99 ^ 2] s) M)

end w439130.w611278.w960669.w827218
