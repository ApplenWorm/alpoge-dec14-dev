module

public import P.M88451

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w795571

open MvPolynomial w439130.V.w618655 Fintype w439130.w611278.w960669.w827218

section
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

def w762582 (C : w827218.Cone s ρ w θ u T n) : Fin (n + 2) → L := w382262 C.ℓ ρ θ u (w223371 T w)

def w021680 (C : w827218.Cone s ρ w θ u T n) (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) : L :=
  P.eval₂ (aeval (w762582 C)).toRingHom C.y

end

def v413650 : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ n : ℕ) (ι α β : Type)
  [Fintype α] [Fintype β] (w : ι → K) (θ : α → ι) (u : β → ι) (T : L), Transcendental K T →
    ∀ C : w827218.Cone s ρ w θ u T n, ∃ c : K, C.y = algebraMap K L c * T ^ C.wt

def v612257 : Prop := v413650 → ∀ G, w767388 G → w439130.w611278.w960669.v483322 G → ∀ (E : w198150) (s ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.w889322 s w → card α + card β + ρ ≤ s → Transcendental E.K X →
  ∀ C : w827218.Cone s ρ w θ u X n, ∃ (D : MvPolynomial (Fin (n + 2)) ℤ) (N : ℕ)
    (w083519 eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (base : Fin (n + 2) → Fin N)
    (product : β × α × α → Fin N) (rel : ℕ → MvPolynomial (Fin N) ℤ),
    (v992012 (G^[2000] s) D ∧ N ≤ G^[2000] s ∧
      (∀ k, w596923 (G^[2000] s) (w083519 k) ∧ w596923 (G^[2000] s) (eqn k)) ∧
      (∀ i, v992012 (G^[2000] s) (rel i)) ∧ ∀ i, G^[2000] s ≤ i → rel i = 0) ∧
    D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧ Polynomial.C D ∈ Ideal.span {C.F, C.F.derivative} ∧
    (∀ k, (eqn k).Monic) ∧
    (∀ j, w021680 C (w083519 (base j)) = aeval (w762582 C) D * w762582 C j) ∧
    (∀ q, w021680 C (w083519 (product q)) = aeval (w762582 C) D * ((C.lead : L) * w335257 ρ θ u (w223371 X w) q)) ∧
    (∀ k, (eqn k).eval₂ (aeval (w762582 C)).toRingHom (w021680 C (w083519 k) / aeval (w762582 C) D) = 0) ∧
    RingHom.ker (aeval (R := ℚ) fun k => w021680 C (w083519 k) / aeval (w762582 C) D) =
      Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∧
    IsIntegrallyClosed (w364882.w978860 fun k => w021680 C (w083519 k) / aeval (w762582 C) D)

def w673210 : Prop := v413650 → ∀ G, w767388 G → w439130.w611278.w960669.v483322 G → ∀ (E : w198150) (s ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.w889322 s w → card α + card β + ρ ≤ s → Transcendental E.K X →
  ∀ C : w827218.Cone s ρ w θ u X n, ∃ (D : MvPolynomial (Fin (n + 2)) ℤ)
    (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
    v992012 (G^[2000] s) D ∧ (∀ o, w596923 (G^[2000] s) (num o)) ∧ D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧
    (∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * C.wt = D.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d) ∧
    ∀ o, w021680 C (num o) = aeval (w762582 C) D * w223371 X w o

def v757890 : Prop := v413650 → ∀ G, w767388 G → w439130.w611278.w960669.v483322 G → ∀ (E : w198150) (s g ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.w889322 s w → card α + card β + ρ ≤ s → s ≤ g → Transcendental E.K X →
  ∀ (C : w827218.Cone s ρ w θ u X n) (D : MvPolynomial (Fin (n + 2)) ℤ)
    (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
    v992012 g D → (∀ o, w596923 g (num o)) → D ≠ 0 → D.IsHomogeneous D.totalDegree →
    (∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * C.wt = D.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d) →
    (∀ o, w021680 C (num o) = aeval (w762582 C) D * w223371 X w o) →
    ∀ a b : ι, w a ≠ 0 → w b ≠ 0 → ∃ (D' : MvPolynomial (Fin (n + 2)) ℤ)
      (p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      v992012 (G^[2000] g) D' ∧ w596923 (G^[2000] g) p ∧ D' ≠ 0 ∧ D'.IsHomogeneous D'.totalDegree ∧
      w021680 C p * (w223371 X w none * w223371 X w (some a) * w223371 X w (some b)) = aeval (w762582 C) D'

end w439130.w611278.w960669.w795571
