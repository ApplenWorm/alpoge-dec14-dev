module

public import P.M63323

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w795571.v612257

open MvPolynomial w439130.V.w618655 Fintype w439130.w364882

def w741474 : Prop := ∀ G, w767388 G → w439130.w611278.w960669.v483322 G → ∀ (E : w198150) (s : ℕ)
  (F : Polynomial (MvPolynomial E.τ ℤ)) (Y : E.K) (κ : Type) [Fintype κ] (x : κ → E.K),
  card E.τ ≤ s → card κ ≤ s → F.Monic → w596923 s F →
  (∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P) →
  (∀ l, x l ∈ gen (fun o : Option E.τ => o.elim Y E.y) ∧
    IsIntegral (w978860 fun o : Option E.τ => o.elim Y E.y) (x l) ∧ w854558 s E.y (x l)) →
  ∃ (N : ℕ) (P W : κ → Polynomial (MvPolynomial E.τ ℤ)), 0 < N ∧ N ≤ G^[40] s ∧
    F.resultant F.derivative F.natDegree (F.natDegree - 1) ≠ 0 ∧
    ∀ l, w596923 (G^[40] s) (P l) ∧ w596923 (G^[40] s) (W l) ∧ (W l).Monic ∧
      (P l).eval₂ (aeval E.y).toRingHom Y =
        (N : E.K) * aeval E.y (F.resultant F.derivative F.natDegree (F.natDegree - 1)) * x l ∧
      (W l).eval₂ (aeval E.y).toRingHom ((N : E.K) * x l) = 0

def w299583 : Prop := ∀ (K : Type) [Field K] [CharZero K] (ι μ : Type) (w : ι → K) (v : μ → K),
  (∀ l, w l ∈ w978860 v) → (∀ k, v k ∈ gen w ∧ IsIntegral (w978860 w) (v k)) →
  (∀ x ∈ gen w, IsIntegral (w978860 w) x → x ∈ w978860 v) → IsIntegrallyClosed (w978860 v)

def w993573 : Prop := ∀ (σ : Type) (s wt : ℕ) (F : Polynomial (MvPolynomial σ ℤ)), F.Monic →
  w596923 s F → (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) →
  (F.resultant F.derivative F.natDegree (F.natDegree - 1)).IsHomogeneous (F.natDegree * (F.natDegree - 1) * wt) ∧
    v992012 (8 * s ^ 2) (F.resultant F.derivative F.natDegree (F.natDegree - 1))

end w439130.w611278.w960669.w795571.v612257
