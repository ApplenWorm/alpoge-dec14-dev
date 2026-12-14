import P.M14733

noncomputable section

open MvPolynomial

namespace w439130.w705092.Cone

def symm {R ι : Type} [CommRing R] [Fintype ι] (a : ι → R) (n : ℕ) (k : Fin n) : R :=
  (Finset.univ.val.map a).esymm (k + 1) ^ (n.factorial / (k + 1))

def v783835 : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [Nonempty ι] (a : ι → L) (n : ℕ), Fintype.card ι ≤ n →
  (∀ O : ValuationSubring L, (∀ i, ∃ k, O.valuation (a i) ^ n.factorial ≤ O.valuation (symm a n k)) ∧
    ∀ k, ∃ i, O.valuation (symm a n k) ≤ O.valuation (a i) ^ n.factorial) ∧
  ∀ (K : Type) [Field K] [Algebra K L] [IsGalois K L], (∀ σ : L ≃ₐ[K] L, ∃ e : ι ≃ ι, σ ∘ a = a ∘ e) →
    ∀ k, symm a n k ∈ (algebraMap K L).range

namespace System
variable (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)

def w465190 (i : ι) (p : Fin Q.N) : R := if p ∈ Q.w739387 then z i p ^ (Q.W / (Q.wt p).toNat) else 0
def v798554 (i : ι) (p : Option (Fin Q.N) × Option (Fin Q.q)) : R :=
  p.1.elim 1 (z i) * p.2.elim 1 fun l => aeval (z i) (Q.δ (S i) l)
def v952775 (t : ι → Fin Q.N) : R := ∏ i, Q.w465190 z i (t i)
def den (t : ι × (ι → Fin Q.N)) : R := ∏ i ∈ Finset.univ.erase t.1, Q.w465190 z i (t.2 i)
def w757149 (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) : R := ∏ i, Q.v798554 S z i (t i)
def v392561 (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) : R :=
  aeval (z t.1.1) (Q.δ (S t.1.1) t.1.2) * ∏ i ∈ Finset.univ.erase t.1.1, Q.v798554 S z i (t.2 i)

end System

def v595967 : Prop := ∀ (Q : System) (L ι : Type) [Field L] [CharZero L] [Fintype ι] [DecidableEq ι]
  (S : ι → Fin Q.r) (z : ι → Fin Q.N → L) (x : Fin Q.N → L), Q.v602443 → Q.w884527 x →
  Q.w382262 x = Set.range (fun i => (S i, z i)) → (∃ t, Q.v952775 z t ≠ 0) ∧ (∃ t, Q.den z t ≠ 0) ∧ (∃ t, Q.v392561 S z t ≠ 0) ∧
    ∀ O : ValuationSubring L, (∀ t, ∃ t', O.valuation (Q.v392561 S z t) ≤ O.valuation (Q.w757149 S z t')) ∧
      (∀ a, Q.w098372 x O a ↔ ∀ t', ∃ t, O.valuation (a ^ Q.W * Q.den z t') ≤ O.valuation (Q.v952775 z t)) ∧
      (Q.w767388 x O ↔ ∃ t', ∀ t, O.valuation (Q.w757149 S z t) ≤ O.valuation (Q.v392561 S z t'))

def w106076 : Prop := ∀ (Q : System) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin Q.N → K), Q.v602443 →
  Q.w884527 x → (Q.w382262 x).Finite ∧ ∃ T : Finset K, ∀ R : Subalgebra ℚ K, (T : Set K) ⊆ R → ∃ (x' : Fin Q.N → R)
    (z : Q.w382262 x → Fin Q.N → R), (∀ p, (x' p : K) = x p) ∧ (∀ i p, (z i p : K) = i.1.2 p) ∧
      ∀ (L : Type) [Field L] (ρ : R →+* L), Q.w884527 (ρ ∘ x') ∧ Q.w382262 (ρ ∘ x') = Set.range fun i => (i.1.1, ρ ∘ z i)

def w072757 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  [Algebra.IsAlgebraic K L] (T₀ : Finset K) (T : Finset L), ∃ (R₀ : Subalgebra ℚ K) (R : Subalgebra ℚ L) (j : R₀ →+* R),
    R₀.FG ∧ (T₀ : Set K) ⊆ R₀ ∧ (T : Set L) ⊆ R ∧ (∀ a, (j a : L) = algebraMap K L a) ∧
      ∀ (M : Type) [Field M] [IsAlgClosed M] (ρ₀ : R₀ →+* M), ∃ ρ : R →+* M, ρ.comp j = ρ₀

def w398902 : Prop := ∀ (Q : System) (L M : Type) [Field L] [Field M] (ρ : L →+* M) (x : Fin Q.N → L),
  (Q.w884527 (ρ ∘ x) ↔ Q.w884527 x) ∧ (∀ z ∈ Q.w382262 x, (z.1, ρ ∘ z.2) ∈ Q.w382262 (ρ ∘ x)) ∧
  (Q.v149832 x → Q.v149832 (ρ ∘ x) ∧ (Q.w382262 (ρ ∘ x)).encard = (Q.w382262 x).encard ∧ ∀ O : ValuationSubring M,
    (∀ a, Q.w098372 (ρ ∘ x) O (ρ a) ↔ Q.w098372 x (O.comap ρ) a) ∧ (Q.w767388 (ρ ∘ x) O ↔ Q.w767388 x (O.comap ρ)))

def w958967 : Prop := w541206.w428741 → w106076
def w397445 : Prop := v783835 → v595967 → w106076 → w072757 → w398902 → w541206.w209592

end w439130.w705092.Cone
