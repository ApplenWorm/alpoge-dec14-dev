import P.M63176

noncomputable section

open w439130.V.w052580 w439130.w633140

namespace w439130.w691679

variable {L K : Type} [Field L] [Field K] [Algebra L K] {t p m : ℕ}

variable (L) in
def v489398 (c : Fin t → K) (y : Fin t → Fin p → K) : ⋀[K]^p Ω[K⁄L] := ∑ a, c a • w172914 L p (y a)

def w248041 (O : ValuationSubring K) (ω : ⋀[K]^p Ω[K⁄L]) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K), (∀ a, c a ∈ O) ∧ ω = v489398 L (fun a => c a / ∏ i, y a i) y

def w119994 (O : ValuationSubring K) (η : w187923 L K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
    η = ∑ a, (c a / ∏ e, ∏ i, y a e i) • (PiTensorProduct.tprod K fun e => w172914 L p (y a e) : w187923 L K p m)

def v532100 (m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : K) : w187923 L K p m :=
  f • (PiTensorProduct.tprod K fun _ => ω : w187923 L K p m)

def w258338 {X : v827334 L K} (Δ : w546665 X) (n m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  w816067 L p m (fun i => v532100 m ω (f i)) ∧ ∀ i b (q : PrimeSpectrum (X.w667821 b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (ι : _), w669663 Δ b q z ι ∧ w126180 Δ (X.w461946 b q) z ι (v532100 m ω (f i))

def w754510 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (t p : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K), Nonempty (v827334 L K) →
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → w248041 O (v489398 L c y)) →
    ∑ a, w172914 L (p + 1) (Fin.cons (c a) (y a)) = 0

def w265516 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L])
  (f : Fin (p + 2) → K), Nonempty (v827334 L K) → v532100 m ω (f 0) ≠ 0 →
  (∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → w119994 O (v532100 m ω (f i))) →
    ¬ AlgebraicIndependent L fun i : Fin (p + 1) => f i.succ / f 0

def w101886 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L])
  (f : Fin (p + 1) → K), Nonempty (v827334 L K) → w816067 L p m (fun i => v532100 m ω (f i)) →
  (∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → w119994 O (v532100 m ω (f i))) →
    ∃ a : K, ω = a • w172914 L p fun i => f i.succ / f 0

def w012717 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : v827334 L K)
  (Δ : w546665 X) (n : ℕ), w466639 Δ n →
    (w134794 Δ ↔ ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : _), w258338 Δ n m ω f)

def w750062 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : v827334 L K),
  v316879 X → (w287317 L K ↔ ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : Fin (p + 1) → K), 0 < p ∧
    w816067 L p m (fun i => v532100 m ω (f i)) ∧ ∀ i b q, w818004 L p m (X.w461946 b q) (v532100 m ω (f i)))

end w439130.w691679
