module

public import P.M80458

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w541013

open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : w541013 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def w377375 (w683382 : κ → ι) {q q' : ℕ} (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q') :
    κ → w131897 → w778835 E.w.D q :=
  fun k => E.w.w425505 1 (X k) fun o => -E.w.w623945 1 (w698149 (w683382 k)) o

def w837242 (w683382 : κ → ι) {q q' : ℕ} (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q') :
    E.w.W.M.F :=
  w851296 E.w.W fun o => fun k => E.w377375 w683382 X w698149 k o

def w343060 (w683382 : κ → ι) (N : ℕ) {q q' : ℕ} (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q') :
    E.w.W.M.F :=
  w851296 E.w.W fun o => ((fun b => w909024 (E.w.v072991 1) N (E.w.w623945 1 (w698149 b) o)), fun k => E.w377375 w683382 X w698149 k o)

def w874025 (κ : Type) [Fintype κ] (q : ℕ) : ℝ := Fintype.card κ * Fintype.card E.w.D * Real.log q

def w797488 (w683382 : κ → ι) (Θ : ι → w354910 L) (s : ℝ) {q q' : ℕ} [NeZero q'] (X : κ → w131897 → w778835 E.w.D q)
    (w698149 : ι → w131897 → w778835 E.w.D q') : E.w.W.M.F :=
  w381257 Finset.univ (fun b => E.A • E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂ s.toNNReal • E.w837242 w683382 X w698149

def w820842 (w568087 : ℕ) (w683382 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q)
    (w698149 : ι → w131897 → w778835 E.w.D q') : Prop :=
  1 ≤ m ∧ (m : ℝ) ≤ E.Z ∧ w369767 (fun o => ((fun k => X k o), fun b => w698149 b o)) ∧
    (Fintype.card ι : ℝ) ≤ E.Z ^ w568087 ∧ (Fintype.card κ : ℝ) ≤ E.Z ^ w568087 ∧
    E.w874025 κ q ≤ E.Z ^ w568087 ∧ E.w874025 ι q' ≤ E.Z ^ w568087 ∧ w668408 E.w E.sc m q ∧ w668408 E.w E.sc m q' ∧
    (Fintype.card E.w.D : ℝ) * q' ≤ E.sc.τ * q / 32 ∧ q * E.Υ ≤ E.top ∧ q' * E.Υ ≤ E.top

end w920300.w541013

end
