module

public import P.M22798

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w933630
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w984523 {m q q' : ℕ} [NeZero q] [NeZero q'] {a a' : w354910 L} (ha : w733139 w sc c B m a)
    (ha' : w733139 w sc c B m a') (hq : w668408 w sc m q) (hq' : w668408 w sc m q') {X : w131897 → w778835 w.D q}
    {Y : w131897 → w778835 w.D q'} (hX : w369767 X) (hY : w369767 Y) :
    w.w937997 (w816080.depth sc m) (fun p : Fin 2 × (L ≃ₐ[ℚ] L) => ![a, a'] p.1 p.2)
      ![w.w623945 1 X, w.w623945 1 Y] (R.w293067 a q X ⊞₂ R.w293067 a' q' Y) := by
  haveI w423175 : ∀ i : Fin 2, NeZero (![q, q'] i) := by
    intro i
    fin_cases i
    · simpa using (inferInstance : NeZero q)
    · simpa using (inferInstance : NeZero q')
  let w946805 : ∀ i : Fin 2, w131897 → w778835 w.D (![q, q'] i) :=
    Fin.cases (motive := fun i => w131897 → w778835 w.D (![q, q'] i)) X
      (Fin.cases (motive := fun i => w131897 → w778835 w.D (![q, q'] i.succ)) Y fun j => j.elim0)
  have hT : (Fintype.card (Fin 2) : ℝ) ≤ sc.T := by
    have := sc.w487912
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have h := R.w973593 (ν := Fin 2) m ![a, a'] ![q, q'] w946805 (fun _ => 1) hT
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) (fun _ => le_rfl)
  have w054073 : (fun p : Fin 2 × (L ≃ₐ[ℚ] L) => (fun _ : Fin 2 => (1 : ℝ≥0)) p.1 • ![a, a'] p.1 p.2) =
      fun p : Fin 2 × (L ≃ₐ[ℚ] L) => ![a, a'] p.1 p.2 := by
    funext p
    exact one_smul _ _
  have w329077 : (fun i => w.w623945 1 (w946805 i)) = ![w.w623945 1 X, w.w623945 1 Y] := by
    funext i
    fin_cases i <;> rfl
  have w046396 : w381257 Finset.univ (fun i : Fin 2 => (fun _ : Fin 2 => (1 : ℝ≥0)) i • R.w293067 (![a, a'] i) (![q, q'] i) (w946805 i)) =
      R.w293067 a q X ⊞₂ R.w293067 a' q' Y := by
    rw [w352282.w540025]
    simp only [one_smul]
    rfl
  rw [w054073, w329077, w046396] at h
  exact h

end w920300.v476373.w933630
