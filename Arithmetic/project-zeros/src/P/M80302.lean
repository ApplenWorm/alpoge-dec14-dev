module

public import P.M57269
public import P.M00967
public import P.M82972

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w535383

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}

theorem w973936 (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q)
    (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q') (hX : R.w903134 X w698149)
    (hT : ∀ k, w733139 w231743.w R.sc' R.w229224 R.B' w231743.w246276 (w342988 w231743.a₀ (R.S k))) (hA : w668408 w231743.w R.sc' w231743.w246276 w231743.q) :
    R.w654339 X = w538969 R X ⊞₂ w948307 R X ∧ w521195 (R.w654339 X) ∧ 0 ≤ v384309 R.w120706 R.supp := by
  haveI := w231743.w107780
  have hU : w369767 fun o k => X k o := by
    have h1 : w369767 (v908891 (fun o k => X k o) (fun o b => w698149 b o)) := hX
    exact w063112.w812984 h1
  have hN : ∀ k, w521195 (R.ℛ.w293067 (w342988 w231743.a₀ (R.S k)) w231743.q (X k)) := fun k =>
    R.ℛ.w252960 (X k) (hT k) hA (R.w208513 hX k)
  have hF : ∀ k, v050344 (X k) (R.ℛ.w293067 (w342988 w231743.a₀ (R.S k)) w231743.q (X k)) := fun k =>
    R.ℛ.fix (X k) (hT k) hA (R.w208513 hX k)
  refine ⟨?_, ?_, ?_⟩
  · exact v476373.w490051 (Γ := fun _ => w778835 w231743.w.D w231743.q) hU _ hN hF
  · exact w497097.w124672 w231743.w _ _ fun k _ => hN k
  · refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (R.w120706 p).w017880
    simp only [Ext.w866283]
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

end w535383

end w920300
