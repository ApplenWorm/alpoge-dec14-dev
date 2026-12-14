module
public import P.M14122
public import P.M18009
public import P.M94480
public import P.M33631

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w665743.w904927
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

def w236693 : Prop :=
  ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {q : ℕ} [NeZero q]
    {D₁ R₁ o ε D R : ℝ}, v568754 w sc h η P (fun _ => q) D₁ R₁ o ε → w648824.w841544 sc → Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (w.w514595 sc Q ((P α).w321324 h η))) →
    D₁ ≤ D → R₁ ≤ R →
    ∀ (J : ∀ α, w.w514595 sc q ((P α).w321324 h η)) (X : ∀ α, w131897 → ZMod q), w369767 (fun ω α => X α ω) →
      w.v090508 (w.v377735 J X) R D (o + ε * Real.sqrt (Fintype.card σ) + 2 * (Fintype.card σ : ℝ) / sc.T)

theorem w488316 : w236693 := by
  intro w sc h η σ _ _ P q _ D₁ R₁ o ε D R st hT w679150 hQ hD hR J X hX
  choose ζ hζ _ using fun α => w648824.w985539 hT w679150 (J α)
  have hcell : ∀ α, dist ((st.ζ α).Y (X α)) ((J α).Y (X α)) ≤ 2 / sc.T := by
    intro α
    obtain ⟨Q, _, w146387, w376242, ⟨w755196⟩⟩ := hQ α
    have hn := w648824.w831460 w146387 w376242 w755196 (st.ζ α) (ζ α) (X α) ((w834876.mp hX).1 α)
    have hY : (ζ α).Y (X α) = (J α).Y (X α) := congrArg (fun F : w889322 w (ZMod q) => F.Y (X α)) (hζ α)
    rw [← hY]
    exact hn
  have hpi : dist ((w889322.v361912 fun α => (st.ζ α).tow889322).Y fun o α => X α o) (w.v377735 J X) ≤
      (Fintype.card σ : ℝ) * (2 / sc.T) := by
    show dist (w381257 Finset.univ fun α => (st.ζ α).Y (X α)) (w381257 Finset.univ fun α => (J α).Y (X α)) ≤ _
    refine (w920300.w568902.w196889 Finset.univ _ _).trans ?_
    calc ∑ α, dist ((st.ζ α).Y (X α)) ((J α).Y (X α)) ≤ ∑ _α : σ, 2 / sc.T :=
          Finset.sum_le_sum fun α _ => hcell α
      _ = (Fintype.card σ : ℝ) * (2 / sc.T) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : dist (st.y.Y fun o α => X α o) (w.v377735 J X) ≤
      ε * Real.sqrt (Fintype.card σ) + (Fintype.card σ : ℝ) * (2 / sc.T) :=
    (dist_triangle _ _ _).trans (add_le_add (st.w305471 _ hX) hpi)
  refine w178017.v090508.mono _ (w178017.v090508.w586441 _ (st.rat _ hX) hd) hR hD (le_of_eq ?_)
  ring

end w920300.w665743.w904927
