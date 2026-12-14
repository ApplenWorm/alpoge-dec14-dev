module

public import P.M98452
public import P.M08896

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w874615.w761908
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v476373

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)
theorem w283708 {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m q)
    {X : w131897 → w778835 w.D q} (hX : w369767 X) : w225675 (R.w293067 a q X) ≤ sc.T := by
  classical
  obtain ⟨-, hIn, hn⟩ := w774467.v075138 ha
  have hmn : m ≤ sc.n := ha.2.1
  obtain ⟨-, -, g, ⟨-, -, -, w916902⟩, -, w408410⟩ := id ha
  obtain ⟨-, -, w892596⟩ := w774467.w777609 R ha hq hX
  obtain ⟨P, w572634, hP⟩ := v052466.w953472.exists (w816080.depth sc m).ω w892596 (by norm_num)
  have w119660 : P ∈ sc.ω.S := w572634
  rw [hn] at hP
  obtain ⟨E, hE⟩ := w774467.w763269 hc ha hq hX P w119660
  have hτ := sc.w282656
  have w745764 : w.w356504 P m (w816080.depth sc m).τ E (fun _ => w.w623945 1 X) :=
    ⟨hE.1, fun α τ' => (hE.2 α τ').trans (by show sc.τ / 4 ≤ sc.τ; linarith)⟩
  have hd : dist (w.v040221 P (R.w293067 a q X)) (w.v886128.v896483 P m (fun p => a p.2) E) ≤ sc.e := hP E w745764
  have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P w119660
  have w254702 := w.v886128.w555798 P h7 (a := fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) (ϱ := 1)
    (fun p => (w408410 p.2).1) (fun p μ _ => (w408410 p.2).2.2 0 μ) (E := E) (by convert hE.1)
  have w418967 : w225675 (w.v040221 P (R.w293067 a q X)) = w225675 (R.w293067 a q X) := (w.w986725 (hIn w119660) _).2
  have w631905 : w225675 (R.w293067 a q X) ≤ sc.e + w225675 (w.v886128.v896483 P m (fun p => a p.2) E) := by
    rw [← w418967]
    calc w225675 (w.v040221 P (R.w293067 a q X)) = dist (w.v040221 P (R.w293067 a q X)) 0 := rfl
      _ ≤ dist (w.v040221 P (R.w293067 a q X)) (w.v886128.v896483 P m (fun p => a p.2) E) +
          dist (w.v886128.v896483 P m (fun p => a p.2) E) 0 := dist_triangle _ _ _
      _ ≤ sc.e + w225675 (w.v886128.v896483 P m (fun p => a p.2) E) := add_le_add hd le_rfl
  have hcard : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_prod, Fintype.card_unit, one_mul, w.v462080, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have hT := sc.w487912
  have w113289 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.w809109 25 with h | h
    · linarith
    · have h2 : w.w809109 ^ 2 ≤ w.w809109 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have w134757 : (7 : ℝ) ≤ P := by exact_mod_cast h7
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P w119660).2
  have w011886 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have w025899 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by linarith) w768970
  have w418460 : (m : ℝ) * Real.log P ≤ sc.T := by
    have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
    calc (m : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul hm' w025899 w011886 (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.w746105
  have w660186 : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log P ≤ (sc.T / 2) ^ 2 := by
    rw [hcard, mul_assoc]
    calc (Fintype.card w.D : ℝ) * (m * Real.log P) ≤ (sc.T / 4) * sc.T :=
          mul_le_mul (by linarith) w418460 (mul_nonneg (Nat.cast_nonneg _) w011886) (by linarith)
      _ ≤ (sc.T / 2) ^ 2 := by nlinarith
  have hsq : Real.sqrt ((Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log P) ≤ sc.T / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    exact w660186
  have hC : w225675 (w.v886128.v896483 P m (fun p => a p.2) E) ≤ sc.T / 2 := by
    have := w254702
    simp only [NNReal.coe_one, one_mul] at this
    exact this.trans hsq
  have he1 : sc.e ≤ 1 := by
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.w174030]
  linarith

end w920300.v476373.w874615.w761908
