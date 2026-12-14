module

public import P.M70871
public import P.M46026
public import P.M77328
public import P.M83483
public import P.M09719

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w996518.split {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.w323743 ω S n q) (hq' : w.w323743 ω S n q') (w985840 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (w619423 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2) (h : w996518 w ω S n a q B e) :
    w996518 w ω S n (fun P i => Sum.elim (fun α j μ => min (a P (α, i.2) j μ) θ)
        (fun α j μ => a P (α, i.2) j μ - θ) i.1) (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  have w088852 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.w231743 ω := hreg.2.1
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have h1 : (Fintype.card σ : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      rw [Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ hG
    have h0 : (0 : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := Nat.cast_nonneg _
    linarith
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, w437781, w750698, w094024, hXI, hIX⟩ := v265048.w410697 (D := w.D) q q'
  have w336062 : w369767 Z := (w250976.1 w437781).1
  have w815779 : w369767 X' := (w250976.1 w437781).2.1
  have hst' := w083733.w453342 ha hσ θ
  refine w435966.w220493 hst' hω (X := fun γ o => v265048.w184158 Z X' γ o) (v265048.w620812 w437781) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, w435530, w496738⟩ :=
    h (fun α o => w251105 (w.v072991 1) (Z o α) (w136914 (w.v072991 1) (X' o α))) (v265048.w617326 (w.v072991 1) w437781)
  have w523757 := v265048.w096924 w336062 hS0.le (fun α => (hq α).1) hcard
  have w674471 := v265048.w096924 w815779 hS0.le (fun α => (hq' α).1) hcard
  have w521087 : H (w886509 I) ≤ S ^ 2 := (w899499 w336062.1 w094024).trans w523757.1
  have w962607 : H (w886509 I') ≤ S ^ 2 := (w899499 w815779.1 hIX).trans w674471.1
  obtain ⟨y, hy, w892596⟩ := w.w537681 hreg hy₀ hB w336062.1 w815779.1 w523757.1 w674471.1 w521087 w962607 hθ hTS.le
  have key := fun P (hP : P ∈ ω.S) =>
    w083733.w167505 hreg ha hσ hq hq' w985840 w619423 hθ hTS hd w437781 w750698 w094024 hXI hIX w496738 y hP
  choose! E hE w005232 using key
  refine w.w890109 hreg
    (w083733.w334490 hreg ha hσ θ hq hq' w985840 w619423 w437781) hy le_rfl E hE hf₀
    (by linarith) w435530 ?_
  exact v052466.w953472.mono ω w892596 le_rfl fun P hP hg => w005232 P hP hg


end w920300.v493898
