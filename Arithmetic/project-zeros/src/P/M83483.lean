module

public import P.M70871
public import P.M57989
public import P.M97616
public import P.M46026

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w083733

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w528687 {σ : Type} (a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    Nat.Primes → (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun P i => Sum.elim (fun α j μ => min (a P (α, i.2) j μ) θ) (fun α j μ => a P (α, i.2) j μ - θ) i.1

omit [IsGalois ℚ L] in
theorem w453342 {ω : v052466} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) :
    w263960 ω S n (w528687 a θ) := by
  obtain ⟨h1, -, h3⟩ := ha
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, h3⟩
  · obtain ⟨hst, -⟩ := h1 P hP
    rintro ⟨α | α, τ⟩ <;> obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hst (α, τ)
    · refine ⟨fun i => (hm i).min measurable_const, ⟨B, fun i μ => (min_le_left _ _).trans (hB i μ)⟩,
        fun i μ => min_le_min_right _ (hmono i μ), fun i hi => ?_⟩
      funext μ
      simp [w528687, hz i hi]
    · refine ⟨fun i => (hm i).sub measurable_const, ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
        fun i μ => tsub_le_tsub_right (hmono i μ) _, fun i hi => ?_⟩
      funext μ
      simp [w528687, hz i hi]
  · obtain ⟨-, hb⟩ := h1 P hP
    rintro ⟨α | α, τ⟩ i μ
    · exact (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans (hb (α, τ) i μ)
    · exact (NNReal.coe_le_coe.mpr tsub_le_self).trans (hb (α, τ) i μ)
  · have e : Fintype.card ((σ ⊕ σ) × (L ≃ₐ[ℚ] L)) = 2 * Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]; ring
    rw [e]; push_cast; exact hσ

open Classical in
theorem w431347 {w : w178017 L} {ω : v052466} {S : ℝ} (hS : 1 ≤ S) (hω : w.w231743 ω) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (w158248 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α)
    (w619423 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {X : ∀ α, w131897 → w778835 w.D (q α)} (hX : w369767 fun o α => X α o) :
    w.w733139 ω S n a (w620349 w X) := by
  obtain ⟨hA, hcard, w463900⟩ := ha
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (w620349 w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • w136914 (w.v072991 1) (X α.1 o) = α.2 • w136914 (w.v072991 1) (X α.1 o')
      rw [h']⟩
  refine ⟨hV, hcard, fun P hP => ⟨(hA P hP).1, (hA P hP).2, w463900 P hP, ?_⟩⟩
  have hSp : P ∈ w.w467740 := hω (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with w880091
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ α, Q ≤ q α := fun α => max_le (w158248 α P hP) (Nat.ceil_le.2 (w619423 α P hP))
  obtain ⟨E, hE⟩ := w.w715382 hSp n Q hPQ hQ X hX
  have w307765 : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have w146646 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have w032394 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ v918804 S := by
    rw [div_le_iff₀ w307765, w883580.v918804, inv_pow]
    have w264161 : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left w146646 (inv_nonneg.2 w264161.le)
  refine ⟨E, by convert hE.1, fun α => ?_⟩
  exact (hE.2 α.1 α.2).trans w032394

open Classical in
theorem w334490 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.w323743 ω S n q) (hq' : w.w323743 ω S n q') (w985840 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (w619423 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {Z : w131897 → (α : σ) → w778835 w.D (q α)} {X' : w131897 → (α : σ) → w778835 w.D (q' α)} (w437781 : w369767 (v908891 Z X')) :
    w.w733139 ω S n (w528687 a θ) (w620349 w fun γ o => v265048.w184158 Z X' γ o) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have w264161 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have w529567 : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q q' γ := by
    rintro (α | α) P hP
    · have h0 : (0 : ℝ) ≤ q' α := Nat.cast_nonneg _
      calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α := w619423 α P hP
        _ = q' α * 1 := (mul_one _).symm
        _ ≤ q' α * S ^ 20 := mul_le_mul_of_nonneg_left w264161 h0
        _ ≤ q α := w985840 α
    · exact w619423 α P hP
  have w604799 : w.w323743 ω S n (Sum.elim q q') := fun γ => by
    cases γ with
    | inl α => exact hq α
    | inr α => exact hq' α
  have w158248 : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ Sum.elim q q' γ := fun γ P hP => by
    have hf := (w604799 γ).2 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
    have w773064 := pow_pos hP0 n
    have h4 : ((P : ℕ) : ℝ) ^ n ≤ 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by
      calc ((P : ℕ) : ℝ) ^ n = ((P : ℕ) : ℝ) ^ n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := mul_le_mul_of_nonneg_left (by linarith) w773064.le
        _ = 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by ring
    have h5 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ ((Sum.elim q q' γ : ℕ) : ℝ) := by
      push_cast; exact h4.trans hf
    exact_mod_cast h5
  have hU : w369767 fun o γ => v265048.w184158 Z X' γ o := v265048.w620812 w437781
  convert w431347 (σ := σ ⊕ σ) (a := w528687 a θ) (q := Sum.elim q q')
    (X := fun γ o => v265048.w184158 Z X' γ o) hS hreg.2.1 (w453342 ha hσ θ) w158248 w529567 (by convert hU)

end w920300.v493898.w083733
