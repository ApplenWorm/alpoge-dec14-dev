module

public import P.M70871
public import P.M95510
public import P.M75994
public import P.M19182

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w381111

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466 w920300.v493898

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w440000 {w : w178017 L} {ω : v052466} {S : ℝ} (hS : 1 ≤ S) (hω : w.w231743 ω) {n : ℕ} {σ : Type}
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
theorem w778024 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : w263960 ω S n (c • a)) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.w323743 ω S n q)
    (w619423 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : w996518 w ω S n a q B e) :
    w996518 w ω S n (c • a) q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have w158248 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α := fun α P hP => by
    have w604799 := (hq α).2 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
    have w773064 := pow_pos hP0 n
    have w264161 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by push_cast; nlinarith
    exact_mod_cast this
  intro X hX
  exact w178017.w463243.smul hreg (w440000 hS hreg.2.1 ha w158248 w619423 hX) hc (w440000 hS hreg.2.1 hca w158248 w619423 hX)
    hB he hce (h X hX)

end w920300.v493898.w381111
