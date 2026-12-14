module
public import P.M14479
public import P.M22426
public import P.M29147

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Shapes
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

private theorem w178017.v753664.swap {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hst : w263960 ω S n fun P => Sum.elim (a P) (a' P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.v753664 ω S n (fun P => Sum.elim (a P) (a' P)) β (Sum.elim q q') B e) :
    w.v753664 ω S n (fun P => Sum.elim (a' P) (a P)) β (Sum.elim q' q) B e := by
  have h1 := (h.w472422 (q' := fun x => Sum.elim q' q (Equiv.sumComm σ σ' x))
    (by funext x; rcases x with x | x <;> rfl)).v182645 hst (Equiv.sumComm σ σ')
  exact h1.w423103 fun P _ => by funext x; rcases x with x | x <;> rfl

end Shapes

theorem w178017.v753664.w237810 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n r : ℕ}
    {a : Nat.Primes → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, w849085 n (a P))
    (w683593 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) {t : ℝ≥0} (ht : 2 * (t : ℝ) ≤ S)
    (hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S) {Q₀ Q₁ Q₂ : ℕ} [NeZero Q₀] [NeZero Q₁] [NeZero Q₂]
    (w686030 : w.w323743 ω S n fun _ : Unit => Q₀) (hQ₁ : w.w323743 ω S n fun _ : Unit => Q₁)
    (hQ₂ : w.w323743 ω S n fun _ : Unit => Q₂) (w254759 : (Q₁ : ℝ) * S ^ 20 ≤ Q₀) (h12 : (Q₂ : ℝ) * S ^ 20 ≤ Q₁)
    {B e : ℝ} (hB : B + 2 * S ^ 30 ≤ G) (he : e + 2 / S ≤ 1) {β : L ≃ₐ[ℚ] L}
    (h : w.v753664 ω S n (fun P (j : Fin (2 ^ r)) m μ => w721853 (2 * t) j (a P m μ)) β (fun _ => Q₀) B e) :
    w.v753664 ω S n (fun P (k : Fin (2 ^ (r + 1))) m μ => w721853 t k (a P m μ)) β (fun _ => Q₂)
      (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have w264161 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.1.2.1
  have w938736 : (0 : ℝ) ≤ S ^ 30 := by positivity
  have w729437 : (0 : ℝ) ≤ 1 / S := by positivity
  have hpr : (2 : ℝ) ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
  have w575868 : 2 / S = 1 / S + 1 / S := by ring
  have w637183 : 3 / S = 1 / S + 1 / S + 1 / S := by ring
  have hp0 : (0 : ℝ) < 2 ^ r := by positivity
  have w846707 : (0 : ℝ) ≤ t := t.2
  have w375114 : ∀ x : ℝ≥0, x ≤ 2 * t → (x : ℝ) ≤ S := fun x hx =>
    (NNReal.coe_le_coe.2 hx).trans (by push_cast; linarith)
  have h2t : t ≤ 2 * t := by
    rw [two_mul]
    exact le_add_self
  have w541016 : (Q₂ : ℝ) * S ^ 20 ≤ Q₀ := by
    have : (Q₁ : ℝ) ≤ Q₁ * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) w264161
    linarith
  have hF : w263960 ω S n fun P (j : Fin (2 ^ r)) m μ => w721853 (2 * t) j (a P m μ) := by
    refine ⟨fun P hP => ⟨fun j => (ha P hP).w721853 _ _, fun j m μ => w375114 _ (w336322 _ _ _)⟩, ?_, w683593⟩
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have h1 := h.split hreg hF (by simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (w883580.Field.v690086.w087229 w686030 _) (w883580.Field.v690086.w087229 hQ₁ _) (fun _ => w254759) (θ := t) (by linarith)
    (by linarith) (by linarith)
  have hF₁ : w263960 ω S n fun P => Sum.elim (fun (j : Fin (2 ^ r)) m μ => min (w721853 (2 * t) j (a P m μ)) t)
      (fun (j : Fin (2 ^ r)) m μ => w721853 (2 * t) j (a P m μ) - t) := by
    refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, w683593⟩
    · rintro (j | j)
      exacts [((ha P hP).w721853 _ _).v655243 t, ((ha P hP).w721853 _ _).v749812 t]
    · rintro (j | j) m μ
      · exact w375114 _ ((min_le_right _ _).trans h2t)
      · exact w375114 _ (tsub_le_self.trans (w336322 _ _ _))
    · simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  have h2 := h1.split hreg hF₁
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (w883580.Field.v690086.w605720 (w883580.Field.v690086.w087229 w686030 _) (w883580.Field.v690086.w087229 hQ₁ _))
    (w883580.Field.v690086.w087229 hQ₂ _) (by rintro (x | x); exacts [w541016, h12]) (θ := 0) (by simp; linarith)
    (by linarith) (by linarith)
  have w216564 := hF₁.split
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith) 0
  have h4 := h2.swap w216564
  have h5 := h4.drop hreg w216564.swap
    (w883580.Field.v690086.w605720 (w883580.Field.v690086.w087229 hQ₂ _)
      (w883580.Field.v690086.w605720 (w883580.Field.v690086.w087229 w686030 _) (w883580.Field.v690086.w087229 hQ₁ _)))
    (by linarith) (by linarith)
  have w911673 := h5.v182645 w216564.swap.v088443 (w336583 r) (q' := fun _ => Q₂)
  have key : ∀ P (x : Fin (2 ^ r) ⊕ Fin (2 ^ r)) m μ,
      Sum.elim (fun (j : Fin (2 ^ r)) m μ => min (w721853 (2 * t) j (a P m μ)) t)
        (fun (j : Fin (2 ^ r)) m μ => w721853 (2 * t) j (a P m μ) - t) x m μ - 0 =
        w721853 t (w336583 r x) (a P m μ) := by
    rintro P (j | j) m μ
    · simp only [Sum.elim_inl, tsub_zero]
      rw [w452610, w450163]
    · simp only [Sum.elim_inr, tsub_zero]
      rw [w462276, w494830]
  have h7 := w911673.w423103 (b := fun P (k : Fin (2 ^ (r + 1))) m μ => w721853 t k (a P m μ)) fun P _ => by
    funext k m μ
    exact (key P ((w336583 r).symm k) m μ).trans (by rw [Equiv.apply_symm_apply])
  exact h7.mono (by linarith) (by linarith)

end w883580.Field.v690086
