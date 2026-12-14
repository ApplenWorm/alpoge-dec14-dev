module
public import P.M16860
public import P.M17508
public import P.M26772

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField Module w351061 w439130.V.w618655

def w141484 (G : ℕ → ℕ) : Prop := w109380 G fun g d => G (g + d)

def w960287 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L) (A : Finset (Fin N)),
    N ≤ g → (∀ a, ht (e a) ≤ g) → Set.InjOn e A → ∀ x : L, (∀ a ∈ A, x ≠ e a) →
      ((A.card : ℝ) - 1) * ht x ≤ w113691.w063121 (w110877.w684805 A e x) + G g

def w011387 : Prop := ∀ G G', Lift G G' → w157102 → w960287 G'

def w653305 : Prop :=
  ∀ G G', Lift G G' → w157102 → w276216 → w891078 G → w960287 G →
    w141484 G → w365567 G'

def w093026 : Prop := ∃ g S p, w387536 g S p

theorem w211533 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : w536890 e t)
    (he : e ≤ e') : w536890 e' t := by
  obtain ⟨H, h₀, hb, w573381⟩ := h
  exact ⟨H, h₀, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, w573381⟩

theorem w418546 {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : w109380 B C)
    {G : ℕ → ℕ} (hG : ∀ b, w034933 (fun e _ d _ => B e + C e d) b ≤ G b) : w141484 G := by
  intro g N k m P I hN hP hB S hS L _ _ e x hz hf hx
  refine (h g N k m P I hN hP hB S hS L e x hz hf hx).imp (fun h₁ => w211533 h₁ ?_)
    fun h₂ => h₂.trans ?_
  · exact (Nat.le_add_right _ _).trans ((w119892 (fun e _ d _ => B e + C e d) le_rfl le_rfl
      le_rfl le_rfl).trans (hG g))
  · have h₃ := (Nat.le_add_left _ _).trans ((w119892 (fun e _ d _ => B e + C e d)
      (Nat.le_add_right g (finrank ℚ L)) le_rfl (Nat.le_add_left _ g) le_rfl).trans (hG _))
    have h₄ : 0 ≤ Real.log |(discr L : ℝ)| := by
      rw [← Int.cast_abs]
      exact Real.log_intCast_nonneg _
    gcongr

theorem w394181 (w907233 : w379277) (w178978 : w276216)
    (w162074 : w357917) (w613134 : w224610)
    (w867622 : w984918) (w580958 : w157102)
    (w090255 : w011387) (w630861 : w653305)
    (w945761 : w638816)
    (w396711 : w079183) (w790395 : w862525)
    (w536747 : w451968)
    {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : w109380 B C) :
    w302304 (w975576 fun e _ d _ => B e + C e d) := by
  have hG := w705422 fun e _ d _ => B e + C e d
  have l₀ := w181423 hG (by norm_num : 0 < 1)
  have l₁ := w181423 hG (by norm_num : 1 < 2)
  have l₂ := w181423 hG (by norm_num : 2 < 3)
  have a₂ := w630861 _ _ l₁ w580958 w178978 (w162074 _ _ l₀)
    (w090255 _ _ l₀ w580958)
    (w418546 h (w433184 hG 1))
  exact w536747 _ _ (w181423 hG (by norm_num : 3 < 12)) w907233
    (w396711 _ _ l₂ a₂ (w945761 _ _ l₁ w178978))
    (w790395 _ _ l₂ w907233 (w613134 _ _ l₁)
      (w867622 _ _ l₁))

end w387988.w206840
