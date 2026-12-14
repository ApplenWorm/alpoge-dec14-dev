module
public import P.M40813

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870
open w960567
open scoped Nat

structure w997902 : Prop where
  w290733 : w158056
  w265628 : w299788
  form : w265787
  w389273 : w441746
  cover : w813155
  span : w917187
  level : w838644
  w178145 : w279537
  field : w982792
  model : w008021
  discriminant : w421999
  relations : w287970

structure w836271 : Prop where
  w134558 : w421552
  proper : w659647
  w461946 : w042521
  w683356 : w894532
  w562150 : w724687
  up : w398652
  w595605 : w654008
  w050328 : w247410
  taylor : w046419
  w057366 : w292688
  w451251 : w237219
  degree : w087402
  down : w654503
  w611455 : w299807
  theta : w499134
  smooth : w301415
  top : w901888

theorem w015503.mono {M₀ : ℕ → ℕ} {C C' : ℕ → ℕ → ℝ} (h : w015503 M₀ C)
    (le : ∀ g M, C g M ≤ C' g M) : w015503 M₀ C' :=
  fun g => ⟨(h g).1, fun M hM hd τ hτ L _ _ i y hy hζ hr F _ _ ρ hρ m hm hc => by
  obtain ⟨L₁, _, _, a, H⟩ := (h g).2 M hM hd τ hτ L i y hy hζ hr F ρ hρ m hm hc
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, h₀, h₁, h₂⟩ := H L' K' b hb
  exact ⟨I, h₀, h₁, h₂.trans (by linarith [le g M])⟩⟩

theorem w239330.mono {C C' : ℕ → ℕ → ℕ → ℕ} (h : w239330 C) (le : ∀ g n d, C g n d ≤ C' g n d) :
    w239330 C' := fun n K _ A hA S hS m hm => by
  obtain ⟨L₁, _, _, a, H⟩ := h n K A hA S hS m hm
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, h₀, h₁, h₂⟩ := H L' K' b hb
  exact ⟨I, h₀, h₁, h₂.trans (add_le_add le_rfl (Nat.cast_le.2 (le _ _ _)))⟩

theorem w846923 (K : w997902) (S : w836271) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hθ : w960669.w071044 M₁ C₁)
    {L : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hI : w413407 L N δ b)
    (hA : ∀ (g M : ℕ) (hM : 0 < M), L g ∣ M → w031275 g M hM) {C₂ : ℕ → ℕ → ℕ}
    (hC : ∀ g M, Real.log (N g M * (δ g M)! ^ (6 * g) : ℕ) - Real.log ((2 * Real.pi) ^ g * √(b g M)) ≤ C₂ g M)
    {C : ℕ → ℕ → ℕ → ℕ} (le : ∀ g n d, w888671 M₁ (fun g => L g * L g) C₁ C₂ g n d ≤ C g n d) :
    w594461 ∧ w239330 C ∧ w094780 C :=
  have w562150 := S.w562150 S.w134558 S.proper S.w461946 S.w683356
  have smooth := S.smooth S.down (S.w611455 K.cover K.span K.level K.field K.model S.down) K.w178145 K.field
    K.model K.discriminant K.relations _ _ _ _ hθ ((S.theta (S.w451251 K.w290733 K.w265628 K.form S.w595605 S.up
      (S.w050328 K.w290733 S.w595605) (S.w057366 K.w389273 (S.taylor S.w595605))) S.degree S.down L L N δ b hI
        (fun g => (hI g).1) hA).mono hC)
  ⟨w562150, smooth.mono le, S.top w562150 _ (smooth.mono le)⟩

end w439130.w611278.w681870
