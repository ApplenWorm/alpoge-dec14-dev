module
public import P.M51399
public import P.M71675
public import P.M20245
public import P.M94501
public import P.M68529
public import P.M20951

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w365332

variable {w : w178017 L} {sc : w816080} {g : w566519} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)]

theorem w681912 (w654594 : w.w451918 c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans w654594.2.1.2.2.1
  exact one_le_mul_of_one_le_of_one_le hβ hT

def mono (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) (h : c' ≤ c) (w813904 : 1 ≤ g.β * sc.T) :
    w646399 w sc g c' σ₀ σ₁ w743383 w700772 N w340002 :=
  { w696289 with
    w725041 := fun γ => ⟨by
        have h0 : 0 ≤ (g.β * sc.T) ^ c' := pow_nonneg (zero_le_one.trans w813904) _
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ w813904 h
        have h2 := (w696289.w725041 γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (w340002 γ)], (w696289.w725041 γ).2⟩
    w868008 := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.w487912]) h)
        (Nat.cast_nonneg _)).trans w696289.w868008.1, w696289.w868008.2⟩ }

def w880799 (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) (h : c' ≤ c) (w813904 : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (w250134 : w124944 (mono w696289 h w813904) F) : w124944 w696289 F :=
  { w250134 with }

end w365332

theorem w785946 (hH : w416668 L) : ∃ c₂ : ℕ, 1000 ≤ c₂ ∧ ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519), w.w451918 c sc g →
    ∀ (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772]
      [DecidableEq w700772] (N : ℕ) [NeZero N] (w340002 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (w340002 γ)]
      (w696289 : w646399 w sc g c σ₀ Unit w743383 w700772 N w340002) (F : Finset (𝓞 L)), F.card ≤ 2 →
    ∀ (p : v921748 L) (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → w696289.w875043 lo hi →
    ∀ (C : Type) [Fintype C] [DecidableEq C], hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) →
    ∀ (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ sc.T → Function.Injective (fun v => p.1.ι (w696289.τ • ul v)) →
      (∀ v (m : ℤ), m < 0 → w696289.τ • ul v ≠ (m : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62) →
    ∃ D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p,
      D.w696289 = w696289 ∧ D.F = F ∧ D.lo = lo ∧ D.hi = hi ∧ D.c₀ = c₀ ∧ D.ul = ul := by
  obtain ⟨c₁, hc₁⟩ := w222373 hH
  obtain ⟨c₃, hc₃⟩ := w510990.w821706 (L := L)
  refine ⟨max 1000 (max c₁ c₃), le_max_left _ _, ?_⟩
  intro c hc w sc g w654594 σ₀ _ _ w743383 w700772 _ _ _ _ N _ w340002 _ w696289 F hF p lo hi w691213 hlh hhi w054873 C _ _ w502249 c₀ ul w355501
    hcard w364377 hinj hneg w115161
  have w524411 : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have w270220 : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have w396115 : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have w813904 : 1 ≤ g.β * sc.T := w365332.w681912 w654594
  let w250134 : w124944 w696289 F := w365332.w880799 w696289 w270220 w813904
    (hc₁ w sc g (w178017.w451918.mono w w270220 w654594) σ₀ Unit w743383 w700772 N w340002 (w365332.mono w696289 w270220 w813904) F hF).some
  haveI : Nonempty C := ⟨c₀⟩
  have hoff : ∀ v v', w696289.τ • ul v ≠ ((w250134.cN v' : ℤ) : 𝓞 L) := fun v v' =>
    hneg v _ (by have := (w250134.w802241 v').2; omega)
  have w069565 := fun v => hc₃ c w396115 w sc g w654594 σ₀ Unit w743383 w700772 N w340002 w696289 (ul v) (w115161 v)
  have w472461 : ∀ v q, (w.res p).v166931 w250134.D.v565840 ((p.1.ι (w696289.τ • ul v) : w637941 p.1.P) : OnePoint (w637941 p.1.P)) q ≤
      g.β ^ 2 * sc.T ^ 40 := fun v q =>
    w885772 w250134 w524411 w654594 p w364377 ul hinj hoff w115161 w069565 w691213 hlh hhi w054873 w502249 v q
  exact ⟨⟨w696289, w654594, w524411, F, w250134, lo, hi, w691213, hlh, hhi, w054873, w502249, c₀, ul, w355501, hcard, w364377, hinj, hoff,
    w115161, w472461⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end w883580.Field.v690086.w993584
