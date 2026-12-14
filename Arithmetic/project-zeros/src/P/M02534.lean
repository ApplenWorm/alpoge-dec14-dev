module

public import P.M97129
public import P.M05796

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w535383.w071900
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v476373

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w405279 {m q n : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a)
    (hq : w668408 w sc m q) (hn : n ≤ m) {w608293 w808137 e₁ τ₁ ε₁ : ℝ}
    (J : ∀ τ : L ≃ₐ[ℚ] L, w.w223076 sc.ω τ q n (a τ) w608293 w808137 e₁ τ₁ ε₁)
    (hst : ∀ τ, w849085 n (a τ)) (he₁ : e₁ ≤ 1) {G' : ℝ} (hG : sc.G ≤ G') (hΛ : (G' / sc.e) ^ 20 ≤ sc.ω.Λ)
    (hR : w608293 ≤ G') (w287275 : w808137 ≤ G') (hε : ε₁ ≤ 1 / (20 * Fintype.card w.D)) {X : w131897 → w778835 w.D q}
    (hX : w369767 X)
    (w441161 : ∀ P ∈ sc.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : w131897 → ZMod ((P : ℕ) ^ n), w.w625872 P n τ₁ E (w.w623945 τ X)) :
    dist (w381257 Finset.univ fun τ => (J τ).Y X) (R.w293067 a q X) ≤
      Fintype.card w.D * (1000 * e₁ + 1000 * w176568 (2 * τ₁) sc.T) + sc.e * sc.T ^ 2 := by
  have hmono : ∀ {x : w.W.M.F} {e : ℝ}, w.v090508 x sc.G sc.G e → w.v090508 x G' G' e := fun h =>
    w883580.Field.v690086.w178017.v090508.mono (h := h) (hR := hG) (hB := hG) (he := le_rfl)
  let sc' : w816080 := { sc with G := G', w935568 := sc.w935568.trans hG, w659948 := hΛ }
  let R' : v476373 w sc' c B :=
    { w293067 := R.w293067
      eqv := fun ha hq => R.eqv ha hq
      w252960 := fun X ha hq hX => R.w252960 X ha hq hX
      fix := fun X ha hq hX => R.fix X ha hq hX
      approx := fun X ha hq hX => hmono (R.approx X ha hq hX)
      zero := R.zero
      w973593 := fun m a q _ X κ hν ha hq hX hκ => by
        have h := R.w973593 m a q X κ hν ha hq hX hκ
        unfold w883580.Field.v690086.w178017.w937997 at h ⊢
        exact ⟨h.1, hmono h.2.1, h.2.2⟩ }
  exact R'.w580808 hc ha hq hn J hst he₁ hR w287275 hε hX w441161

end w920300.w535383.w071900

end
