module
public import P.M30483
public import P.M76719
public import P.M09968

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w530294
open w357961 w903466 w357961.w080701 w883580.Field w883580.w481519

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w508630 (w : w178017 L) (sc : w816080) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ} (ζ : w.w223076 sc.ω β q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G)
    (he : e ≤ sc.e) (hτ : sc.τ ≤ τ) (hε : ε ≤ sc.e) (w660186 : w.w231743 sc.ω) (hs : w849085 sc.n a)
    (hl : ∀ m μ, a m μ ≤ 1) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (w441161 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) (w463900 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T) :
    ∃ J : w.w514595 sc β q a, J.Y = ζ.Y := by
  obtain ⟨ζ', h⟩ := ζ.mono w hR hB he hτ hε
  exact ⟨⟨ζ', w660186, hs, hl, hsupp, w441161, w463900⟩, h⟩

theorem w470636 {d Y B : ℝ} {k : ℕ} (hd : 1 ≤ d) (hY : 0 ≤ Y) (hB : 1 ≤ B) :
    Y * B ^ k ≤ d * Y * B ^ (k + 2) := by
  have h1 : B ^ k ≤ B ^ (k + 2) := pow_le_pow_right₀ hB (by omega)
  have h2 : 0 ≤ Y * B ^ (k + 2) := mul_nonneg hY (pow_nonneg (by linarith) _)
  calc Y * B ^ k ≤ Y * B ^ (k + 2) := mul_le_mul_of_nonneg_left h1 hY
    _ ≤ d * (Y * B ^ (k + 2)) := le_mul_of_one_le_left h2 hd
    _ = d * Y * B ^ (k + 2) := by ring

def w921223 (sc : w816080) (g : w566519) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : w816080 where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  w694196 := sc.w694196
  w098468 := sc.w098468
  w746105 := sc.w746105.trans (w778384 sc.w487912)
  w487912 := (sc.w487912).trans (w778384 sc.w487912)
  w935568 := by
    have := (w040576 sc.w487912 hβ (2 * ch + 3 * cS + 37)).2
    rwa [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
  w126749 := inv_pos.2 (pow_pos (by linarith [sc.w487912]) _)
  w174030 := w293063 sc.w487912 cS
  w282656 := inv_pos.2 (pow_pos (by linarith [sc.w487912]) _)
  w840497 := w552643 sc.w487912 cS
  w659948 := hΛ

def w761765 (sc : w816080) (g : w566519) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : w816080 where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  w694196 := sc.w694196
  w098468 := sc.w098468
  w746105 := sc.w746105.trans (by linarith [sc.w487912])
  w487912 := by linarith [sc.w487912]
  w935568 := by
    have := (w040576 sc.w487912 hβ (2 * ch + 3 * cS + 37)).1
    rw [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
    exact this.trans (le_max_right _ _)
  w126749 := inv_pos.2 (pow_pos (by linarith [sc.w487912]) _)
  w174030 := (w739716 sc.w487912 cS).1
  w282656 := lt_min sc.w282656 (inv_pos.2 (pow_pos (by linarith [sc.w487912]) _))
  w840497 := (min_le_right _ _).trans (w739716 sc.w487912 cS).2
  w659948 := hΛ

end w883580.Field.v690086.w530294
