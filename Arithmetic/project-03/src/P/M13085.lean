module
public import P.M52403

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w946554
open MvPolynomial w439130.V.w618655 NumberField Height Module Fintype Matrix

def w001329 : Prop := ∀ G : ℕ → ℕ, w767388 G → v483322 G → ∀ (s e g : ℕ) (𝒞 : Cone) (𝓗 : w303889 𝒞 g) (E : w198150)
  [DecidableEq E.τ] (F : Type) [Field F] [CharZero F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (a₀ : 𝒞.θ) (T : E.τ → 𝒞.θ)
  (w107538 : E.τ → Derivation ℚ E.K E.K) (x : 𝒞.θ ⊕ 𝒞.η → F) (v : E.τ → 𝒞.θ ⊕ 𝒞.η → F) (E₀ : Fin g → 𝓗.E) (f₀ : 𝒞.Φ),
  𝓗.v686540 s → s ≤ e → w597018 e E w (.inl a₀) (.inl ∘ T) w107538 x v → 𝓗.v606273 x → aeval x (𝓗.D E₀) ≠ 0 →
  aeval x (𝒞.W f₀) ≠ 0 → w536890 (G^[9] e) (x ∘ .inl ∘ T) ∨
    (𝓗.v606273 w ∧ aeval w (𝓗.D E₀) ≠ 0 ∧ aeval w (𝒞.W f₀) ≠ 0 ∧
      ∀ t, w303889.v864413 𝒞 x (v t) ∧ v t (.inl a₀) = 0 ∧ ∀ t', v t (.inl (T t')) = if t = t' then 1 else 0)

def w611995 : Prop := ∀ G : ℕ → ℕ, w767388 G → v483322 G → ∀ (s e g : ℕ) (𝒞 : Cone) (𝓗 : w303889 𝒞 g) (E : w198150)
  [DecidableEq E.τ] (F : Type) [Field F] [CharZero F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (a₀ : 𝒞.θ) (T : E.τ → 𝒞.θ)
  (w107538 : E.τ → Derivation ℚ E.K E.K) (x : 𝒞.θ ⊕ 𝒞.η → F) (v : E.τ → 𝒞.θ ⊕ 𝒞.η → F),
  𝓗.v686540 s → s ≤ e → w597018 e E w (.inl a₀) (.inl ∘ T) w107538 x v → w536890 (G^[9] e) (x ∘ .inl ∘ T) ∨
    ∃ (k : ℕ) (col : Fin k → E.τ × 𝓗.E), w954254 (fun c q => 𝓗.v137121 w a₀ (fun l => w107538 q.1 (w l)) c q.2) col ∧
      w954254 (fun c q => 𝓗.v137121 x a₀ (v q.1) c q.2) col

def w642515 : Prop := ∀ G : ℕ → ℕ, w767388 G → v483322 G → ∀ (e : ℕ) (E : w198150) (ι F : Type) [Fintype ι]
  [Field F] [NumberField F] (w : ι → E.K) (x : ι → F), IsEmpty E.τ → E.w889322 e w → w440010 w x →
    logHeight x ≤ G^[9] e * finrank ℚ F

def w500454 : Prop := ∀ (s w821985 g n k k₁ : ℕ) (m c e d' X w407988 w667548 hπ hG hD hW : ℝ),
  k ≤ g → g ≤ s → n ≤ s → 8 * (s + 1) ^ 3 ≤ w821985 → 0 ≤ c → 1 ≤ e → d' ≤ s → 0 ≤ X → 0 ≤ w407988 →
  2 * hπ + (k * (m - 1) - 1 / (w194281 g n + 1 : ℝ)) * (e * X) ≤ k * hG + c * d' →
  hD + (g - k) * hW ≤ hπ + (g - k) * (k₁ + 1) * (e * X) + (hπ + e * X + w667548) / (w821985 + 1) + c →
  hG / e ≤ (m + 1 + 1 / (w821985 + 1 : ℝ)) * X + w407988 + c →
  (g + 2 - 1 / (w194281 g n + 1 : ℝ)) * (e * X) ≤ hD + s * d' →
  (k₁ - 1 / (w194281 g n + 1 : ℝ)) * (e * X) ≤ hW + s * d' →
  w667548 ≤ s * (w407988 + X + 1) →
    2 * X ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * w407988 + 10 * (s + 1) ^ 3 * (c + 1)

end w439130.w611278.w960669.w946554
