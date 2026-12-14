module
public import P.M67883
public import P.M21008

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w998438 (p : v921748 L) : ℝ := (w147085 p : ℝ) ^ (w852458 p - 1)

structure w446630 (w : w178017 L) (c₂ cF : ℕ) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L)
    (κ : Type) [Fintype κ] [DecidableEq κ] where
  w654594 : w.w451918 c₂ sc g
  w362752 : c₂ ≤ cF
  T_eq : sc.T = w465045 ^ 30
  w509209 : 100 ≤ w465045
  eta : w465045⁻¹ ≤ g.η
  w490487 : w.w809109 ^ 10 ≤ w465045
  frob : ∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ w147085 p
  w927916 : w.w809109 < (w147085 p : ℝ)
  w534064 : (w147085 p : ℝ) ^ Fintype.card w.D ≤ w465045
  card : (Fintype.card κ : ℝ) ≤ w465045
  w679840 : sc.n * Real.log sc.Y ≤ w465045
  iA : κ → ℕ
  w531057 : ∀ α, w054848 g (iA α) (w998438 p) ≤ g.K
  w164483 : ∀ α, g.β * Real.exp (iA α * g.η) ≤ g.β * w465045
  w688360 : w816080
  w953151 : w688360.ω = sc.ω ∧ w688360.n = sc.n ∧ w688360.Y = sc.Y ∧ w688360.T = sc.T ∧ w688360.τ = sc.τ
  U : w.w613840 w688360 σ κ (fun α => w564402 g (iA α) (w998438 p)) g.β cF
  good : U.w767388 sc (sc.T ^ 5)⁻¹
  Γ : ℕ
  w329261 : ∃ k : ℕ, Γ = w147085 p ^ k
  w950682 : (g.β * w465045) ^ 3 ≤ (Γ : ℝ)
  w335662 : (Γ : ℝ) ≤ (g.β * w465045) ^ 4

variable {w : w178017 L} {c₂ cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

def w446630.v886155 (K : w446630 w c₂ cF sc g w465045 σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.Γ ^ 2 ∣ N ∧ K.w688360.Y ^ K.w688360.n * (g.β * K.w688360.T) ^ (cF : ℝ) * (K.Γ : ℝ) ^ 4 ≤ N ∧
    (Fintype.card w.D : ℝ) * Real.log N ≤ w465045

def w446630.w677233 (K : w446630 w c₂ cF sc g w465045 σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.w688360.Y ^ K.w688360.n * (g.β * K.w688360.T) ^ (cF : ℝ) ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ w465045

theorem w446630.w288898 (K : w446630 w c₂ cF sc g w465045 σ p κ) {N : ℕ} (h : K.v886155 N) : K.w677233 N := by
  obtain ⟨w595136, hdvd, w800715, w463900⟩ := h
  refine ⟨w595136, ?_, w463900⟩
  have w782111 : K.Γ ≠ 0 := by
    rintro hΓ
    rw [hΓ] at hdvd
    exact w595136 (by simpa using hdvd)
  have w032021 : (1 : ℝ) ≤ (K.Γ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr w782111
  have w931210 : (1 : ℝ) ≤ (K.Γ : ℝ) ^ 4 := one_le_pow₀ w032021
  have w815254 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt (K.w688360.Y ^ K.w688360.n * (g.β * K.w688360.T) ^ (cF : ℝ)) 0 with h0 | h0
  · exact h0.trans w815254
  · exact (le_mul_of_one_le_right h0.le w931210).trans w800715

theorem w446630.w858108 (K : w446630 w c₂ cF sc g w465045 σ p κ) {N : κ → ℕ} (h : ∀ α, K.w677233 (N α)) :
    K.U.w668408 N := by
  intro α
  obtain ⟨w595136, w800715, w463900⟩ := h α
  refine ⟨w595136, w800715, ?_⟩
  have h1 : (1 : ℝ) ≤ w465045 := by linarith [K.w509209]
  have w687945 : w465045 ≤ w465045 ^ 30 := le_self_pow₀ h1 (by norm_num)
  rw [K.w953151.2.2.2.1, K.T_eq]
  linarith

def w446630.w702867 (K : w446630 w c₂ cF sc g w465045 σ p κ) {ν : Type} (w340002 : ν → ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ i, w849085 sc.n (a i) ∧ g.w616240 (a i) ∧ ∀ m μ, a i m μ ≤ 1) ∧ ∀ γ, K.w677233 (w340002 γ)

theorem w446630.w644046 (K : w446630 w c₂ cF sc g w465045 σ p κ) {N : κ → ℕ} (h : ∀ α, K.v886155 (N α)) :
    K.U.w668408 N :=
  K.w858108 fun α => K.w288898 (h α)

end w883580.Field.v690086.w993584
