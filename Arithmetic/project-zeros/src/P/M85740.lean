module

public import P.M83958
public import P.M59365
public import P.M32095

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w457763.w668840

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

theorem w749018 (P : w189047) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0) (h η : ℝ) :
    w189047.w321324 (fun j k => f (P j k)) h η = fun j μ => f (P.w321324 h η j μ) := by
  funext j μ
  unfold w189047.w321324
  split_ifs <;> simp [hf]

theorem w615915 {P : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.v364617 m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0)
    (hmono : Monotone f) (hle : ∀ x, x ≤ 1 → f x ≤ 1) : w189047.v364617 (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hmono.comp_antitone (h1 k), fun j k => hle _ (h2 j k), fun j k hj => by simp [h3 j k hj, hf],
    fun j k w713276 => h4 j k ?_⟩
  intro h0
  apply w713276
  simp [h0, hf]

theorem w647256 (r : ℕ) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) (i : ℕ) :
    (w684653 r η k₀ i).v364617 r k₀ ⌈Real.log 2 / η⌉ := by
  have hK : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hη)
  have hr0 : (0 : ℝ≥0) < 5 * (r : ℝ≥0) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [w684653]
    split_ifs with w578897 w053627 hj hj'
    · gcongr
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
  · intro j k
    simp only [w684653]
    split_ifs
    · rw [div_le_one hr0]
      have : r - (i + j) ≤ 5 * r := by omega
      exact_mod_cast this
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
  · intro j k hj
    simp only [w684653]
    have : r - (i + j) = 0 := by omega
    split_ifs with w578897 w053627 hj'
    · simp [this]
    · omega
    · rfl
    · rfl
  · intro j k w713276
    by_contra hk
    apply w713276
    simp only [w684653]
    rw [if_neg (by omega), if_neg (by omega)]

def w596198 {w : w178017} {sc : w816080} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    (ζ : w551197 w sc q F) : w551197 w sc q G :=
  e ▸ ζ

theorem w578773 {w : w178017} {sc : w816080} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    (ζ : w551197 w sc q F) : (w596198 e ζ).tow889322 = ζ.tow889322 := by
  subst e
  rfl

theorem w793199 {w : w178017} {sc : w816080} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    {ζ : w551197 w sc q F} (hζ : w648824.w464626 ζ) : w648824.w464626 (w596198 e ζ) := by
  subst e
  exact hζ

theorem w249509 {w : w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (c : ℝ≥0) {F G : ∀ α, w889322 w (Γ α)} {e : σ → ℝ} (h : ∀ α, w623087 (w889322.smul c (F α)) (G α) (e α)) :
    w623087 (w889322.smul c (w889322.v361912 F)) (w889322.v361912 G) (Real.sqrt (∑ α, e α ^ 2)) := by
  intro X hX
  have h2 := w623087.v361912 h X hX
  change dist (w889322.w467756 (fun α => w889322.smul c (F α)) X) (w889322.w467756 G X) ≤ _ at h2
  change dist (c • w889322.w467756 F X) (w889322.w467756 G X) ≤ _
  unfold w889322.w467756 at h2 ⊢
  rw [w920300.w648824.w979314.w024786]
  exact h2

theorem w347968 {σ : Type} [Fintype σ] {e : ℝ} (he : 0 ≤ e) :
    Real.sqrt (∑ _α : σ, e ^ 2) = e * Real.sqrt (Fintype.card σ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he,
    mul_comm]

theorem w062269 {w : w178017} {Γ : Type} [Fintype Γ] (y : w889322 w Γ) (X : w131897 → Γ) :
    (v477383.add (w889322.w780036 0) y).Y X = y.Y X := by
  simp [v477383.add, w889322.w883630, w889322.w780036]

end w920300.v599355.w457763.w668840
