import P.M01175

namespace w403962

private theorem w576752 {α : Type} (pl : List α) (c a b a' b' : α → ℝ)
    (t δ : ℝ) (hc : ∀ f ∈ pl, 0 ≤ c f)
    (hab : ∀ f ∈ pl, |a f - t * a' f| ≤ δ ∧ |b f - t * b' f| ≤ δ) :
    (pl.map fun f => c f * (a f + b f)).sum ≤
      t * (pl.map fun f => c f * (a' f + b' f)).sum + 2 * δ * (pl.map c).sum := by
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
  refine List.sum_le_sum fun f hf => ?_
  obtain ⟨ha, hb⟩ := hab f hf
  have h : a f + b f ≤ t * (a' f + b' f) + 2 * δ := by
    linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]
  linarith [mul_le_mul_of_nonneg_left h (hc f hf)]

theorem w402382 {L₁ L₂ : Type} [Lattice L₁] [w357961.w919496 L₁] [Lattice L₂] [w357961.w919496 L₂]
    (a b : L₁) (a' b' : L₂) (α β : ℝ)
    (ha : |w357961.w919496.val a - w357961.w919496.val a'| ≤ α)
    (hab : |w357961.w919496.val (a ⊓ b) - w357961.w919496.val (a' ⊓ b')| ≤ β) :
    |w357961.w919496.rel a b - w357961.w919496.rel a' b'| ≤ α + β := by
  rw [abs_le] at ha hab ⊢
  unfold w357961.w919496.rel
  constructor <;> linarith [ha.1, ha.2, hab.1, hab.2]

theorem w875075 {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ)
    (hδ : 0 ≤ δ) (hc : ∀ f ∈ pl, 0 ≤ c f) (hR : |R - R'| ≤ δ)
    (hab : ∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ)
    (h : ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e) :
    ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
      (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ) := by
  have hs := w576752 pl c a b a' b' 1 δ hc (by simpa using hab)
  have hD : ((pl.map c).sum - γ) * (R' - R) ≤ |(pl.map c).sum - γ| * δ := by
    rw [abs_sub_comm] at hR
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hR (abs_nonneg _))
  linarith

theorem w780639 {α : Type} (pl : List α) (c a b a' b' : α → ℝ)
    (γ R D l₀ η e : ℝ) (hl₀ : 0 < l₀) (hη : 0 ≤ η) (hc : ∀ f ∈ pl, 0 ≤ c f)
    (hR : |R - l₀ * D| ≤ η * l₀)
    (hab : ∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀)
    (h : ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e) :
    ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
      ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀) := by
  have hs := w576752 pl c a b a' b' l₀ (η * l₀) hc hab
  have hD : ((pl.map c).sum - γ) * (l₀ * D - R) ≤ |(pl.map c).sum - γ| * (η * l₀) := by
    rw [abs_sub_comm] at hR
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hR (abs_nonneg _))
  refine le_of_mul_le_mul_left ?_ hl₀
  rw [mul_add, mul_add, mul_div_cancel₀ e hl₀.ne']
  linarith

theorem w017245 {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ)
    (hk : pl.length ≤ k) (hb : 0 ≤ b) (hc : ∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) :
    0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b := by
  have h := List.sum_le_length_nsmul (pl.map c) b (by simpa using fun f hf => (hc f hf).2)
  rw [List.length_map, nsmul_eq_mul] at h
  exact ⟨List.sum_nonneg (by simpa using fun f hf => (hc f hf).1),
    h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hb)⟩

theorem w168713 {q : ℕ} {J : ℝ} (hq : q.Prime) (w513829 : 0 ≤ J)
    (w768266 : (q : ℝ) ≤ 2 * J ^ 10) : 0 < J := by
  refine w513829.lt_of_ne' fun h0 => ?_
  subst h0
  norm_num at w768266
  exact Nat.not_prime_zero (w768266 ▸ hq)

end w403962
