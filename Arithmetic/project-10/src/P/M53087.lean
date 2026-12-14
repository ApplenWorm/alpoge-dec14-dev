module
public import P.M60503

public section

namespace w387988

open w007212 WeierstrassCurve

private lemma v306964 : Prime (3 : ℤ_[3]) := by
  simpa using PadicInt.prime_p (p := 3)

private lemma w493783 {c : ℤ} (hc : ¬ (3 : ℤ) ∣ c) {x : ℤ_[3]}
    (h : (3 : ℤ_[3]) ∣ c * x) : (3 : ℤ_[3]) ∣ x := by
  refine (v306964.dvd_or_dvd h).resolve_left fun hc' => hc ?_
  have := (PadicInt.pow_p_dvd_int_iff (p := 3) 1 c).mp (by simpa using hc')
  simpa using this

private lemma w563734 (W : WeierstrassCurve ℤ_[3]) :
    4 * W.Δ = -W.b₂ ^ 2 * (W.b₂ * W.b₆ - W.b₄ ^ 2) - 32 * W.b₄ ^ 3 - 108 * W.b₆ ^ 2 +
      36 * W.b₂ * W.b₄ * W.b₆ := by
  rw [Δ]
  linear_combination (-W.b₂ ^ 2) * W.b_relation

private lemma w740120 {W : WeierstrassCurve ℤ_[3]} {x : ℤ_[3]} {k e : ℕ}
    (h : 4 * W.Δ = 3 ^ k * x) (hΔ : (3 : ℤ_[3]) ^ (k + e) ∣ W.Δ) : (3 : ℤ_[3]) ^ e ∣ x := by
  rw [← mul_dvd_mul_iff_left (pow_ne_zero k v306964.ne_zero), ← pow_add, ← h]
  exact dvd_mul_of_dvd_right hΔ 4

private lemma w951356 {β γ δ : ℤ_[3]} (hδ : ¬ 3 ∣ δ) :
    ¬ (3 : ℤ_[3]) ^ 3 ∣
      -3 * β ^ 2 * (β * δ - γ ^ 2) - 32 * γ ^ 3 - 36 * δ ^ 2 + 36 * β * γ * δ := by
  rintro ⟨k, hk⟩
  obtain ⟨g, rfl⟩ : 3 ∣ γ := v306964.dvd_of_dvd_pow (n := 3) (w493783
    (c := 32) (by norm_num) ⟨-β ^ 2 * (β * δ - γ ^ 2) - 12 * δ ^ 2 + 12 * β * γ * δ - 9 * k,
      by push_cast; linear_combination -hk⟩)
  obtain ⟨b, rfl⟩ : 3 ∣ β := by
    have h : (3 : ℤ_[3]) ∣ β ^ 3 * δ :=
      ⟨3 * β ^ 2 * g ^ 2 - 96 * g ^ 3 - 4 * δ ^ 2 + 12 * β * g * δ - 3 * k,
        mul_left_cancel₀ v306964.ne_zero (by linear_combination -hk)⟩
    exact v306964.dvd_of_dvd_pow ((v306964.dvd_or_dvd h).resolve_right hδ)
  refine hδ (v306964.dvd_of_dvd_pow (n := 2) (w493783 (c := 4) (by norm_num)
    ⟨-3 * b ^ 3 * δ + 9 * b ^ 2 * g ^ 2 - 32 * g ^ 3 + 12 * b * g * δ - k, ?_⟩))
  push_cast
  exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination -hk)

private lemma w712011 {β γ δ : ℤ_[3]} (hγ : ¬ 3 ∣ γ) :
    ¬ (3 : ℤ_[3]) ^ 4 ∣
      -9 * β ^ 3 * δ + 3 * β ^ 2 * γ ^ 2 - 32 * γ ^ 3 - 324 * δ ^ 2 + 108 * β * γ * δ := by
  rintro ⟨k, hk⟩
  exact hγ (v306964.dvd_of_dvd_pow (n := 3) (w493783 (c := 32) (by norm_num)
    ⟨-3 * β ^ 3 * δ + β ^ 2 * γ ^ 2 - 108 * δ ^ 2 + 36 * β * γ * δ - 27 * k,
      by push_cast; linear_combination -hk⟩))

private lemma w739566 {β g δ : ℤ_[3]} (hδ : ¬ 3 ∣ δ) :
    ¬ (3 : ℤ_[3]) ^ 3 ∣
      -β ^ 3 * δ + 3 * β ^ 2 * g ^ 2 - 96 * g ^ 3 - 36 * δ ^ 2 + 36 * β * g * δ := by
  rintro ⟨k, hk⟩
  obtain ⟨b, rfl⟩ : 3 ∣ β := by
    have h : (3 : ℤ_[3]) ∣ β ^ 3 * δ :=
      ⟨β ^ 2 * g ^ 2 - 32 * g ^ 3 - 12 * δ ^ 2 + 12 * β * g * δ - 9 * k,
        by linear_combination -hk⟩
    exact v306964.dvd_of_dvd_pow ((v306964.dvd_or_dvd h).resolve_right hδ)
  obtain ⟨h, rfl⟩ : 3 ∣ g := v306964.dvd_of_dvd_pow (n := 3) (w493783
    (c := 32) (by norm_num) ⟨-3 * b ^ 3 * δ + 3 * b ^ 2 * g ^ 2 - 4 * δ ^ 2 + 12 * b * g * δ -
      3 * k, by push_cast; exact mul_left_cancel₀ v306964.ne_zero (by linear_combination -hk)⟩)
  refine hδ (v306964.dvd_of_dvd_pow (n := 2) (w493783 (c := 4) (by norm_num)
    ⟨-b ^ 3 * δ + 9 * b ^ 2 * h ^ 2 - 96 * h ^ 3 + 12 * b * h * δ - k, ?_⟩))
  push_cast
  exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination -hk)

private lemma w925332 : w638671 3 .w795114 6 := by
  intro W hW
  simp only [w727919, w233671, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩, ⟨β, h₂⟩⟩, w720244⟩ := hW
  have hδ : ¬ (3 : ℤ_[3]) ∣ 3 * x₃ ^ 2 + 4 * x₆ := by
    rintro ⟨k, hk⟩
    obtain ⟨m, rfl⟩ := w493783 (c := 4) (x := x₆) (by norm_num)
      ⟨k - x₃ ^ 2, by push_cast; linear_combination hk⟩
    exact w720244 ⟨m, by rw [h₆]; ring⟩
  exact fun hΔ => w951356 (β := β) (γ := 2 * x₄ + W.a₁ * x₃) hδ
    (w740120 (k := 3) (by rw [w563734, b₄, b₆, h₂, h₃, h₄, h₆]; ring) hΔ)

private lemma w798570 : w638671 3 .w832021 7 := by
  intro W hW
  simp only [w727919, w233671, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, -, ⟨β, h₂⟩⟩, ⟨y₆, h₆⟩, w960011⟩ := hW
  have hγ : ¬ (3 : ℤ_[3]) ∣ 2 * x₄ + W.a₁ * x₃ := by
    rintro ⟨g, hg⟩
    have h₈ : 4 * W.b₈ = 3 ^ 3 * (β * (x₃ ^ 2 + 4 * y₆) - 3 * g ^ 2) := by
      rw [b_relation, b₄, b₆, h₂, h₃, h₄, h₆]
      linear_combination (-9 * (2 * x₄ + W.a₁ * x₃ + 3 * g)) * hg
    exact w960011 ⟨7 * (β * (x₃ ^ 2 + 4 * y₆) - 3 * g ^ 2) - W.b₈, by linear_combination 7 * h₈⟩
  exact fun hΔ => w712011 (β := β) (δ := x₃ ^ 2 + 4 * y₆) hγ
    (w740120 (k := 3) (by rw [w563734, b₄, b₆, h₂, h₃, h₄, h₆]; ring) hΔ)

private lemma w486148 : w638671 3 .w312668 8 := by
  intro W hW
  simp only [w727919, w233671, Nat.cast_ofNat] at hW ⊢
  obtain ⟨⟨⟨x₃, h₃⟩, ⟨x₄, h₄⟩, -, ⟨β, h₂⟩⟩, ⟨y₆, h₆⟩, ⟨z, h₈⟩, w788767⟩ := hW
  have w596228 : W.b₆ = 9 * (x₃ ^ 2 + 4 * y₆) := by
    rw [b₆, h₃, h₆]
    ring
  have hδ : ¬ (3 : ℤ_[3]) ∣ x₃ ^ 2 + 4 * y₆ := fun ⟨m, hm⟩ =>
    w788767 ⟨m, by rw [w596228]; linear_combination 9 * hm⟩
  obtain ⟨g, hg⟩ : (3 : ℤ_[3]) ∣ 2 * x₄ + W.a₁ * x₃ := by
    refine v306964.dvd_of_dvd_pow (n := 2) ⟨β * (x₃ ^ 2 + 4 * y₆) - 4 * z, ?_⟩
    have := W.b_relation
    rw [b₄, w596228, h₂, h₃, h₄, h₈] at this
    exact mul_left_cancel₀ (by norm_num : (9 : ℤ_[3]) ≠ 0) (by linear_combination this)
  have w207071 : W.b₄ = 9 * g := by
    rw [b₄, h₃, h₄]
    linear_combination 3 * hg
  exact fun hΔ => w739566 (β := β) (g := g) hδ
    (w740120 (k := 5) (by rw [w563734, w207071, w596228, h₂]; ring) hΔ)

theorem w139958 : w586896 :=
  ⟨w925332, w798570, w486148⟩

end w387988
