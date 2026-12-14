module
public import P.M61491

@[expose] public section

noncomputable section

namespace w387988.w623502

open w387988.w295499

variable {K : Type} [Field K]

private lemma w088469 {a b c z w : K} (hab : a ≠ b) (hz : z ≠ c) (hw : w ≠ c) :
    v629579 a b c z - v629579 a b c w =
      (a - c) * (b - c) / (a - b) * (z - w) / ((z - c) * (w - c)) := by
  have h₁ : a - b ≠ 0 := sub_ne_zero.2 hab
  have h₂ : z - c ≠ 0 := sub_ne_zero.2 hz
  have h₃ : w - c ≠ 0 := sub_ne_zero.2 hw
  unfold v629579
  field_simp
  ring

private lemma w534943 {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Set.InjOn (v629579 a b c) {c}ᶜ := by
  intro z hz w hw h
  rw [Set.mem_compl_singleton_iff] at hz hw
  have key := w088469 hab hz hw
  rw [h, sub_self, eq_comm] at key
  simpa [sub_eq_zero, hab, hac, hbc, hz, hw] using key

private lemma v553922 {a b c a' b' c' z : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : a' ≠ c) (hb' : b' ≠ c) (hc' : c' ≠ c) (hz : z ≠ c) :
    v629579 (v629579 a b c a') (v629579 a b c b') (v629579 a b c c') (v629579 a b c z) =
      v629579 a' b' c' z := by
  rcases eq_or_ne a' b' with rfl | hab'
  · simp only [v629579.eq_1 (v629579 a b c a'), v629579.eq_1 a', sub_self, zero_mul, div_zero]
  rcases eq_or_ne z c' with rfl | w379563
  · simp only [v629579.eq_1 (v629579 a b c a'), v629579.eq_1 a', sub_self, mul_zero, div_zero]
  rw [v629579.eq_1 (v629579 a b c a'), v629579.eq_1 a', w088469 hab ha' hc',
    w088469 hab hz hb', w088469 hab ha' hb', w088469 hab hz hc']
  have := sub_ne_zero.2 hab
  have := sub_ne_zero.2 hac
  have := sub_ne_zero.2 hbc
  have := sub_ne_zero.2 ha'
  have := sub_ne_zero.2 hb'
  have := sub_ne_zero.2 hc'
  have := sub_ne_zero.2 hz
  have := sub_ne_zero.2 hab'
  have := sub_ne_zero.2 w379563
  field_simp

private lemma w915897 [NumberField K] (σ : K ≃ₐ[ℚ] K) {S : Set K} {a b c : K} (hab : a ≠ b)
    (hS : w661919 σ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    w661919 σ (v629579 a b c '' (S \ {c})) := by
  rintro _ ⟨z, ⟨w055033, hz⟩, rfl⟩ _ ⟨w, ⟨w945463, hw⟩, rfl⟩
  obtain ⟨p, hp⟩ := hS a ha c hc
  obtain ⟨q, hq⟩ := hS b hb c hc
  obtain ⟨r, hr⟩ := hS a ha b hb
  obtain ⟨s, hs⟩ := hS z w055033 w w945463
  obtain ⟨t, ht⟩ := hS z w055033 c hc
  obtain ⟨u, hu⟩ := hS w w945463 c hc
  refine ⟨p * q * s / (r * t * u), ?_⟩
  rw [w088469 hab hz hw]
  simp only [map_div₀, map_mul]
  calc _ = (a - c) * σ (a - c) * ((b - c) * σ (b - c)) * ((z - w) * σ (z - w)) /
        ((a - b) * σ (a - b) * ((z - c) * σ (z - c)) * ((w - c) * σ (w - c))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [hp, hq, hr, hs, ht, hu]; push_cast; ring

private lemma w377771 {α α' b c b' c' z w x x' A B C D : K}
    (hx : x = α * (z - b) / (z - c)) (hx' : x' = α' * (w - b') / (w - c')) (hz : z ≠ c)
    (hw : w ≠ c') :
    (z - c) * (w - c') * (A * x * x' + B * x + C * x' + D) =
      (A * α * α' + B * α + C * α' + D) * z * w +
        -(A * α * α' * b' + B * α * c' + C * α' * b' + D * c') * z +
        -(A * α * α' * b + B * α * b + C * α' * c + D * c) * w +
        (A * α * α' * b * b' + B * α * b * c' + C * α' * c * b' + D * c * c') := by
  have := sub_ne_zero.2 hz
  have := sub_ne_zero.2 hw
  subst hx hx'
  field_simp
  ring

private lemma w779265 {α α' b c b' c' A B C D : K} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hbc : b ≠ c) (hbc' : b' ≠ c') (h₁ : A * α * α' + B * α + C * α' + D = 0)
    (h₂ : A * α * α' * b' + B * α * c' + C * α' * b' + D * c' = 0)
    (h₃ : A * α * α' * b + B * α * b + C * α' * c + D * c = 0)
    (h₄ : A * α * α' * b * b' + B * α * b * c' + C * α' * c * b' + D * c * c' = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hcb := sub_ne_zero.2 hbc.symm
  have w787745 := sub_ne_zero.2 hbc'.symm
  have hA : A * (α * α' * (c - b) * (c' - b')) = 0 := by
    linear_combination (c * c') * h₁ - c * h₂ - c' * h₃ + h₄
  have hB : B * (α * (c - b) * (b' - c')) = 0 := by
    linear_combination (c * b') * h₁ - c * h₂ - b' * h₃ + h₄
  have hC : C * (α' * (b - c) * (c' - b')) = 0 := by
    linear_combination (b * c') * h₁ - b * h₂ - c' * h₃ + h₄
  have hD : D * ((b - c) * (b' - c')) = 0 := by
    linear_combination (b * b') * h₁ - b * h₂ - b' * h₃ + h₄
  have w340204 := sub_ne_zero.2 hbc
  have w998912 := sub_ne_zero.2 hbc'
  refine ⟨(mul_eq_zero.1 hA).resolve_right ?_, (mul_eq_zero.1 hB).resolve_right ?_,
    (mul_eq_zero.1 hC).resolve_right ?_, (mul_eq_zero.1 hD).resolve_right ?_⟩ <;>
    simp [*]

private lemma w743617 [NumberField K] (σ : K ≃ₐ[ℚ] K) {S : Set K} {a b c : K} {n : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hS : w895957 σ S n) :
    w895957 σ (v629579 a b c '' (S \ {c})) n := by
  intro A B C D w713276
  obtain ⟨α, hα⟩ : ∃ α, α = (a - c) / (a - b) := ⟨_, rfl⟩
  have hα₀ : α ≠ 0 := hα ▸ div_ne_zero (sub_ne_zero.2 hac) (sub_ne_zero.2 hab)
  have hφ (z : K) : v629579 a b c z = α * (z - b) / (z - c) := by
    rw [hα, v629579, div_mul_eq_mul_div, div_div]
  have w306184 (z : K) : σ (v629579 a b c z) = σ α * (σ z - σ b) / (σ z - σ c) := by
    rw [hφ, map_div₀, map_mul, map_sub, map_sub]
  refine le_trans ?_ (hS (A * α * σ α + B * α + C * σ α + D)
    (-(A * α * σ α * σ b + B * α * σ c + C * σ α * σ b + D * σ c))
    (-(A * α * σ α * b + B * α * b + C * σ α * c + D * c))
    (A * α * σ α * b * σ b + B * α * b * σ c + C * σ α * c * σ b + D * c * σ c) ?_)
  · refine (Set.encard_le_encard ?_).trans (Set.encard_image_le (v629579 a b c) _)
    rintro _ ⟨⟨z, ⟨w055033, hz⟩, rfl⟩, hy⟩
    refine ⟨z, ⟨w055033, ?_⟩, rfl⟩
    rw [← w377771 (hφ z) (w306184 z) hz (σ.injective.ne hz), hy, mul_zero]
  · intro h₀
    simp only [Prod.mk.injEq, neg_eq_zero] at h₀
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h₀
    obtain ⟨rfl, rfl, rfl, rfl⟩ := w779265 hα₀ ((map_ne_zero σ).2 hα₀) hbc
      (σ.injective.ne hbc) h₁ h₂ h₃ h₄
    exact w713276 rfl

theorem w678111 : w675080 := by
  intro K _ _ σ S a b c hab hac hbc
  exact ⟨w534943 hab hac hbc,
    fun _ _ _ _ ha' hb' hc' hz => v553922 hab hac hbc ha' hb' hc' hz,
    fun ha hb hc hS => w915897 σ hab hS ha hb hc,
    fun _ h => w743617 σ hab hac hbc h⟩

end w387988.w623502
