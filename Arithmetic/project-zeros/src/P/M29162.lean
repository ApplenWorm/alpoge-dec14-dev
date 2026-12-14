module

public import P.M08949
public import P.M33881

@[expose] public section

namespace w920300.v850939

open w883580 w883580.Field.v690086

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def w234562 (β₁ η : ℝ) : ℕ := (w519940 β₁ η).toNat

theorem w530642 {β₁ η : ℝ} (hβ₁ : 0 < β₁) (hη : 0 < η) {n : ℕ} {f : ℤ → ℕ}
    (hf : w699599 β₁ η n f) :
    (∀ k, f k ≠ 0 → 0 ≤ k ∧ k < w234562 β₁ η) ∧ (w234562 β₁ η : ℝ) * η < β₁ + η := by
  have hpos : (0 : ℝ) < β₁ / η := div_pos hβ₁ hη
  have hT : (0 : ℤ) < w519940 β₁ η := by unfold w519940; exact Int.ceil_pos.mpr hpos
  have hE : ((w234562 β₁ η : ℕ) : ℤ) = w519940 β₁ η := by unfold w234562; exact Int.toNat_of_nonneg hT.le
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨h0, w578897⟩ := hf.2 k hk
    refine ⟨h0, ?_⟩
    rw [hE]
    have h2 : ((k : ℝ) + 1) ≤ β₁ / η := (le_div_iff₀ hη).mpr w578897
    unfold w519940
    rw [Int.lt_ceil]
    linarith
  · have hR : ((w234562 β₁ η : ℕ) : ℝ) = ((w519940 β₁ η : ℤ) : ℝ) := by rw [← hE, Int.cast_natCast]
    rw [hR]
    unfold w519940
    have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (β₁ / η)) hη
    have h2 : β₁ / η * η = β₁ := div_mul_cancel₀ _ hη.ne'
    rw [add_mul, h2, one_mul] at h1
    exact h1

theorem w726630 (D : w939313 F) (n : ℕ) (t : Fin (D.w176945 n)) :
    (Finset.univ.filter fun u => D.ρ n u = some t).card = D.Q n := by
  classical
  have w181343 : (Finset.univ.filter fun u => D.ρ n u = some t) =
      Finset.univ.image (fun r : Fin (D.Q n) => D.y n (t, r)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      unfold w939313.ρ at h
      split_ifs at h with hex
      · refine ⟨(Classical.choose hex).2, ?_⟩
        have hc := Classical.choose_spec hex
        have h' : (Classical.choose hex).1 = t := Option.some.inj h
        rw [← h']
        exact hc
    · rintro ⟨r, rfl⟩
      unfold w939313.ρ
      split_ifs with hex
      · rw [D.w628853 n (Classical.choose_spec hex)]
      · exact absurd ⟨_, rfl⟩ hex
  rw [w181343, Finset.card_image_of_injective _ fun a b h => congrArg Prod.snd (D.w628853 n h)]
  simp

theorem w103755 {G : Type*} (D : w939313 F) (w162143 : ℕ)
    (hg : ∀ n t k, D.g n t k ≤ n) (τ : G) (b n j : ℕ) :
    0 ≤ w056662 (G := G) (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ τ b n j ∧
      w056662 (G := G) (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ τ b n j ≤ n := by
  have w220495 : ∀ o : Option (Fin (D.w176945 n)),
      0 ≤ w676364 (w067000 D w162143 n) o j ∧ w676364 (w067000 D w162143 n) o j ≤ n := by
    rintro (_ | t)
    · simp [w676364]
    · simp only [w676364, w067000, v952861]
      exact ⟨by positivity, by exact_mod_cast hg n t _⟩
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  simp only [w056662]
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => (w220495 _).1)
  · calc (Fintype.card F : ℝ)⁻¹ * ∑ y, w676364 (w067000 D w162143 n) (D.ρ n y) j
          ≤ (Fintype.card F : ℝ)⁻¹ * ∑ _y : F, (n : ℝ) := by
            gcongr with y
            exact (w220495 _).2
      _ = n := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp

theorem w463877 {G : Type*} (D : w939313 F) (w162143 : ℕ)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k) (τ : G) (b n j : ℕ) (hj : w162143 ≤ j) :
    w056662 (G := G) (fun n => Fin (D.w176945 n)) (w067000 D w162143) D.ρ τ b n j = 0 := by
  simp only [w056662]
  rw [Finset.sum_eq_zero, mul_zero]
  intro y _
  generalize D.ρ n y = o
  cases o with
  | none => rfl
  | some t =>
    simp only [w676364, w067000, v952861]
    have : D.g n t ((w162143 : ℤ) - 1 - j) = 0 := by
      by_contra h
      have := hg n t _ h
      omega
    simp [this]

theorem w916275 {G : Type*} (D : w939313 F) {β₁ η : ℝ} (hη : 0 < η) (n : ℕ)
    (hg : ∀ t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < w234562 β₁ η) (hK : 1 ≤ D.w176945 n) (J : ℕ)
    (w513829 : w234562 β₁ η ≤ J + 1) (τ : G) (b : ℕ) :
    η * ∑ j ∈ Finset.range (J + 1),
        w056662 (G := G) (fun n => Fin (D.w176945 n)) (w067000 D (w234562 β₁ η)) D.ρ τ b n j =
      (D.Q n * D.w176945 n : ℕ) / (Fintype.card F : ℝ) * w428658 β₁ η (D.g n) := by
  classical
  let f : ℤ → ℝ := fun k => ∑ t, (D.g n t k : ℝ)
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hKc : (D.w176945 n : ℝ) ≠ 0 := by exact_mod_cast (by omega : D.w176945 n ≠ 0)
  have ha : ∀ j, w056662 (G := G) (fun n => Fin (D.w176945 n)) (w067000 D (w234562 β₁ η)) D.ρ τ b n j =
      (Fintype.card F : ℝ)⁻¹ * (D.Q n * f ((w234562 β₁ η : ℤ) - 1 - j)) := by
    intro j
    simp only [w056662]
    rw [w087913 (w726630 D n) (fun o => w676364 (w067000 D (w234562 β₁ η) n) o j) rfl]
    rfl
  have h0 : ∀ k : ℤ, k < 0 → f k = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun t _ => ?_
    by_contra h
    have w713276 : D.g n t k ≠ 0 := fun h' => h (by rw [h']; simp)
    have := (hg t k w713276).1
    omega
  have s1 : ∑ j ∈ Finset.range (J + 1), f ((w234562 β₁ η : ℤ) - 1 - j) =
      ∑ j ∈ Finset.range (w234562 β₁ η), f ((w234562 β₁ η : ℤ) - 1 - j) := by
    symm
    refine Finset.sum_subset
      (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) w513829)) fun j hj w706711 => h0 _ ?_
    simp only [Finset.mem_range] at hj w706711
    omega
  have s2 : ∑ j ∈ Finset.range (w234562 β₁ η), f ((w234562 β₁ η : ℤ) - 1 - j) =
      ∑ j ∈ Finset.range (w234562 β₁ η), f j := by
    refine (Finset.sum_congr rfl fun j hj => ?_).trans
      (Finset.sum_range_reflect (fun j : ℕ => f j) (w234562 β₁ η))
    have := Finset.mem_range.mp hj
    show f _ = f _
    congr 1
    omega
  have w624511 : ∑ j ∈ Finset.range (w234562 β₁ η), f j = ∑ k ∈ Finset.Ico 0 (w519940 β₁ η), f k := by
    refine Finset.sum_nbij' (fun j : ℕ => (j : ℤ)) (fun k : ℤ => k.toNat) ?_ ?_ ?_ ?_ ?_ <;>
      intros <;> simp_all [Finset.mem_Ico, Finset.mem_range, w234562]
  simp only [ha]
  rw [← Finset.mul_sum, ← Finset.mul_sum, s1, s2, w624511]
  simp only [w428658, f]
  rw [← Finset.sum_div]
  push_cast
  field_simp

end w920300.v850939
