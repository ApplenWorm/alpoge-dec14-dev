module

public import P.M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w413812

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}

section Helpers

theorem w424569 (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) :
    0 ≤ w697876 η (fun j => (ψ j : ℝ)) s u := by
  simp only [w697876]; split_ifs <;> positivity

theorem w262754 {η : ℝ} {ψ : ℕ → ℕ} {m : ℕ} (h : ∀ j, ψ j ≤ m) (s : ℕ) (u : ℝ) :
    w697876 η (fun j => (ψ j : ℝ)) s u ≤ m := by
  simp only [w697876]; split_ifs
  · exact_mod_cast h _
  · positivity

theorem w956905 {η β₀ : ℝ} (hη : 0 < η) {ψ : ℕ → ℕ} {s : ℕ}
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) {u : ℝ}
    (h : w697876 η (fun j => (ψ j : ℝ)) s u ≠ 0) :
    (s : ℝ) * η ≤ u ∧ u < s * η + β₀ ∧ ∃ j, ψ j ≠ 0 := by
  simp only [w697876] at h
  split_ifs at h with hs
  · have hj : ψ ⌊(u - s * η) / η⌋₊ ≠ 0 := by exact_mod_cast h
    refine ⟨hs, ?_, ⟨_, hj⟩⟩
    have h1 : ((⌊(u - s * η) / η⌋₊ : ℝ) + 1) * η ≤ β₀ := by
      by_contra hc; exact hj (hz _ (not_le.1 hc))
    have h2 : (u - s * η) / η < ⌊(u - s * η) / η⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hη] at h2
    linarith
  · exact absurd rfl h

theorem w852785 {η : ℝ} (hη : 0 < η) (ψ : ℕ → ℝ) (s : ℕ) {u u' : ℝ}
    (h : ⌊u / η⌋ = ⌊u' / η⌋) : w697876 η ψ s u = w697876 η ψ s u' := by
  have key : ∀ v : ℝ, w697876 η ψ s v =
      if (s : ℤ) ≤ ⌊v / η⌋ then ψ (⌊v / η⌋ - s).toNat else 0 := by
    intro v
    have h1 : ((s : ℝ) * η ≤ v) ↔ (s : ℤ) ≤ ⌊v / η⌋ := by
      rw [Int.le_floor, le_div_iff₀ hη, Int.cast_natCast]
    simp only [w697876]
    by_cases w573381 : (s : ℝ) * η ≤ v
    · simp only [w573381, h1.1 w573381, ite_true]
      congr 1
      rw [show (v - s * η) / η = v / η - s by field_simp, ← Int.floor_toNat, Int.floor_sub_natCast]
    · have h2 : ¬ ((s : ℤ) ≤ ⌊v / η⌋) := fun h' => w573381 (h1.2 h')
      simp only [w573381, h2, ite_false]
  rw [key u, key u', h]

theorem w958463 (y : ℝ) {M : ℕ} (hM : 0 < M) : ⌊y / M⌋ = ⌊(⌊y⌋ : ℝ) / M⌋ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ((⌊(⌊y⌋ : ℝ) / M⌋ : ℤ) : ℝ) ≤ (⌊y⌋ : ℝ) / M := Int.floor_le _
  have h2 : (⌊y⌋ : ℝ) / M < ⌊(⌊y⌋ : ℝ) / M⌋ + 1 := Int.lt_floor_add_one _
  have h3 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have h4 : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
  rw [le_div_iff₀ hM'] at h1
  rw [div_lt_iff₀ hM'] at h2
  have h5 : ⌊y⌋ < (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast h2
  have w911673 : ((⌊y⌋ : ℝ) + 1) ≤ (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * M := by
    exact_mod_cast (show ⌊y⌋ + 1 ≤ (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * (M : ℤ) by omega)
  rw [Int.floor_eq_iff, le_div_iff₀ hM', div_lt_iff₀ hM']
  constructor <;> linarith

theorem w498518 {M : ℕ} (hM : 0 < M) {k : ℤ} (h : ⌊(k : ℝ) / M⌋ ≠ ⌊((k : ℝ) + 1) / M⌋) :
    k + 1 = ⌊((k : ℝ) + 1) / M⌋ * M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have w229801 : (0 : ℤ) < M := by exact_mod_cast hM
  have a := Int.floor_le ((k : ℝ) / M)
  have b := Int.lt_floor_add_one ((k : ℝ) / M)
  have c := Int.floor_le (((k : ℝ) + 1) / M)
  have d := Int.lt_floor_add_one (((k : ℝ) + 1) / M)
  rw [le_div_iff₀ hM'] at a c
  rw [div_lt_iff₀ hM'] at b d
  have a' : ⌊(k : ℝ) / M⌋ * (M : ℤ) ≤ k := by exact_mod_cast a
  have b' : k < (⌊(k : ℝ) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast b
  have c' : ⌊((k : ℝ) + 1) / M⌋ * (M : ℤ) ≤ k + 1 := by exact_mod_cast c
  have d' : k + 1 < (⌊((k : ℝ) + 1) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast d
  rcases lt_trichotomy ⌊(k : ℝ) / M⌋ ⌊((k : ℝ) + 1) / M⌋ with hl | hl | hl
  · have := Int.mul_le_mul_of_nonneg_right (show ⌊(k : ℝ) / M⌋ + 1 ≤ ⌊((k : ℝ) + 1) / M⌋ by omega) w229801.le
    linarith
  · exact absurd hl h
  · have := Int.mul_le_mul_of_nonneg_right (show ⌊((k : ℝ) + 1) / M⌋ + 1 ≤ ⌊(k : ℝ) / M⌋ by omega) w229801.le
    linarith

end Helpers

theorem w987025 (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) (hx : 1 ≤ w231743.x) (b : Fin w231743.I) :
    (∀ τ u, 0 ≤ w231743.w664428 b τ u) ∧ (∀ τ u, w231743.w664428 b τ u ≤ w231743.sc.n) ∧
      (∀ τ u, u < 0 ∨ Real.log w231743.x ≤ u → w231743.w664428 b τ u = 0) ∧ (∀ τ, w425501 R.w253013 (w231743.w664428 b τ)) ∧
      ∀ τ, w812168 R.w253013 (w231743.w664428 b τ) (-1) (⌈Real.log w231743.x / R.w253013⌉ + 1) ≤ w231743.K + 2 := by
  have hx0 : 0 < w231743.x := by linarith
  have hη : 0 < w231743.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w231743.w835297
  have hM : 0 < R.M₀ := R.w309291
  have hM' : (0 : ℝ) < R.M₀ := by exact_mod_cast hM
  have w172889 : ∀ τ u, w231743.w664428 b τ u = ∑ ν ∈ Finset.univ.filter (fun ν => w231743.w683382 ν = b),
      w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u := fun τ u => rfl
  have hpres : ∀ ν τ u, w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u ≠ 0 →
      (w231743.start ν : ℝ) * w231743.η ≤ u ∧ u < w231743.start ν * w231743.η + β₀ ∧ ∃ j, w231743.ψ ν τ j ≠ 0 :=
    fun ν τ u h => w956905 hη (w231743.ψ_zero ν τ) h
  have hcong : ∀ τ u u', ⌊u / w231743.η⌋ = ⌊u' / w231743.η⌋ → w231743.w664428 b τ u = w231743.w664428 b τ u' := by
    intro τ u u' h
    rw [w172889, w172889]
    exact Finset.sum_congr rfl fun ν _ => w852785 hη _ _ h
  have w365556 : R.w253013 = w231743.η / R.M₀ := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ u
    rw [w172889]
    exact Finset.sum_nonneg fun ν _ => w424569 _ _ _ _
  · intro τ u
    rw [w172889]
    have hn : w231743.x ≤ (w231743.sc.n : ℝ) := by rw [w231743.w370779.n_eq]; exact Nat.le_ceil _
    by_cases w264725 : ∀ ν ∈ Finset.univ.filter (fun ν => w231743.w683382 ν = b),
        w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u = 0
    · rw [Finset.sum_eq_zero w264725]; positivity
    · push Not at w264725
      obtain ⟨w366876, w430840, h0⟩ := w264725
      rw [Finset.sum_eq_single_of_mem w366876 w430840]
      · calc _ ≤ (w231743.num w366876 : ℝ) := w262754 (w231743.w267505 w366876 τ) _ _
          _ ≤ w231743.x := w231743.num_le w366876
          _ ≤ _ := hn
      · intro ν hν w713276
        by_contra h1
        obtain ⟨a1, a2, a3⟩ := hpres ν τ u h1
        obtain ⟨w747348, w583709, w462446⟩ := hpres w366876 τ u h0
        have hb : w231743.w683382 ν = w231743.w683382 w366876 := by
          rw [(Finset.mem_filter.1 hν).2, (Finset.mem_filter.1 w430840).2]
        rcases w231743.w560302 ν w366876 w713276 hb τ a3 w462446 with h | h <;> linarith
  · intro τ u hu
    rw [w172889]
    refine Finset.sum_eq_zero fun ν _ => ?_
    by_contra h
    obtain ⟨a1, a2, -⟩ := hpres ν τ u h
    have h0 : (0 : ℝ) ≤ w231743.start ν * w231743.η := by positivity
    have h2 := w231743.w944765 ν
    rcases hu with hu | hu <;> linarith
  · intro τ u
    apply hcong
    rw [w365556]
    have e1 : u / w231743.η = u / (w231743.η / R.M₀) / R.M₀ := by field_simp
    have e2 : w231743.η / R.M₀ * ⌊u / (w231743.η / R.M₀)⌋ / w231743.η = (⌊u / (w231743.η / R.M₀)⌋ : ℝ) / R.M₀ := by
      field_simp
    rw [e1, e2]
    exact w958463 _ hM
  · intro τ
    have w573381 : Real.log w231743.x / R.w253013 = ((w231743.K * R.M₀ : ℕ) : ℝ) := by
      rw [w365556, ← w231743.w749008]; push_cast; field_simp
    have he : ∀ t : ℝ, t * (w231743.η / R.M₀) / w231743.η = t / R.M₀ := fun t => by field_simp
    have w229801 : (0 : ℤ) < R.M₀ := by exact_mod_cast hM
    rw [w812168, w573381, Int.ceil_natCast]
    have w036682 : ∀ k ∈ (Finset.Ico (-1 : ℤ) ((w231743.K * R.M₀ : ℕ) + 1)).filter
        (fun k : ℤ => w231743.w664428 b τ (k * R.w253013) ≠ w231743.w664428 b τ ((k + 1) * R.w253013)),
        k + 1 = ⌊((k : ℝ) + 1) / R.M₀⌋ * R.M₀ := by
      intro k hk
      apply w498518 hM
      intro h
      apply (Finset.mem_filter.1 hk).2
      apply hcong
      rw [w365556, he, he]
      exact h
    calc _ ≤ (Finset.Icc (0 : ℤ) (w231743.K + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun k : ℤ => ⌊((k : ℝ) + 1) / R.M₀⌋)
          · intro k hk
            have h1 := w036682 k hk
            have h2 := (Finset.mem_filter.1 hk).1
            rw [Finset.mem_Ico] at h2
            push_cast at h2
            simp only [Finset.mem_coe, Finset.mem_Icc]
            constructor
            · by_contra hc
              have := Int.mul_le_mul_of_nonneg_right
                (show ⌊((k : ℝ) + 1) / R.M₀⌋ ≤ -1 by omega) w229801.le
              linarith
            · by_contra hc
              have := Int.mul_le_mul_of_nonneg_right
                (show (w231743.K : ℤ) + 2 ≤ ⌊((k : ℝ) + 1) / R.M₀⌋ by omega) w229801.le
              linarith
          · intro k hk k' hk' w681963
            have h1 := w036682 k hk
            have h2 := w036682 k' hk'
            simp only at w681963
            rw [w681963] at h1
            linarith
      _ = w231743.K + 2 := by rw [Int.card_Icc]; omega

end w920300.w413812
