module
public import P.M41275
public import P.M14348

@[expose] public section

noncomputable section
namespace w883580.v088177

open w883580.w825613 MeasureTheory Set
open scoped ENNReal

def w990651 (B₁ : ℕ) (c μ : ℝ) : ℕ := ((Finset.range (w985889 B₁)).filter fun i => c < w425379 B₁ μ i).card

def v538031 (B₁ : ℕ) (c μ : ℝ) : ℕ := max 1 (w990651 B₁ c μ)

theorem w282240 {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (h : i < w990651 B₁ c μ) :
    c < w425379 B₁ μ i := by
  by_contra hle
  push_neg at hle
  have hsub : (Finset.range (w985889 B₁)).filter (fun j => c < w425379 B₁ μ j) ⊆
      Finset.range i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range]
    by_contra hji
    push_neg at hji
    exact absurd (lt_of_lt_of_le hj.2 (w123830 B₁ μ hji)) (not_lt.mpr hle)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have w725415 : w990651 B₁ c μ ≤ i := hcard
  omega

theorem w214902 {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (hi : i < w985889 B₁)
    (h : c < w425379 B₁ μ i) : i < w990651 B₁ c μ := by
  have hsub : Finset.range (i + 1) ⊆
      (Finset.range (w985889 B₁)).filter (fun j => c < w425379 B₁ μ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, lt_of_lt_of_le h (w123830 B₁ μ (by omega))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have w725415 : i + 1 ≤ w990651 B₁ c μ := hcard
  omega

theorem w783479 {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) {j : ℕ}
    (hj : w990651 B₁ c μ ≤ j) : w425379 B₁ μ j ≤ c := by
  by_contra hlt
  push_neg at hlt
  rcases lt_or_ge j (w985889 B₁) with hjm | hjm
  · have w725415 := w214902 hjm hlt
    omega
  · have h4 : 4 ≤ w985889 B₁ := by unfold w985889; omega
    have w693883 : (w985889 B₁ : ℝ) / 8 + 2 ≤ j := by
      have a : (4 : ℝ) ≤ w985889 B₁ := by exact_mod_cast h4
      have b : (w985889 B₁ : ℝ) ≤ j := by exact_mod_cast hjm
      linarith
    rw [w052259 hμ                  w693883] at hlt
    linarith

theorem w251473 (B₁ : ℕ) : (0 : ℝ) < w985889 B₁ := by
  have h : 0 < w985889 B₁ := by unfold w985889; omega
  exact_mod_cast h

theorem w231631 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * w990651 B₁ c μ ≤ depth (w985889 B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (w985889 B₁) c μ := ENNReal.toReal_nonneg
  rcases le_or_gt (w990651 B₁ c μ) 6 with hk | hk
  · have w911673 : (w990651 B₁ c μ : ℝ) ≤ 6 := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left w911673 hμ.le
    linarith
  · have w422271 : 6 ≤ w990651 B₁ c μ - 1 := by omega
    have hW : c < w425379 B₁ μ (w990651 B₁ c     μ - 1) := w282240 (by omega)
    have w546108 : 0 < w425379 B₁ μ (w990651 B₁  c μ - 1) := lt_of_le_of_lt hc hW
    have h1 : ENNReal.ofReal c < ENNReal.ofReal  (w425379 B₁ μ (w990651 B₁ c μ - 1)) :=
      (ENNReal.ofReal_lt_ofReal_iff w546108).2 hW
    have h2 := w139117 hB₁ hμ w422271
    have hcast : ((w990651 B₁ c μ - 1 : ℕ) :     ℝ) = (w990651 B₁ c μ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have w911673 : (6 : ℝ) ≤ ((w990651 B₁ c μ - 1 : ℕ) : ℝ) := by exact_mod_cast w422271
    have w573381 : 0 < (((w990651 B₁ c μ - 1 : ℕ) : ℝ) - 5) * μ := mul_pos (by linarith) hμ
    have h3 := w031182 (w251473                  B₁) w573381 (lt_of_lt_of_le h1 h2)
    rw [hcast] at h3
    linarith

theorem w232335 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    depth (w985889 B₁) c μ ≤ μ * v538031 B₁ c μ := by
  have hL : 1 ≤ v538031 B₁ c μ := le_max_left _ _
  have hW : w425379 B₁ μ (v538031 B₁ c μ) ≤ c := w783479 hc hμ (le_max_right _ _)
  by_contra hlt
  push_neg at hlt
  have hL' : (1 : ℝ) ≤ v538031 B₁ c μ := by exact_mod_cast hL
  have w573381 : 0 < (v538031 B₁ c μ : ℝ) * μ := mul_pos (by linarith) hμ
  have h1 := w817580 (w251473 B₁) w573381 (by linarith)
  have h2 := w821174 hB₁ hμ hL
  have h3 : ENNReal.ofReal (w425379 B₁ μ (v538031 B₁ c μ)) ≤ ENNReal.ofReal c :=
    ENNReal.ofReal_le_ofReal hW
  exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans h3))

theorem w065045 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * v538031 B₁ c μ ≤ depth (w985889 B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (w985889 B₁) c μ := ENNReal.toReal_nonneg
  rcases Nat.eq_zero_or_pos (w990651 B₁ c μ) with h0 | hpos
  · have hl : v538031 B₁ c μ = 1 := by simp [v538031, h0]
    rw [hl]
    push_cast
    linarith
  · have hl : v538031 B₁ c μ = w990651 B₁ c μ := by
      unfold v538031
      exact max_eq_right hpos
    rw [hl]
    exact w231631 hB₁ hc hμ

theorem w852689 (B₁ : ℕ) (c : ℝ) : Antitone fun μ : ℝ => v538031 B₁ c μ := by
  intro μ μ' h
  show max 1 (w990651 B₁ c μ') ≤ max 1 (w990651 B₁ c μ)
  apply max_le_max le_rfl
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_lt_of_le hi.2 (w430046 B₁ i h)⟩

theorem w672209 {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : (w985889 B₁ : ℝ) / 3 ≤ μ) :
    v538031 B₁ c μ = 1 := by
  have h0 : w990651 B₁ c μ = 0 := by
    unfold w990651
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [w291950 hμ i]
    exact not_lt.mpr hc
  simp [v538031, h0]

theorem w991492 {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    (v538031 B₁ c μ : ℝ) ≤ (w985889 B₁ : ℝ) / 8 + 3 := by
  have hsub : (Finset.range (w985889 B₁)).filter (fun i => c < w425379 B₁ μ i) ⊆
      Finset.range ((B₁ + 6) / 2) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    have w688553 : (i : ℝ) < (w985889 B₁ : ℝ) / 8 + 2 := by
      by_contra w112245
      push_neg at w112245
      have h0 := w052259 hμ w112245
      rw [h0] at hi
      linarith [hi.2]
    have hw : (w985889 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by unfold w985889; push_cast; ring
    rw [hw] at w688553
    have h2 : (2 * (i : ℝ)) < (B₁ : ℝ) + 5 := by linarith
    have h2' : 2 * i < B₁ + 5 := by exact_mod_cast h2
    omega
  have w810971 : w990651 B₁ c μ ≤ (B₁ + 6) / 2 := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact hcard
  have w378092 : v538031 B₁ c μ ≤ (B₁ + 6) / 2 := by
    unfold v538031
    exact max_le (by omega) w810971
  have h1 : (((B₁ + 6) / 2 : ℕ) : ℝ) ≤ ((B₁ + 6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := Nat.cast_div_le
  have h2 : (v538031 B₁ c μ : ℝ) ≤ (((B₁ + 6) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr w378092
  have hw : (w985889 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by unfold w985889; push_cast; ring
  rw [hw]
  have w860464 : ((B₁ + 6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = ((B₁ : ℝ) + 6) / 2 := by push_cast; ring
  linarith

end w883580.v088177
