module
public import P.M71488
public import P.M44890

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.v468098.w784141

open w883580 w920300.w771498 w920300.v468098 w920300.v468098.v811615

theorem w110804 {C : ℕ → Prop} [DecidablePred C] (hC : ∀ {m n : ℕ}, m ≤ n → C n → C m) {r : ℕ}
    (hr : ∀ n, C n → n < r) (ν : ℕ) : C ν ↔ ν < ((Finset.range r).filter C).card := by
  constructor
  · intro hν
    have hs : Finset.range (ν + 1) ⊆ (Finset.range r).filter C := by
      intro m hm
      simp only [Finset.mem_range] at hm
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (by omega) (hr ν hν), hC (by omega) hν⟩
    have := Finset.card_le_card hs
    simp only [Finset.card_range] at this
    omega
  · intro hlt
    by_contra hν
    have hs : (Finset.range r).filter C ⊆ Finset.range ν := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      by_contra w178630
      exact hν (hC (by omega) hm.2)
    have := Finset.card_le_card hs
    simp only [Finset.card_range] at this
    omega

theorem w587342 {η β : ℝ} (hβ : β ≤ 4) {r h₀ : ℕ} (x : Fin (w021946 β r + 1) × Fin (2 ^ h₀))
    (k : ℤ) (ν : ℕ) :
    (((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * w719490 1 η β r (x.1 : ℕ) ν k) ↔ ν < w881689 η β r h₀ x k := by
  unfold w881689
  classical
  convert w110804 (C := fun ν => ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * w719490 1 η β r (x.1 : ℕ) ν k)
    ?_ ?_ ν
  · intro m n hmn hn
    exact hn.trans (mul_le_mul_of_nonneg_left (w357729 one_pos η β r (Nat.lt_succ_iff.mp x.1.isLt) k hmn) (by positivity))
  · intro n hn
    by_contra hnr
    rw [w435895 one_pos η hβ r _ (not_lt.mp hnr), mul_zero] at hn
    exact absurd hn (not_le.mpr (by positivity))

theorem w328583 {h η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) (hβ : β ≤ 4) (φ : Φ)
    (i : Fin (r + 1)) (x : w857495 β r h₀) :
    w079898 h₀ (w934859 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), x.1.1), x.1.2) =
      w323308 r (w634396 η β r h₀) (w508161 φ i x) := by
  funext j k
  simp only [w079898, w934859, w323308, w189047.w225257, w928885, w634396, w508161, w282091 hh]
  have hi := i.isLt
  have key := w587342 (η := η) hβ x.1 k ((i : ℕ) + j)
  by_cases hc : ((x.1.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * w719490 1 η β r (x.1.1 : ℕ) ((i : ℕ) + j) k
  · have hj : j < w881689 η β r h₀ x.1 k + (r - i) - r := by have := key.1 hc; omega
    simp only [hc, hj, ↓reduceIte]
  · have hj : ¬j < w881689 η β r h₀ x.1 k + (r - i) - r := by intro hj; exact hc (key.2 (by omega))
    simp only [hc, hj, ↓reduceIte]

theorem w582639 {η β : ℝ} {r h₀ : ℕ} {x : Fin (w021946 β r + 1) × Fin (2 ^ h₀)} {k : ℤ}
    (w713276 : w881689 η β r h₀ x k ≠ 0) : w185362 1 η β k := by
  unfold w881689 at w713276
  obtain ⟨ν, hν⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero w713276)
  rw [Finset.mem_filter] at hν
  refine w736612 (r := r) (l := (x.1 : ℕ)) (ν := ν) fun h0 => ?_
  rw [h0, mul_zero] at hν
  exact absurd hν.2 (not_le.mpr (by positivity))

theorem w482795 (r : ℕ) : w021946 (1 / 20) r = 1200 * r := by
  unfold w021946
  rw [show 60 * (r : ℝ) / (1 / 20) = ((1200 * r : ℕ) : ℝ) by push_cast; ring]
  exact Nat.ceil_natCast _

theorem w161039 {η : ℝ} (hη : 0 < η) {r l : ℕ} (hr : 1 ≤ r) (hl : (l : ℝ) ≤ 3 * r) {ν : ℕ}
    (hν : (ν : ℝ) < r / 500) {k : ℤ} (w578897 : 1.4 * (1 - 1 / 400) ≤ Real.exp (k * η))
    (w053627 : Real.exp ((k + 1) * η) ≤ 1.4 * (1 + 1 / 400)) :
    (1 : ℝ) / 1400 ≤ (w719490 1 η (1 / 20) r l ν k : ℝ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have w058584 : Real.exp (k * η) ≤ Real.exp ((k + 1) * η) := Real.exp_le_exp.mpr (by nlinarith)
  have w754444 : w185362 1 η (1 / 20) k := by
    unfold w185362 w841399 w716089
    constructor <;> norm_num at w578897 w053627 ⊢ <;> linarith
  have w935400 : (ν : ℝ) / r < 1 / 500 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have w221587 : (0 : ℝ) ≤ (ν : ℝ) / r := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hb : max 0 (1 - (ν : ℝ) / r) = 1 - (ν : ℝ) / r := max_eq_right (by linarith)
  set b := 1 - (ν : ℝ) / r with w749989
  have hb1 : 998 / 1000 ≤ b := by linarith
  have hb2 : b ≤ 1 := by linarith
  have hR : ((w021946 (1 / 20) r : ℕ) : ℝ) = 1200 * r := by rw [w482795]; push_cast; ring
  have hρ : ((w288658 (1 / 20) r : ℕ) : ℝ) = 1202 * r := by
    simp only [w288658, w482795]; push_cast; ring
  have hθ : w536569 (1 / 20) r = (2 - 1 / 20 / 2) * (1200 * r) / (3 * (1202 * r)) := by
    unfold w536569; rw [hR, hρ]
  set μ := w716089 1 η k with w348278
  have hμ1 : 13965 / 10000 ≤ μ := by simp only [w348278, w716089]; norm_num at w578897 ⊢; linarith
  have w989617 : μ ≤ 14035 / 10000 := by simp only [w348278, w716089]; norm_num at w053627 ⊢; linarith
  have hG : 138 / 100 ≤ 6 * min (7 / 5 * 1 * b) μ - 3 * (7 / 5 * 1) * b - 2 * μ := by
    rcases min_cases (7 / 5 * 1 * b) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hG' : 138 / 100 ≤ max 0 (6 * min (7 / 5 * 1 * b) μ - 3 * (7 / 5 * 1) * b - 2 * μ) :=
    hG.trans (le_max_right _ _)
  have w967578 : (0 : ℝ) < r := by linarith
  have w107972 : (1 : ℝ) / 1400 ≤ w614566 1 (1 / 20) r b (r * b) l μ - w536569 (1 / 20) r := by
    rw [hθ]
    unfold w614566 w841399
    rw [hR, hρ]
    have w779249 := mul_le_mul_of_nonneg_right hG' (by linarith : (0 : ℝ) ≤ 1200 * r / 2 - l)
    have w877478 : 998 / 1000 * (r : ℝ) ≤ r * b := by nlinarith
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have e1 : (2 - 1 / 20 / 2) * (1200 * (r : ℝ)) / (3 * (1202 * r)) = 79 * 400 / (40 * 1202) := by
      field_simp; ring
    rw [e1]
    nlinarith
  unfold w719490
  simp only [w754444, ↓reduceIte]
  rw [hb, Real.coe_toNNReal _ (by linarith)]
  exact w107972

end w920300.v468098.w784141
