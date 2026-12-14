import P.M20832

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w455204 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

private theorem w191123 (F : Type) [Field F] [NumberField F] : 0 ≤ v200100 F := by
  unfold v200100; positivity

private theorem w457247 (hH : w291650) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ w986759 q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (w986759 q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have hfl : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
  constructor
  · have h2 := Nat.pow_log_le_self q (Nat.one_le_iff_ne_zero.mp hfl)
    have h3 : ((q ^ w986759 q x : ℕ) : ℝ) ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  · have h2 := Nat.lt_pow_succ_log_self hq.one_lt ⌊house (x : F)⌋₊
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (w986759 q x + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem w255018 {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ} (hq : 1 ≤ q)
    (hB : 1 ≤ B) (h : house (y : F) ≤ B * (q : ℝ) ^ m) : w168457 y - m * Real.log q ≤ Real.log B := by
  have hqm : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hq)
  have hmax : max 1 (house (y : F)) ≤ B * (q : ℝ) ^ m := max_le (by nlinarith) h
  have h2 := Real.log_le_log (lt_max_of_lt_left one_pos) hmax
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
  simp only [w439130.v896959.w168457]
  linarith

private theorem w965740 {Q' : ℕ} {x L J : ℝ} (hx : x ≤ L) (hL : Q' * L ≤ J) : Q' * x ≤ J :=
  (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hL

theorem w115441 : w280023 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c w513829 hq w097668 _ w669174 hz w766263 w035530 j a ha
  set x := z (u j)
  set i := w986759 q x
  have hx : x ≠ 0 := (w766263 j).1
  have hk : (0 : ℝ) < w885182 k := by
    have : 0 < k := lt_of_lt_of_le hn hnk
    unfold w885182; push_cast; positivity
  have w142431 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hr0 := w191123 F
  have hB : (1 : ℝ) ≤ 3 + v200100 F := by linarith
  obtain ⟨w751579, w788307⟩ := w457247 hH hq hx
  rcases ha with rfl | rfl
  ·
    have hden : (w859413 (s := s) n k q J τ z u (w147868 j () 2) : ℝ) = i + 1 := by
      show ((w986759 q (z (u j)) + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have w240723 : w716883 (s := s) n k τ u (w147868 j () 2) * (w885182 k * J) = (1 / 4 + w455204 k) * J := by
      show (1 / 4 + w455204 k) / (w885182 k : ℝ) * (w885182 k * J) = _
      field_simp
    rw [hden, w240723]
    constructor
    · have h1 : (i : ℝ) * Real.log q ≤ w168457 x := by
        rw [← Real.log_pow]
        simp only [w439130.v896959.w168457]
        exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) (w751579.trans (le_max_right _ _))
      obtain ⟨hl, -, hτ⟩ := hz (u j)
      have : τ (u j) * J ≤ 1 / 4 * J := mul_le_mul_of_nonneg_right hτ w513829.le
      nlinarith
    · refine w965740 ?_ w669174
      have hnum : w696057 (s := s) n k q J z u c (w147868 j () 2) =
          (q : 𝓞 F) ^ (w529005 n k q J + i + 1) - c j * x := rfl
      rw [hnum]
      have hcast : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine w255018 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ (w529005 n k q J + i + 1) - c j * x) 1).2.2.1
      rw [hw]
      calc w (((q : 𝓞 F) ^ (w529005 n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ v200100 F * w (x : F) := w035530 j w
        _ ≤ v200100 F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ v200100 F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left w788307.le hr0
        _ ≤ (3 + v200100 F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (w859413 (s := s) n k q J τ z u (w147868 j () 3) : ℝ) = w529005 n k q J + 1 := by
      show ((w529005 n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have w240723 : w716883 (s := s) n k τ u (w147868 j () 3) * (w885182 k * J) = (1 / (w582906 n k : ℝ) + 2 * w455204 k) * J := by
      show (1 / (w582906 n k : ℝ) + 2 * w455204 k) / (w885182 k : ℝ) * (w885182 k * J) = _
      field_simp
    rw [hden, w240723]
    constructor
    · have hr : (0 : ℝ) < w582906 n k := by
        have : 0 < k := lt_of_lt_of_le hn hnk
        unfold w582906; push_cast; positivity
      have hc := Nat.ceil_lt_add_one (div_nonneg w513829.le (mul_pos hr w142431).le)
      have h1 : (w529005 n k q J : ℝ) * Real.log q < J / w582906 n k + Real.log q := by
        have h2 := mul_lt_mul_of_pos_right hc w142431
        have h3 : J / ((w582906 n k : ℝ) * Real.log q) * Real.log q = J / w582906 n k := by
          field_simp
        unfold w529005; nlinarith
      have h4 : J / (w582906 n k : ℝ) = 1 / w582906 n k * J := by ring
      nlinarith
    · refine w965740 ?_ w669174
      have hnum : w696057 (s := s) n k q J z u c (w147868 j () 3) = c j := rfl
      rw [hnum]
      have hcast : ((w529005 n k q J : ℝ) + 1) = ((w529005 n k q J + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine w255018 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F (c j) 1).2.2.1
      rw [hw, ← w.norm_embedding_eq]
      set e := w.embedding
      have hU : 0 < ‖e (x : F)‖ := by
        rw [norm_pos_iff, map_ne_zero]
        exact_mod_cast hx
      have hbx : house (x : F) ≤ 3 * ‖e (x : F)‖ := (w766263 j).2 e
      have hsx : ‖e ((((q : 𝓞 F) ^ (w529005 n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤ v200100 F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact w035530 j w
      have w759487 : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (w529005 n k q J + i + 1) - e ((((q : 𝓞 F) ^ (w529005 n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have w728137 : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (w529005 n k q J + 1) * (3 * ‖e (x : F)‖) + v200100 F * ‖e (x : F)‖ := by
        rw [← norm_mul, w759487]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (w529005 n k q J + i + 1) = (q : ℝ) ^ (w529005 n k q J + 1) * (q : ℝ) ^ i := by ring
        have w190203 : (0 : ℝ) ≤ (q : ℝ) ^ (w529005 n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (w751579.trans hbx) w190203
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (w529005 n k q J + 1) * 3 + v200100 F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤ ((q : ℝ) ^ (w529005 n k q J + 1) * 3 + v200100 F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have w094685 : (1 : ℝ) ≤ (q : ℝ) ^ (w529005 n k q J + 1) := one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end w439130.w906888.w735106
