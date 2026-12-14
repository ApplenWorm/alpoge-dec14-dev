import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289)
open w439130.G (w036615 w536022)

section
variable {A : v166225} {n : ℕ} {K : v479324 A n}

private theorem w115755 (h : K.w306008) {ℓ N X₀ w974918 : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (w453151 : ℓ ≤ K.L) (w640087 : 0 ≤ X₀) (w279851 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (w593295 : 0 ≤ w974918) (w813441 : w974918 ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.w485201 50 * X₀ + K.w485201 60 * (w974918 + 2 * (N * K.w485201 50)) + 1) ≤
      N * ((K.w485201 9 - 2 * K.w485201 10) * K.lam * K.J) := by
  have w513829 := h.w705503
  have w605702 := h.w885716
  have hQ := h.w955518
  have hL := h.w848826
  have w595136 : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg w595136 (mul_nonneg w605702.le w513829.le)
  have w406841 : (K.Q : ℝ) ^ 8 * K.w485201 50 = K.w485201 42 :=
    h.w576254 (a := 8) (i := 42) (j := 50) (by norm_num)
  have w776187 : (K.Q : ℝ) ^ 31 * K.w485201 73 = K.w485201 42 :=
    h.w576254 (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.w485201 60 = K.w485201 73 * K.J := v479324.w306008.w905924 60
  have b₁ : ℓ * (N * K.w485201 50 * X₀) ≤ K.w485201 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right w453151 w640087).trans w279851
    calc ℓ * (N * K.w485201 50 * X₀) = (N * K.w485201 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.w485201 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg w595136 (h.w317451 50).le)
      _ = K.w485201 42 * (N * (K.lam * K.J)) / 2 := by rw [← w406841]; ring
  have b₂ : ℓ * (K.w485201 60 * (w974918 + 2 * (N * K.w485201 50))) ≤ K.w485201 42 * (N * (K.lam * K.J)) := by
    have w502008 : K.w485201 50 ≤ K.lam := (h.w841343 (Nat.zero_le 50)).trans_eq v479324.w306008.w962076
    have w660186 : w974918 + 2 * (N * K.w485201 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left w502008 w595136
      linarith
    have w376242 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.w189020 (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.w521076]
    have w264636 := (h.w317451 60).le
    have w153027 := (h.w317451 73).le
    calc ℓ * (K.w485201 60 * (w974918 + 2 * (N * K.w485201 50)))
        ≤ K.L * (K.w485201 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul w453151 (mul_le_mul_of_nonneg_left w660186 w264636)
            (mul_nonneg w264636 (add_nonneg w593295
              (mul_nonneg zero_le_two (mul_nonneg w595136 (h.w317451 50).le)))) hL.le
      _ = (K.w485201 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.w485201 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.w485201 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.w485201 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w376242 w153027) hP
      _ = K.w485201 42 * (N * (K.lam * K.J)) := by rw [← w776187]; ring
  have b₃ : ℓ ≤ K.w485201 42 * (N * (K.lam * K.J)) := by
    have w065034 : K.L ≤ K.J := div_le_self w513829.le (h.v523752 13)
    have h1 : 1 ≤ K.w485201 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.w829988 (by norm_num)) hN) h.w582702
    calc ℓ ≤ K.J := w453151.trans w065034
      _ ≤ (K.w485201 42 * N * K.lam) * K.J := le_mul_of_one_le_left w513829.le h1
      _ = K.w485201 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.w485201 10 + 3 * K.w485201 42 ≤ K.w485201 9 := by
    have c₁ := h.w059576 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.w059576 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.w841343 (i := 9) (j := 41) (by norm_num)
    linarith [h.w317451 9, h.w317451 10, h.w317451 42]
  have w780938 := mul_le_mul_of_nonneg_right hm hP
  have w325837 : 0 ≤ K.w485201 42 * (N * (K.lam * K.J)) := mul_nonneg (h.w317451 42).le hP
  have hsplit : ℓ * (N * K.w485201 50 * X₀ + K.w485201 60 * (w974918 + 2 * (N * K.w485201 50)) + 1) =
      ℓ * (N * K.w485201 50 * X₀) + ℓ * (K.w485201 60 * (w974918 + 2 * (N * K.w485201 50))) + ℓ := by ring
  have hgoal : N * ((K.w485201 9 - 2 * K.w485201 10) * K.lam * K.J) =
      K.w485201 9 * (N * (K.lam * K.J)) - 2 * (K.w485201 10 * (N * (K.lam * K.J))) := by ring
  have w584416 : 2 * (K.w485201 10 * (N * (K.lam * K.J))) + 3 * (K.w485201 42 * (N * (K.lam * K.J))) ≤
      K.w485201 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.w485201 10 + 3 * K.w485201 42) * (N * (K.lam * K.J)) =
        2 * (K.w485201 10 * (N * (K.lam * K.J))) + 3 * (K.w485201 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem w943989 : w488538 := by
  intro w850199 w514295 w322754 w745768 w676694 w400779 A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have w785338 := w850199 K dep τ h hs
  have w341874 := w514295 K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have w463900 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have w122429 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) w463900
  have w453151 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.w846178.1])
  obtain ⟨a, w855060, w631855, w048191, w868256⟩ :=
    w322754 K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have w411013 : K.w765278 R.Z (K.w581994 (w529675 K dep)) a y (N * K.w485201 50) 10 (K.Q ^ 10) :=
    w745768 K h (v929462 K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.w024166.1 w785338.w999859 w785338.kind.2
      w855060 w631855 hy
  have w002935 : K.S.w889322 R.Z ((10 : ℕ) * K.π) :=
    ((w676694 K h).2 R.Z (v115716 K dep τ) R.w024166 w785338.card.1).1 (fun α => (w785338.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.w695891 (i := 10) (j := 59) (by norm_num)
    have h2 := h.w078410 10
    omega
  have dst := (w400779 K h R.Z (K.w581994 (w529675 K dep)) a (v604374 K dep τ) y R.y₀ (N * K.w485201 50) (K.w485201 60)
    10 100 (K.Q ^ 10) 1 w002935 w411013 R.w595336 le_rfl (by norm_num) hc).2.1
  have w427330 := ((A.v132842 q).w429547 y ((m : ℝ≥0) • R.y₀)).1
  rw [w560912.w500733, w903466.w659468, NNReal.coe_natCast] at w427330
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * w530770 y.w219048 R.y₀.w219048) ≤
      Real.log ((q : ℕ) : ℝ) * (A.v132842 q).b y (R.v749107 q m) :=
    mul_le_mul_of_nonneg_left w427330 w463900
  have w640087 : 0 ≤ w113447 K.S (v604374 K dep τ) 0 := by unfold w113447; exact Real.sqrt_nonneg _
  have w593295 : 0 ≤ w113447 K.S a 0 := by unfold w113447; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (w915440 K.S (fun x => (a x : ℝ))
      (fun x => (v604374 K dep τ x : ℝ)) - (N * K.w485201 50 * w113447 K.S (v604374 K dep τ) 0 +
        K.w485201 60 * (w113447 K.S a 0 + 2 * (N * K.w485201 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * w530770 y.w219048 R.y₀.w219048 :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) w122429
  have w032394 := w115755 h (N := N) (Nat.one_le_cast.2 hN) w122429 w453151 w640087 w341874.all w593295 w048191
  linarith [w868256, hI, hb, w032394]

end w439130.w906888.w682013.v992012
