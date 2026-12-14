import P.M83667
import P.M88914

open NumberField Height Module w439130.V.w618655

namespace w439130.w705092.w151119
open w541206

theorem w176149 {δ r r' : ℕ} {ε ε' B B' : ℝ} (h : w348940 δ r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : w348940 δ r' ε' B' := by
  intro F _ _ hF G x hG hs hx
  refine (h F (hF.trans hr) G x hG hs hx).trans ?_
  have p := logHeight_nonneg fun m : G.support => G.coeff m
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem w671477 (w284285 : w070236) {H : ℕ → ℕ} (hH : w767388 H)
    (h : ∀ s g, 0 < g → g ≤ s → w803467 g s (1 / (s + 1)) (H s)) {s δ : ℕ} (three : 3 ≤ δ) (hδ : δ ≤ s) :
    w348940 δ s (1 / (s + 1)) (w126701 H s) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 3 * s ^ 2 * (s + 1) := ⟨_, rfl⟩
  have pos : 0 < w236986 δ := Nat.choose_pos (by omega)
  have sq : w236986 δ ≤ s ^ 2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) 2)
  have st : 3 * s ≤ t := by nlinarith [pow_pos (show 0 < s by omega) 2]
  have gt : w236986 δ ≤ t := by nlinarith
  have t1 : (1 : ℝ) ≤ t + 1 := by simp
  refine w176149 (w284285 δ t _ _ three (by positivity) ((div_le_one (by positivity)).2 t1) (h t _ pos gt))
    (by omega) ?_ ?_
  · have a : (3 : ℝ) ≤ δ := by exact_mod_cast three
    have b : (δ : ℝ) ≤ s := by exact_mod_cast hδ
    have c : ((δ : ℝ) - 1) ^ 2 ≤ (s : ℝ) ^ 2 := by nlinarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ht]
    push_cast
    nlinarith
  · have w684822 : t ≤ H^[1] s := by
      refine le_trans ?_ (hH.w738684 (i := 0) (x := s + 2) (y := 5) le_rfl (by simp; omega))
      calc t = 3 * s ^ 2 * (s + 1) := ht
        _ ≤ (s + 2) ^ 2 * (s + 2) ^ 2 * (s + 2) := by gcongr <;> nlinarith
        _ = (s + 2) ^ 5 := by ring
    have up : ∀ {x i : ℕ}, x ≤ H^[i] t → x ≤ H^[i + 1] s := fun {x i} hx => hx.trans (hH.w907279 i w684822)
    have a : small (w236986 δ) ≤ H^[7] s := up (w726331 hH gt).2
    have b : (3 * δ) ^ 7 ≤ H^[7] s := hH.up (hH.v049081 (i := 1) (by omega) (by omega)) (by norm_num)
    have c := hH.v707039 (hH.v707039 b b) (hH.v707039 a a)
    have d := hH.v707039 (hH.up (hH.v073861 w684822) (by norm_num : 1 + 1 ≤ 10)) (hH.v904578 (hH.up w684822 (by norm_num)) c)
    have e := (hH.up d (by norm_num : 10 + 1 ≤ 99 ^ 1)).trans (hH.w111181 (by norm_num) s)
    rw [← two_mul, ← two_mul] at e
    rw [max_eq_left (by positivity)]
    exact_mod_cast e

theorem w309992 {H : ℕ → ℕ} (h : ∀ s δ, 3 ≤ δ → δ ≤ s → w348940 δ s (1 / (s + 1)) (H s)) :
    w650663 := by
  intro δ r three ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, w176149 (h (δ + r + n) δ three (by omega)) (by omega) (le_trans ?_ hn.le) le_rfl⟩
  gcongr
  omega

end w439130.w705092.w151119
