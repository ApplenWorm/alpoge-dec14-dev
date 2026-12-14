import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.G (w036615 w536022)

private theorem w833741 (hR : w920055) (hG : w976163) (hK' : w863981) (w467552 : w749415)
    (hB : w346647) (hD : w035077) {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : v235887 K dep τ) (hK : K.Std)
    (hS : v088177 K dep τ) (s t : w036615 dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.w152852 y ∧ K.w493815 y ∧ K.w765278 a.F (K.w581994 (w536022 dep)) (G.wt dep s t) y (K.w485201 60) 100 1 ∧
      A.D y ≤ K.v818239 a.w975828 (G.wt dep s t) + K.w485201 60 * K.lam * K.J ∧ w225675 y.w219048 ≤ K.Q * K.lam ∧
      A.w781854 a.q a.Λ y ≤ 2 * K.w485201 9 * K.lam * K.J := by
  have hN := hK.num
  have w333706 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).w443029 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.w955518]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.w189020 (by norm_num)
  obtain ⟨y, w181829, hrp, w173801⟩ := hK' K hK a.F a.w975828 (G.wt dep s t) a.w024166
    (fun α => (a.size α).1) w333706.card.2.2 hsum
  have w887369 : K.S.w889322 a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.w975828 a.w024166 w333706.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have w254702 := (hD K hN a.F (K.w581994 (w536022 dep)) (G.wt dep s t) (G.wt dep s t) y y (K.w485201 60) (K.w485201 60)
    100 100 1 1 w887369 hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.w695891 (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have w587241 : K.w765278 a.F (K.w581994 (w536022 dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.w485201 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (w467552 K hN a.F (K.w581994 (w536022 dep))).mono _ y _ _ _ _ _ _ hrp (hN.w841343 (by norm_num))
      (by norm_num) (hN.w078410 10)
  have w169087 := a.w464261 1 s t y one_pos hst w587241
  simp only [Nat.cast_one, one_mul] at w169087
  have w264636 : K.w485201 60 ≤ K.lam := (hN.w841343 (Nat.zero_le 60)).trans_eq v479324.w306008.w962076
  have w605702 : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.w311877, hN.w885716]
  have w280510 : K.w485201 60 * K.lam * K.J ≤ K.w485201 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.w841343 (by norm_num)) hN.w885716.le) hN.w705503.le
  refine ⟨y, hrp.1.1, w181829, hrp, w173801, ?_, ?_⟩
  · have := (abs_le.1 w254702).2
    linarith
  · unfold v166225.w781854
    linarith

theorem w703825 : w703409 := by
  intro hR hG hK' w467552 hB hD w506021 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : w036615 dep → ℝ≥0, ∃ y : A.M.F, A.w152852 y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.w493815 y ∧ K.w765278 a.F (K.w581994 (w536022 dep)) (G.wt dep s t) y (K.w485201 60) 100 1 ∧
      A.D y ≤ K.v818239 a.w975828 (G.wt dep s t) + K.w485201 60 * K.lam * K.J ∧ w225675 y.w219048 ≤ K.Q * K.lam ∧
      A.w781854 a.q a.Λ y ≤ 2 * K.w485201 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := w833741 hR hG hK' w467552 hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (w506021 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : w036615 dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.w485201 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.w485201 4 * K.J) ≤ A.w389865 a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.w829988 (i := 4) (by norm_num)
      linarith
  choose w499190 w388534 w005566 w432601 using hl
  exact ⟨⟨x, w499190, hxf, hxr, fun s t b => ⟨w388534 s t b, w005566 s t b⟩, w432601⟩⟩

end w439130.w906888.w682013.v992012
