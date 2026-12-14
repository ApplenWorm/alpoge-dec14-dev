module

public import P.M54965

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace w357961.w080701.w564828
open w903466 v767560 w904492 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {G P Q R Y : v287062 a}
theorem w423240 {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast x.2.trans h₁.le
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = q := by
    rw [show (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = ((q.toNNRat : ℚ≥0) : ℝ) from
      map_nnratCast NNReal.toRealHom _, ← Rat.cast_nnratCast, Rat.coe_toNNRat q hq]
  refine ⟨q.toNNRat, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe, e] <;> assumption
def w353847 (P R : v287062 a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : v287062 a) (c : ℝ≥0), Le G (c • R) → v874542 P G → θ * w087324 P G ≤ σ * w087324 R G
theorem w353847.mono {θ σ θ' σ' : ℝ≥0} (h : w353847 P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') :
    w353847 P R θ' σ' := by
  intro G c hG hPG
  nlinarith [h G c hG hPG, hPG.w190131, (w628922 hG).symm.w190131,
    NNReal.coe_le_coe.2 hθ, NNReal.coe_le_coe.2 hσ]
def v795985 (P R : v287062 a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : v287062 a,
    w499469 ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ w970258 Y Q ∧ v874542 P Q ∧ v874542 R Q
variable [IsAlgClosed K] (hM : M.v296260 = 1)
include hM
theorem w325817 (hR : R.w775541) (hP : P.w775541) (h : v874542 P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : w353847 P R θ σ := by
  intro G c hG hPG
  have w889387 := (w628922 hG).symm
  have ha := w363886 hM hR hP h hG
  have hT := w302790 (A := (θ * 2) • P) (B := (2 : ℝ≥0) • R) (C := (θ * ((p : ℝ≥0) + 1)) • R)
    (h.smul _ _) (R.w863753.smul _ _) (h.smul _ _) G
  have e : w219913 (θ • (2 : ℝ≥0) • P) ((2 : ℝ≥0) • R) G = 2 * w219913 (θ • P) R G := by
    rw [v287062.v464683, mul_comm, ← v287062.v464683, w824114]; norm_num
  rw [← v287062.v464683 θ, ← v287062.v464683 θ, w824114, e, w340639 (θ • P),
    w695699 hle (w915175 hPG θ) w889387, w286814,
    v287062.v464683 θ, w163383 w889387] at hT
  have w956896 : (θ : ℝ) ≤ σ := h₁
  have h2 : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
  have hmul := mul_le_mul_of_nonneg_left ha θ.2
  push_cast at hT hmul
  rcases le_total (2 : ℝ) (θ * (p + 1)) with hk | hk
  · rw [abs_of_nonpos (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right w956896 w889387.w190131, hPG.w190131]
  · rw [abs_of_nonneg (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right h2 w889387.w190131, hPG.w190131]
theorem w736029 {ε θ σ t : ℝ≥0} (h : v874542 P R) (hle : Le (θ • P) R) (hd : w353847 P R θ σ)
    (hY : w499469 ((ε * θ) • P) (t • R) Y) (hQ : w970258 Y Q) (hPQ : v874542 P Q) (w582426 : v874542 R Q) :
    θ * (w087324 Q P - w087324 Y P) ≤ σ * (w087324 Q R - w087324 Y R) := by
  have w297935 := v637389 hY (w066093 R ε t) (by rw [← v287062.v464683]; exact hle.smul ε)
  have w498202 := hY.v670676 (w915175 P.w863753 _) (w915175 h.symm _)
  have w311415 := w628922 w297935
  obtain ⟨⟨G, hG⟩, w941570⟩ := w970258.le hM hQ
  have w967377 := hG.w748853 w311415 w582426.symm
  have w282145 := hG.w748853 w498202 hPQ.symm
  have w568790 : Le G (((p : ℝ≥0) * (ε + t)) • R) := by
    rw [← v287062.v464683]
    exact ((w133998 hG.symm).trans w941570 (w017564 hG.1.symm _)).trans (w297935.smul _)
      (w017564 (w017564 w967377 _) _)
  have hD := hd G _ w568790 w282145.symm
  rw [hG.w087324 w498202 w282145, hG.w087324 w311415 w967377, w902473 G P, w902473 G R]
  simpa using hD
theorem w121295 {ε θ σ t : ℝ≥0} (hR : R.w775541) (h : v874542 P R) (hle : Le (θ • P) R)
    (hd : w353847 P R θ σ) (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : w499469 ((ε * θ) • P) (t • R) Y)
    (hQ : w970258 Y Q) (hPQ : v874542 P Q) (w582426 : v874542 R Q) :
    2 * (p - 1) * w219913 (θ • P) (σ • R) R ≤ (p - 1) * (σ * w087324 R R - θ * w087324 P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * w087324 R R - 2 * σ * θ * w087324 P R + θ ^ 2 * w087324 P P)) := by
  have w353783 := w915175 h (ε * θ)
  have w266118 := w915175 R.w863753 t
  have hPP' := w915175 P.w863753 (ε * θ)
  have w434995 := w915175 h.symm t
  have w297935 := hY.v670676 w353783 w266118
  have w498202 := hY.v670676 hPP' w434995
  have iR := hY.w087324 w353783 w266118
  have w370917 := hY.w087324 hPP' w434995
  have w529005 := hY.w087324 (w915175 hPQ _) (w915175 w582426 _)
  have iY := hY.w087324 (w915175 w498202.symm _) (w915175 w297935.symm _)
  simp only [w286814] at iR w370917 w529005 iY
  rw [w902473 R P] at w370917
  rw [w902473 P Q, w902473 R Q] at w529005
  rw [w902473 P Y, w370917, w902473 R Y, iR] at iY
  have hD := w736029 hM h hle hd hY hQ hPQ w582426
  have hb := w373116 hR w297935
  rw [mul_pow, w387022 w297935, hQ.eq, w621962 hQ.compat] at hb
  have hRS : R.S ^ 2 ≤ w938749 R Q ^ 2 := pow_le_pow_left₀ (w603083 _) (w702726 hM R hQ.w368210) 2
  rw [w621962 w582426, w902473 R Q] at hRS
  simp only [← w946482] at hb hRS
  have w744013 : w499469 ((ε * σ) • R) (t • R) R := by
    simpa only [ht, v287062.v660773] using w066093 R (ε * σ) t
  have hN : w219913 Y R R = ε * w219913 (θ • P) (σ • R) R := by
    rw [w342969 hY w744013 (h.smul _ _), ← v287062.v464683, ← v287062.v464683, w824114]
  rw [hN] at hb
  have ht' : (t : ℝ) = 1 - ε * σ := by rw [← NNReal.coe_one, ← ht]; push_cast; ring
  push_cast at iR w370917 w529005 iY hD hb
  rw [ht'] at iR w370917 w529005 iY
  rw [iR, w370917] at hD
  rw [iR, w529005, iY] at hb
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (p + 1) * ε)
  nlinarith [mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * (p + 1) * ε), hb, hRS]
theorem w841401 {θ σ : ℚ≥0} (hR : R.w775541) (h : v874542 P R) (sat : v795985 P R)
    (hle : Le ((θ : ℝ≥0) • P) R) (hd : w353847 P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  set C : ℝ := (2 + (p + 1) / 2) * ((σ : ℝ≥0) ^ 2 * w087324 R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * w087324 P R +
    (θ : ℝ≥0) ^ 2 * w087324 P P)
  have key : ∀ ε : ℚ≥0, 0 < ε → ε * σ ≤ 1 → 2 * (p - 1) * w219913 ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * w087324 R R - (θ : ℝ≥0) * w087324 P R) + (ε : ℝ≥0) * C := by
    intro ε hε w901946
    obtain ⟨Y, Q, hY, hQ, hPQ, w582426⟩ := sat (ε * θ) (1 - ε * σ)
    rw [NNRat.cast_mul] at hY
    refine w121295 hM hR h hle hd (by exact_mod_cast hε) ?_ hY hQ hPQ w582426
    rw [← NNRat.cast_mul, ← NNRat.cast_add, add_tsub_cancel_of_le w901946, NNRat.cast_one]
  have hp : (1 : ℝ) ≤ p - 1 := by
    linarith [show (2 : ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).two_le]
  have hlim : 2 * (p - 1) * w219913 ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * w087324 R R - (θ : ℝ≥0) * w087324 P R) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max (σ : ℝ) (|C| / δ))
    have w203449 : (σ : ℝ) < n := (le_max_left _ _).trans_lt hn
    have w143865 : (0 : ℝ) < n := (σ.cast_nonneg).trans_lt w203449
    have hk := key (1 / n) (one_div_pos.2 (by exact_mod_cast w143865)) (by
      rw [one_div, inv_mul_le_iff₀ (by exact_mod_cast w143865), mul_one]; exact_mod_cast w203449.le)
    have w177481 : (((1 / n : ℚ≥0) : ℝ≥0) : ℝ) * C ≤ |C| / n := by
      push_cast; rw [one_div_mul_eq_div]; gcongr; exact le_abs_self C
    have h3 : |C| / n < δ := by
      rw [div_lt_iff₀ w143865]; linarith [(div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hn)]
    linarith
  refine w122139 hle (h.smul _ _) (w915175 R.w863753 _) ?_
  rw [w340639, w286814, w286814]
  nlinarith
theorem w741669 (hR : R.w775541) (hP : P.w775541) (h : v874542 P R) (sat : v795985 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (w425588 : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h2 : 2 - p * θ < 1 := by
    rcases le_total ((p : ℝ≥0) * θ) 2 with h' | h'
    · rw [tsub_lt_iff_right h', show (2 : ℝ≥0) = 1 + 1 by norm_num]; exact add_lt_add_right hθ 1
    · rw [tsub_eq_zero_of_le h']; exact zero_lt_one
  obtain ⟨σ, w249129, w873795⟩ := w423240 (max_lt w425588 h2)
  have w965683 : 0 < θ := pos_of_ne_zero fun h0 => by simp [h0] at hθ
  obtain ⟨τ, hτ₁, hτ₂⟩ := w423240 (mul_lt_of_lt_one_left w965683 w873795 : (σ : ℝ≥0) * θ < θ)
  have w956896 : θ ≤ σ := (le_max_left _ _).trans w249129.le
  have hd := (w325817 hM hR hP h hle w956896
    (tsub_le_iff_right.1 ((le_max_right _ _).trans w249129.le))).mono hτ₂.le le_rfl
  have w850144 := w841401 hM hR h sat ((w196144 P hτ₂.le).trans hle (w915175 h _)) hd
  have w732630 : (σ : ℝ≥0) ≠ 0 := (w965683.trans_le w956896).ne'
  refine ⟨(σ : ℝ≥0)⁻¹ * τ, ?_, ?_⟩
  · rwa [gt_iff_lt, lt_inv_mul_iff₀ (pos_iff_ne_zero.2 w732630)]
  · simpa only [v287062.v464683, v942212 w732630] using w850144.smul (σ : ℝ≥0)⁻¹
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem w518213 (h : v874542 P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R :=
  Le.w878232 hle (fun _ _ => P.w863753.smul _ _) (fun _ _ => w915175 h _)
    (fun _ _ => R.w863753)
    ⟨(w903466.v984805.tendsto (θ, P.f 0)).comp (hu.prodMk_nhds tendsto_const_nhds),
      (w903466.v984805.tendsto (θ, P.h 0)).comp (hu.prodMk_nhds tendsto_const_nhds)⟩
    ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem w558514 (hR : R.w775541) (hP : P.w775541) (h : v874542 P R) (sat : v795985 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  rcases le_or_gt 1 θ with h1 | h1
  · exact (by simpa only [v287062.v660773] using w196144 P h1 : Le P (θ • P)).trans hle h
  set S : Set ℝ≥0 := {x | θ ≤ x ∧ x ≤ 1 ∧ Le (x • P) R}
  have hS : IsClosed S := IsSeqClosed.isClosed fun {u x} hu hx =>
    ⟨ge_of_tendsto' hx fun n => (hu n).1, le_of_tendsto' hx fun n => (hu n).2.1,
      w518213 h hx fun n => (hu n).2.2⟩
  have hbdd : BddAbove S := ⟨1, fun x hx => hx.2.1⟩
  obtain ⟨hT₁, hT₂, hT₃⟩ := hS.csSup_mem ⟨θ, le_rfl, h1.le, hle⟩ hbdd
  rcases hT₂.lt_or_eq with hT | hT
  · obtain ⟨θ', w425588, hle'⟩ := w741669 hM hR hP h sat (hθ.trans_le (by gcongr)) hT hT₃
    exact absurd (le_csSup hbdd ⟨le_min (hT₁.trans w425588.le) h1.le, min_le_right _ _,
      (w196144 P (min_le_left _ _)).trans hle' (w915175 h _)⟩) (lt_min w425588 hT).not_ge
  · simpa only [hT, v287062.v660773] using hT₃

end w357961.w080701.w564828
