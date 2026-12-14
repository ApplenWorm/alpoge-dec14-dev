module

public import P.M54965

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace w357961.w080701.w564828
open w903466 v767560 w904492 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {G P Q R Y : v287062 a}

theorem w423240 {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h₀ : 0 ≤ r := by exact_mod_cast x.2.trans h₁.le
  lift r to ℚ≥0 using h₀
  exact ⟨r, by exact_mod_cast h₁, by exact_mod_cast h₂⟩

def w353847 (P R : v287062 a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : v287062 a) (c : ℝ≥0), Le G (c • R) → v874542 P G → θ * w087324 P G ≤ σ * w087324 R G

theorem w353847.mono {θ σ θ' σ' : ℝ≥0} (h : w353847 P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') : w353847 P R θ' σ' :=
  fun G c hG hP => calc
    (θ' : ℝ) * w087324 P G ≤ θ * w087324 P G := mul_le_mul_of_nonneg_right hθ hP.w190131
    _ ≤ σ * w087324 R G := h G c hG hP
    _ ≤ σ' * w087324 R G := mul_le_mul_of_nonneg_right hσ (w628922 hG).symm.w190131

def v795985 (P R : v287062 a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : v287062 a, w499469 ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ w970258 Y Q ∧ v874542 P Q ∧ v874542 R Q

variable [IsAlgClosed K] (hM : M.v296260 = 1)
include hM

theorem w325817 (hR : R.w775541) (hP : P.w775541) (h : v874542 P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : w353847 P R θ σ := fun G c hG hPG => by
  have w889387 := (w628922 hG).symm
  have hr := w889387.w190131
  have w123988 := w363886 hM hR hP h hG
  have w631905 := w302790 (h.smul (θ * 2) 2) (R.w863753.smul 2 (θ * ((p : ℝ≥0) + 1)))
    (h.smul (θ * 2) (θ * ((p : ℝ≥0) + 1))) G
  rw [w163383 w889387, ← v287062.v464683, ← v287062.v464683, w824114, v287062.v464683, mul_comm θ 2,
    ← v287062.v464683, w824114, w340639 (θ • P), w695699 hle (w915175 hPG _) w889387,
    w286814] at w631905
  push_cast at w631905
  have habs : |(2 : ℝ) - θ * (p + 1)| ≤ 2 * σ - 2 + θ * (p - 1) := by
    have h₁' : (θ : ℝ) ≤ σ := h₁
    have h₂' : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  have h₃ := mul_le_mul_of_nonneg_right habs hr
  have h₄ := mul_le_mul_of_nonneg_left w123988 θ.2
  change (θ : ℝ) * _ ≤ (θ : ℝ) * _ at h₄
  linarith

theorem w736029 {ε θ σ t : ℝ≥0} (h : v874542 P R) (hle : Le (θ • P) R) (hd : w353847 P R θ σ)
    (hY : w499469 ((ε * θ) • P) (t • R) Y) (hQ : w970258 Y Q) (hPQ : v874542 P Q) (w582426 : v874542 R Q) :
    θ * (w087324 Q P - w087324 Y P) ≤ σ * (w087324 Q R - w087324 Y R) := by
  have w498202 : v874542 Y P := hY.v670676 (w915175 P.w863753 _) (w915175 h.symm _)
  have w297935 : v874542 Y R := hY.v670676 (w915175 h _) (w915175 R.w863753 _)
  obtain ⟨⟨G, hG⟩, w941570⟩ := hQ.le hM
  have w282145 : v874542 G P := hG.w748853 w498202 hPQ.symm
  have w967377 : v874542 G R := hG.w748853 w297935 w582426.symm
  have h₁ : Le Y ((ε + t) • R) := v637389 hY (w066093 R ε t) (by simpa only [v287062.v464683] using hle.smul ε)
  have h₂ : Le G ((p : ℝ≥0) • Y) := (w133998 hG.symm).trans w941570 (w017564 hG.1.symm _)
  have h₃ : Le G (((p : ℝ≥0) * (ε + t)) • R) :=
    h₂.trans (by simpa only [v287062.v464683] using h₁.smul p) (w017564 w967377 _)
  have h₄ := hd G _ h₃ w282145.symm
  rw [hG.w087324 w498202 w282145, hG.w087324 w297935 w967377, w902473 G, w902473 G]
  simpa only [add_sub_cancel_left] using h₄

theorem w121295 {ε θ σ t : ℝ≥0} (hR : R.w775541) (h : v874542 P R) (hle : Le (θ • P) R) (hd : w353847 P R θ σ)
    (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : w499469 ((ε * θ) • P) (t • R) Y) (hQ : w970258 Y Q) (hPQ : v874542 P Q)
    (w582426 : v874542 R Q) : 2 * (p - 1) * w219913 (θ • P) (σ • R) R ≤ (p - 1) * (σ * w087324 R R - θ * w087324 P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * w087324 R R - 2 * σ * θ * w087324 P R + θ ^ 2 * w087324 P P)) := by
  have w498202 : v874542 Y P := hY.v670676 (w915175 P.w863753 _) (w915175 h.symm _)
  have w297935 : v874542 Y R := hY.v670676 (w915175 h _) (w915175 R.w863753 _)
  have ht' : (t : ℝ) = 1 - ε * σ := by
    have : (ε : ℝ) * σ + t = 1 := by exact_mod_cast ht
    linarith
  have e : ∀ Z, v874542 P Z → v874542 R Z → w087324 Y Z = ε * θ * w087324 P Z + (1 - ε * σ) * w087324 R Z := fun Z hP hR => by
    rw [hY.w087324 (w915175 hP _) (w915175 hR _), w286814, w286814, ht', NNReal.coe_mul]
  have hN : w219913 Y R R = ε * w219913 (θ • P) (σ • R) R := by
    have hsum := w066093 R (ε * σ) t
    rw [ht, v287062.v660773] at hsum
    rw [w342969 hY hsum (h.smul _ _), ← v287062.v464683, ← v287062.v464683, w824114]
  have h₁ := w736029 hM h hle hd hY hQ hPQ w582426
  have h₂ := w373116 hR w297935
  have h₃ : R.S ^ 2 ≤ w938749 R Q ^ 2 := pow_le_pow_left₀ (w603083 _) (w702726 hM R hQ.w368210) 2
  rw [hQ.eq, w621962 hQ.compat, mul_pow, w387022 w297935, hN, ← w946482] at h₂
  rw [w621962 w582426, ← w946482] at h₃
  rw [e Y w498202.symm w297935.symm, w902473 P Y, w902473 R Y, e Q hPQ w582426] at h₂
  rw [w902473 Q, w902473 Q] at h₁
  rw [e P P.w863753 h.symm, e R h R.w863753, w902473 R P] at h₁ h₂
  have hk : (0 : ℝ) < (p + 1) * ε := by positivity
  refine le_of_mul_le_mul_left ?_ hk
  have h₄ := mul_le_mul_of_nonneg_left h₁ hk.le
  linarith

theorem w841401 {θ σ : ℚ≥0} (hR : R.w775541) (h : v874542 P R) (sat : v795985 P R) (hle : Le ((θ : ℝ≥0) • P) R)
    (hd : w353847 P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  refine w122139 hle (h.smul _ _) (w915175 R.w863753 _) ?_
  have hp : (0 : ℝ) < p - 1 := by linarith [w513454 (p := p)]
  rw [w340639, w286814, w286814, le_div_iff₀ two_pos]
  refine le_of_mul_le_mul_left ?_ hp
  set D : ℝ := (2 + (p + 1) / 2) * (((σ : ℝ≥0) : ℝ) ^ 2 * w087324 R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * w087324 P R +
    ((θ : ℝ≥0) : ℝ) ^ 2 * w087324 P P) with hD
  have hlim : Tendsto (fun n : ℕ => (p - 1) * ((σ : ℝ≥0) * w087324 R R - (θ : ℝ≥0) * w087324 P R) + 1 / ((n : ℝ) + 1) * D)
      atTop (𝓝 ((p - 1) * ((σ : ℝ≥0) * w087324 R R - (θ : ℝ≥0) * w087324 P R))) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const D).const_add _
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈σ⌉₊] with n hn
  have hε : 1 / ((n : ℚ≥0) + 1) * σ ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (Nat.ceil_le.1 hn).trans le_self_add
  obtain ⟨Y, Q, hY, hQ, hPQ, w582426⟩ := sat (1 / ((n : ℚ≥0) + 1) * θ) (1 - 1 / ((n : ℚ≥0) + 1) * σ)
  rw [NNRat.cast_mul] at hY
  have h₁ := w121295 hM hR h hle hd (by positivity) (by exact_mod_cast add_tsub_cancel_of_le hε) hY hQ hPQ w582426
  rw [← hD] at h₁
  have h₂ : (((1 / ((n : ℚ≥0) + 1) : ℚ≥0) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by simp
  rw [h₂] at h₁
  linarith

theorem w741669 (hR : R.w775541) (hP : P.w775541) (h : v874542 P R) (sat : v795985 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (w425588 : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have h2 : 2 - p * θ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub_def, max_lt_iff]
    have : (1 : ℝ) < p * θ := by exact_mod_cast hθ
    exact ⟨by push_cast; linarith, by simp⟩
  obtain ⟨σ, hσ, hσ'⟩ := w423240 (max_lt w425588 h2)
  rw [max_lt_iff] at hσ
  have w732630 : (σ : ℝ≥0) ≠ 0 := (pos_of_gt hσ.1).ne'
  obtain ⟨τ, hτ, hτ'⟩ := w423240 (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hσ')
  have hd : w353847 P R τ σ :=
    (w325817 hM hR hP h hle hσ.1.le (tsub_le_iff_right.1 hσ.2.le)).mono hτ'.le le_rfl
  have h₁ := (w841401 hM hR h sat ((w196144 P hτ'.le).trans hle (w915175 h _)) hd).smul (σ : ℝ≥0)⁻¹
  rw [v942212 w732630, v287062.v464683] at h₁
  exact ⟨_, (lt_inv_mul_iff₀ (pos_iff_ne_zero.2 w732630)).2 hτ, h₁⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem w518213 (h : v874542 P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R := by
  have hc : ∀ z : M.F, Tendsto (fun n => u n • z) atTop (𝓝 (θ • z)) := fun z =>
    (w903466.v984805.tendsto (θ, z)).comp (hu.prodMk_nhds tendsto_const_nhds)
  exact Le.w878232 (Y := fun _ => R) hle (fun _ _ => P.w863753.smul _ _) (fun _ _ => w915175 h _)
    (fun _ _ => R.w863753) ⟨hc _, hc _⟩ ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem w558514 (hR : R.w775541) (hP : P.w775541) (h : v874542 P R) (sat : v795985 P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  have down : ∀ {s t : ℝ≥0}, s ≤ t → Le (t • P) R → Le (s • P) R := fun hst ht =>
    (w196144 P hst).trans ht (w915175 h _)
  set A : Set ℝ≥0 := {t | t ≤ 1 ∧ Le (t • P) R}
  have w700477 : BddAbove A := ⟨1, fun t ht => ht.1⟩
  have hmem : ∀ {t : ℝ≥0}, Le (t • P) R → min t 1 ∈ A := fun ht => ⟨min_le_right _ _, down (min_le_left _ _) ht⟩
  obtain ⟨u, -, hu, w598513⟩ := exists_seq_tendsto_sSup ⟨_, hmem hle⟩ w700477
  have hsup : Le (sSup A • P) R := w518213 h hu fun n => (w598513 n).2
  by_cases h1 : 1 ≤ sSup A
  · simpa only [v287062.v660773] using down h1 hsup
  rw [not_le] at h1
  have w211035 : θ ≤ sSup A := (min_le_iff.1 (le_csSup w700477 (hmem hle))).resolve_right h1.not_ge
  obtain ⟨θ', w425588, hle'⟩ := w741669 hM hR hP h sat (hθ.trans_le (by gcongr)) h1 hsup
  exact absurd (le_csSup w700477 (hmem hle')) (lt_min w425588 h1).not_ge

end w357961.w080701.w564828
