module

public import P.M76138
public import P.M87237
public import P.M34564
public import P.M80372

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain Module

lemma w441139 {n y : ℝ} (hn : 0 < n) {x : EReal}
    (h : (n : EReal) * x ≤ ((n * y : ℝ) : EReal)) : x ≤ (y : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | coe a =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.2 (le_of_mul_le_mul_left h hn)
  | top =>
    rw [EReal.coe_mul_top_of_pos hn] at h
    exact absurd h (not_le.2 (EReal.coe_lt_top _))

theorem w552909 (h : w385240)
    (hT : w821834) : w426641 :=
  h hT

theorem w501387 (hA : w258655) (hB : w049109) :
    w084797 := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' hc hf
  exact (hB K L (fun w => m.w229363 w) (fun w' => m'.w229363 w')
    fun w w' h => hA g K L E E' φ hφ hE m m' hm hm' hc hf w w' h).le

theorem w042276 (h : w992582) (h₁ : w008021)
    (h₂ : w082032) (h₃ : w084797) : w356554 :=
  h h₁ h₂ h₃

theorem w666259 (hθ : w792947) (h₁ : w838644)
    (h₂ : w982792) (h₃ : w356554)
    (h₄ : w426641) (h₅ : w161109)
    (h₆ : w287970) : w091763 := by
  intro g ε hε d
  obtain ⟨M₀, w140021, w425588⟩ := hθ g ε hε
  have hM : 0 < 8 * M₀ := by positivity
  obtain ⟨D, hD, w291879⟩ := h₁ (8 * M₀) hM (dvd_mul_right 8 M₀) g d
  obtain ⟨w688233, w742565⟩ := h₄ D d
  choose w089798 w418097 using fun d' => w425588 (8 * M₀) hM (dvd_mul_left M₀ 8) d'
  refine ⟨(g + ε) * |w688233| + ∑ d' ∈ Finset.range (D * d + 1), |w089798 d'|, ?_⟩
  intro K _ A hd hg w920755 S hS m hm
  obtain ⟨σ, Ω, w976298, w796801⟩ := w920755
  subst hg
  obtain ⟨L, _, _, _, j, i, y, w900837, w795580, hi, hy, hζ, w537724, hunr⟩ := w291879 K A σ Ω S hd rfl w976298 w796801 hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω w976298 w796801 L j i y hi hy w537724
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.v777681 (w508860 hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, w349350⟩ := id w796801
  have w799057 := h₆ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω U t u N w976298 w349350 L j i y hi hy w537724
  have hL := w418097 (finrank ℚ L) Ω w976298 L i y rfl hy hζ w799057 F ρ hρ m' hm'
  have hdisc := w742565 K L hd w795580 S hunr
  have w718289 : finrank ℚ L ≤ D * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d w795580
  have w966376 : |w089798 (finrank ℚ L)| ≤ ∑ d' ∈ Finset.range (D * d + 1), |w089798 d'| :=
    Finset.single_le_sum (f := fun d' => |w089798 d'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le w718289))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set T := ∑ d' ∈ Finset.range (D * d + 1), |w089798 d'|
  set n : ℝ := (finrank K L : ℝ) with w910356
  set B : ℝ := (A.dim : ℝ) + ε
  have hB : 0 ≤ B := by positivity
  have w259668 : B * w688233 ≤ B * |w688233| := mul_le_mul_of_nonneg_left (le_abs_self w688233) hB
  have w534937 : w089798 (finrank ℚ L) ≤ T := (le_abs_self _).trans w966376
  have w220781 : 0 ≤ B * |w688233| + T := add_nonneg (mul_nonneg hB (abs_nonneg _))
    ((abs_nonneg _).trans w966376)
  have w688553 : B * Real.log |(discr L : ℝ)| + w089798 (finrank ℚ L) ≤ n * (B * X + (B * |w688233| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (n * X + w688233) := mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (n : EReal) * m.w309385 ≤ ((n * (B * X + (B * |w688233| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 w688553))
  exact w441139 (by linarith) key

theorem w908639 (hD : w605719)
    (hE : w945617) (hU : w149495)
    (w513829 : w564956) : w914164 := by
  intro F _ A σ U t u N M hM hu hN
  exact ⟨hE hD F A σ U t u N M hM hu hN, hU F A σ U t u N M hM hu hN, w513829 F A σ U t u N M hM hu hN⟩

theorem w038547 (hD : w605719) (hL : w581263)
    (w720330 : w816738) (w887421 : w024819)
    (w129952 : w768276) (hqa : w839394)
    (hqb : w520125) (hLP : w575618) (w831488 : w283235)
    (w569935 : w357762) (w147088 : w188913)
    (w092668 : w070056) (hKC : w116481)
    (w458523 : w258825)
    (w373114 : w974410) (w206775 : w040171)
    (hqc : w017135) (hq : w446261)
    (w309034 : w142401) (w640035 : w708853)
    (w913203 : w005942) (hr : w240078)
    (hc : w766089) : w799726 :=
  have hPQ := hq (hqa (w887421 w720330) w129952) hqb (hqc hLP w831488 (w206775 w569935 w147088 (w373114 w092668 (w458523 hKC))))
  have w089491 := hr hD (w913203 hD (w309034 hD) w640035)
  hc hL hPQ w089491

theorem w479075 (hθ : w792947) (h₁ : w838644)
    (hb : w548258) (hgen : w799726) (hD : w605719)
    (hT : w821834)
    (hL : w581263) (hP : w101391) (hN : w122312)
    (hH : w539907)
    (hE : w945617) (hU' : w018754)
    (hCD : w984126) (w351038 : w192387) (w582206 : w089026)
    (w158879 : w505477) (w886503 : w882711)
    (w159584 : w807443) (w500492 : w676871)
    (w012328 : w188561) (w513829 : w301838)
    (hd : w207085)
    (hm : w008021) (he : w082032) (hA : w258655)
    (hB : w049109) (hO : w992582) (hU : w385240)
    (h₅ : w161109) (w627847 : w435550) : w091763 :=
  have w030833 := w500492 hCD (w582206 hCD w351038) (w159584 w158879 w886503)
  have w573381 := w908639 hD hE (hU' hD) (w513829 (w012328 w030833))
  w666259 hθ h₁ (hd hL hP hN w573381 hb hgen h₅)
    (w042276 hO hm he (w501387 hA hB))
    (w552909 hU hT) h₅ (w627847 hL hH w573381 hb h₅)

end w439130.w611278
