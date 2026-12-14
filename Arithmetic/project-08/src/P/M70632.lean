module
public import P.M64584

@[expose] public section

namespace w387988.w875162.w683573

open Real

namespace w333632

private lemma w556791 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private lemma w929254 (l : ℝ) (T : ℕ) : Odd (w320787 l T) := by
  unfold w320787
  exact odd_two_mul_add_one _

private lemma w693174 (Λ : PeriodPair) (p T a : ℕ) (l : ℝ) (hp : 0 < p) (ha : a ≤ T)
    (hω : ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100)) :
    (p : ℝ) * (a + 1) * w094463 p T l ≤ Real.exp (-l ^ 2) * ‖Λ.ω₁‖ := by
  have hw : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (w556791 Λ)
  have w718960 : (0 : ℝ) < p := by exact_mod_cast hp
  have hE : 0 < Real.exp (l / 100) := Real.exp_pos _
  have hr : 0 < Real.exp (-l ^ 2) := Real.exp_pos _
  have w404379 : (a : ℝ) + 1 ≤ T + 1 := by gcongr
  have hT : (0 : ℝ) < T + 1 := by positivity
  have hinv : 1 ≤ ‖Λ.ω₁‖ * Real.exp (l / 100) := by
    rw [inv_le_iff_one_le_mul₀ hw] at hω
    rwa [mul_comm] at hω
  unfold w094463
  rw [show (p : ℝ) * (a + 1) * (Real.exp (-l ^ 2) / (p * (T + 1) * Real.exp (l / 100))) =
      Real.exp (-l ^ 2) * ((a + 1) / (T + 1)) / Real.exp (l / 100) by
    field_simp]
  rw [div_le_iff₀ hE]
  have hq : ((a : ℝ) + 1) / (T + 1) ≤ 1 := by rw [div_le_one hT]; exact w404379
  calc Real.exp (-l ^ 2) * ((a + 1) / (T + 1)) ≤ Real.exp (-l ^ 2) * 1 := by gcongr
    _ ≤ Real.exp (-l ^ 2) * (‖Λ.ω₁‖ * Real.exp (l / 100)) := by gcongr
    _ = Real.exp (-l ^ 2) * ‖Λ.ω₁‖ * Real.exp (l / 100) := by ring

end w333632

open w333632 in
theorem w191474 : w333632 := by
  intro w255928 w692181 w993545 w573414 w821411 p _ Λ N T l S S' G G' c hp3 hodd hl w418967 hω w618899 hT w337249 hN hG hG' hc hcb w605118 a ha k hk
  have hw : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (w556791 Λ)
  obtain ⟨hrn, w573582, w615373⟩ := w821411 p N T l ‖Λ.ω₁‖ hp3 hl hw hω w618899 hT w337249 hN
  have w239942 : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hY : (1 : ℝ) ≤ l ^ 7 := one_le_pow₀ w239942
  have w857782 : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ w239942) hT
    exact_mod_cast this
  have w570158 : 1 / (8 * l) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have w807921 : Real.exp (-l ^ 2) ≤ 1 / 4 := w573582.trans w570158
  have w367731 : Real.exp (-l ^ 2) ≤ 1 / 2 := w807921.trans (by norm_num)
  have hn₁ : 1 ≤ w320787 l T := by unfold w320787; omega
  have hbounds := w692181 p Λ l (l ^ 7) (N * 2 ^ T * Real.exp l) S S' G G' c (by positivity) hG hG' hc hcb
  obtain ⟨hA1, hA2, w982678⟩ := hbounds
  have w855606 := w255928 (w257886 G G' c) (l ^ 7) (w547258 p N T l ‖Λ.ω₁‖)
    (Real.exp (-(3 * l ^ 2 * T))) (Real.exp (-l ^ 2)) (w320787 l T) (2 * T)
    (w929254 l T) hY (by omega) (Real.exp_pos _) w367731 hA1 hA2
    (fun t s ht hs => ⟨(w982678 t s ht hs).1, by
      refine (w982678 t s ht hs).2.trans ?_
      unfold w547258; linarith⟩)
    (fun i hi j hj => by simpa using w605118 i hi j hj)
  have hσ : (0 : ℝ) < (8 * l) ^ (-(12 * l * l ^ 7)) := Real.rpow_pos_of_pos (by linarith) _
  have hR : 0 < w094463 p T l := by unfold w094463; positivity
  have w560890 := w573414 p Λ c S S' (w257886 G G' c) a k (w320787 l T) (Real.exp (-l ^ 2))
    (w094463 p T l) (w778386 p N T l ‖Λ.ω₁‖) ((8 * l) ^ (-(12 * l * l ^ 7)))
    hodd w418967 hn₁ hR hσ hrn w807921 (w693174 Λ p T a l (by omega) ha hω)
    (fun t ht => ⟨hG.2.1 t (ht.trans w573582), hG'.2.1 t (ht.trans w573582)⟩)
    (fun t s ht hs => by simpa [w778386] using w855606 t s ht hs)
    (fun t s ht w082701 => w993545 p Λ l (l ^ 7) S S' G G' c t s hodd w418967 (by positivity) hG hG' ht w082701)
  exact w560890.trans_lt (w615373 k hk)

end w387988.w875162.w683573
