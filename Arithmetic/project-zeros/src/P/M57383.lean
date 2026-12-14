module

public import P.M48366
public import P.M08298
public import P.M17583
public import P.M83637

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w348364

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem w365595 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] {a₁ a₂ : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q₁ a₁)
    (J' : w.w514595 sc q₂ a₂) (ha : ∀ m μ, a₁ m μ ≤ a₂ m μ) {X : w131897 → ZMod q₁} {Y' : w131897 → ZMod q₂}
    (hXY : w369767 (v908891 X Y')) {τ₀ : ℝ} (w242663 : τ₀ ≤ 1 / 8) (hq : (q₂ : ℝ) ≤ τ₀ * q₁) :
    dist (J.Y (v156606 X (w136914 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤
      24 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
  obtain ⟨hX, hY, w001648⟩ := w250976.1 hXY
  have hX' : w369767 (v156606 X (w136914 Y')) :=
    (Indep.w381272 hX w001648 fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q₁)).1
  have hτ : 0 < sc.τ := sc.w282656
  have w190203 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have w363424 : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  have hT : 100 ≤ sc.T := sc.w487912
  have he : 0 < sc.e := sc.w126749
  have he1 : sc.e ≤ 1 / 100 := sc.w424259
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ 1 / 100 := (div_le_self he.le (by linarith)).trans he1
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.w840497
      _ ≤ (sc.e / sc.T) ^ 1 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by simpa using h1
  have w647906 : 0 ≤ τ₀ := by
    by_contra hn
    push_neg at hn
    nlinarith only [hn, w190203, w363424, hq]
  have w029106 : 0 ≤ w176568 (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have w892596 : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.A.w420401 P (J.Y (v156606 X (w136914 Y'))) ⊞₂ w.A.w420401 P (J'.Y Y'))
        (w.A.w420401 P (J.Y X) ⊞₂ w.A.w420401 P (J'.Y Y')) ≤ 4 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.w953472 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.w953472 sc.e _ := J.names X hX
    have n₃ : sc.ω.w953472 sc.e _ := J'.names Y' hY
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.w174030 (one_div_le_one_div_of_le (by norm_num) sc.w487912)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
    obtain ⟨E, w614549, w004449, hE, w676859, hsum⟩ := w256455 hXY ((P : ℕ) ^ sc.n)
    obtain ⟨w904687, w532379, w952469⟩ := w250976.1 w004449
    obtain ⟨E'', w005286⟩ := w104564 (m := ((P : ℕ) ^ sc.n)) hX'
    have w125084 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q₁ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w190203]; push_cast; linarith only [w773064, J.hat]
    have w091341 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q₂ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w363424]; push_cast; linarith only [w773064, J'.hat]
    have w985840 : (q₂ : ℝ) / q₁ ≤ τ₀ := by rw [div_le_iff₀ w190203]; linarith
    have w240064 : w369767 (fun ω => E ω + w614549 ω) := (Indep.w381272 w532379 w952469.symm fun c => Equiv.addLeft c).1
    have d₁ := h₁ E'' ⟨w005286.1, by linarith [w005286.2]⟩
    have d₂ := h₂ E ⟨w904687, by linarith⟩
    have d₃ := h₃ w614549 ⟨w532379, by linarith⟩
    have hcone : w.v439092 P sc.n a₁ (fun ω => E ω + w614549 ω) ⊞₂ w.v439092 P sc.n a₂ w614549 =
        w.v439092 P sc.n a₁ E ⊞₂ w.v439092 P sc.n a₂ w614549 := by
      simp only [w178017.v439092, dif_pos h7]
      rw [← (w.core P).w046540, ← (w.core P).w046540]
      congr 1
      have := w883580.Cone.w356145 (w.sys P h7) J.w321324 J'.w321324 0 (fun m μ _ => by simpa using ha m μ) 1 1 w004449
      simpa using this
    have hp : v780494 (fun ω => E'' ω - (E ω + w614549 ω) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have : v780494 (fun ω => E'' ω - (E ω + w614549 ω) ≠ 0) ≤
          v780494 (fun ω => E'' ω ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 (v156606 X (w136914 Y'))) ω) +
            v780494 (fun ω => E ω + w614549 ω ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 (v156606 X (w136914 Y'))) ω) :=
        v724198.w268309 (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [w005286.2]
    have w496657 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have w011886 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) w768970
      have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.w746105, mul_le_mul_of_nonneg_left w011886 w143865]
    have w132612 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + w614549 ω)) ≤
        Real.binEntropy (v780494 fun ω => E'' ω - (E ω + w614549 ω) ≠ 0) +
          (v780494 fun ω => E'' ω - (E ω + w614549 ω) ≠ 0) * Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      w304879 (v724198.w863886 w005286.1.1 w240064.1 (fun a b => a - b)) 0
    have hp0 := v724198.w814336 (fun ω => E'' ω - (E ω + w614549 ω) ≠ 0)
    have w427748 : Real.binEntropy (v780494 fun ω => E'' ω - (E ω + w614549 ω) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp w496657 w132612 (by linarith)
    have w245098 : dist (w.v439092 P sc.n a₁ E'') (w.v439092 P sc.n a₁ (fun ω => E ω + w614549 ω)) ≤
        4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [w178017.v439092, dif_pos h7]
      rw [(w.core P).w188693.dist_eq]
      refine le_trans (w883580.Cone.w575372 (w.sys P h7) J.w321324 (ϱ := 1) (fun μ _ => J.le_one 0 μ) w005286.1 w240064) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    calc dist (w.A.w420401 P (J.Y (v156606 X (w136914 Y'))) ⊞₂ w.A.w420401 P (J'.Y Y'))
          (w.A.w420401 P (J.Y X) ⊞₂ w.A.w420401 P (J'.Y Y'))
        ≤ dist (w.A.w420401 P (J.Y (v156606 X (w136914 Y'))) ⊞₂ w.A.w420401 P (J'.Y Y'))
            (w.v439092 P sc.n a₁ E'' ⊞₂ w.v439092 P sc.n a₂ w614549) +
          dist (w.v439092 P sc.n a₁ E'' ⊞₂ w.v439092 P sc.n a₂ w614549)
            (w.v439092 P sc.n a₁ (fun ω => E ω + w614549 ω) ⊞₂ w.v439092 P sc.n a₂ w614549) +
          dist (w.v439092 P sc.n a₁ (fun ω => E ω + w614549 ω) ⊞₂ w.v439092 P sc.n a₂ w614549)
            (w.A.w420401 P (J.Y X) ⊞₂ w.A.w420401 P (J'.Y Y')) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + sc.e) + (4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + sc.e) := by
          refine add_le_add (add_le_add (le_trans (w933315 _ _ _ _) (add_le_add d₁ d₃))
            (le_trans (w933315 _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add w245098 le_rfl
          · rw [hcone]
            refine le_trans (w933315 _ _ _ _) ?_
            rw [dist_comm (w.v439092 P sc.n a₁ E), dist_comm (w.v439092 P sc.n a₂ w614549)]
            exact add_le_add d₂ d₃
      _ = 4 * sc.e + 4 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.w487912 sc.w935568
  have w689903 : sc.e ≤ 1 := by linarith
  have w415612 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [w689903, hG, he]
  have key := w.w560566 sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) w892596
  linarith

theorem w026140 {T e τ : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he1 : e ≤ 1 / T) (w551961 : 0 ≤ τ)
    (hτ : τ ≤ (e / T) ^ 4) : 24 * e + 4 * w176568 (2 * ((T ^ 4)⁻¹ / 2) + 2 * τ) T ≤ 100 / T := by
  have w404670 : 0 < T := by linarith
  have hu0 : 0 < T⁻¹ := inv_pos.2 w404670
  have w070823 : T⁻¹ * T = 1 := inv_mul_cancel₀ w404670.ne'
  have hu1 : T⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have he : e ≤ T⁻¹ := by rw [inv_eq_one_div]; exact he1
  have h4 : (T ^ 4)⁻¹ = T⁻¹ ^ 4 := by rw [inv_pow]
  have w251178 : e / T = e * T⁻¹ := div_eq_mul_inv e T
  rw [w251178] at hτ
  rw [h4, div_eq_mul_inv 100 T]
  have hτ' : τ ≤ T⁻¹ ^ 8 :=
    calc τ ≤ (e * T⁻¹) ^ 4 := hτ
      _ ≤ (T⁻¹ * T⁻¹) ^ 4 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he hu0.le) 4
      _ = T⁻¹ ^ 8 := by ring
  have w265392 : T⁻¹ ^ 4 ≤ 1 / 100 := by
    have : T⁻¹ ^ 4 ≤ T⁻¹ := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have hu2 : 2 * T⁻¹ ^ 2 ≤ 1 := by
    have : T⁻¹ ^ 2 ≤ T⁻¹ := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have w626904 : T⁻¹ ^ 8 = T⁻¹ ^ 4 * T⁻¹ ^ 4 := by ring
  have w558590 : 0 ≤ T⁻¹ ^ 4 := by positivity
  have hx0 : 0 ≤ 2 * (T⁻¹ ^ 4 / 2) + 2 * τ := by positivity
  have hx1 : 2 * (T⁻¹ ^ 4 / 2) + 2 * τ ≤ 2 * T⁻¹ ^ 4 := by nlinarith only [hτ', w626904, w265392, w558590]
  have hx12 : 2 * (T⁻¹ ^ 4 / 2) + 2 * τ ≤ 1 / 2 := by nlinarith only [hx1, w265392]
  have w254762 : (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ≤ √(2 * (T⁻¹ ^ 4 / 2) + 2 * τ) := by
    refine (Real.le_sqrt (by positivity) hx0).2 ?_
    have w205996 : (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2 ≤ 1 := by
      calc (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2 ≤ 2 * T⁻¹ ^ 4 * T ^ 2 :=
            mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = 2 * T⁻¹ ^ 2 * (T⁻¹ * T) ^ 2 := by ring
        _ ≤ 1 := by rw [w070823, one_pow, mul_one]; exact hu2
    calc ((2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T) ^ 2
        = (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * ((2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2) := by ring
      _ ≤ (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * 1 := mul_le_mul_of_nonneg_left w205996 hx0
      _ = 2 * (T⁻¹ ^ 4 / 2) + 2 * τ := mul_one _
  have hf := w101608 hx0 hu0.le hx12 hx1 w254762
  linarith

theorem w784712 (w535100 : ∀ m μ, a m μ ≤ g m μ) (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q')
    (hT : w841544 sc) (w488843 : w.w514595 sc Q' a) (w716763 : w.w514595 sc Q g) {W : w131897 → ZMod Q'}
    {B : w131897 → ZMod Q} {X : w131897 → ZMod q} (w282279 : w369767 fun o => (W o, (B o, X o))) :
    dist (w488843.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) ⊞₂ w716763.Y B)
      (w488843.Y (fun o => W o + ((X o).val : ZMod Q')) ⊞₂ w716763.Y B) ≤ 100 / sc.T := by
  have w857782 : 100 ≤ sc.T := sc.w487912
  have hp : w369767 (v908891 W (v908891 B X)) := w282279
  obtain ⟨hW, hBX, w603770⟩ := w250976.1 hp
  have hs := Indep.w381272 hW w603770 fun r : ZMod Q × ZMod q => Equiv.addRight ((r.2.val : ZMod Q'))
  have hA : w369767 fun o => W o + ((X o).val : ZMod Q') := hs.1
  have w908940 : Indep (fun o => W o + ((X o).val : ZMod Q')) B :=
    v724198.w667195 (Y := B) hs.2 (fun ω ω' h => congrArg Prod.fst h)
  have hAB : w369767 (v908891 (fun o => W o + ((X o).val : ZMod Q')) B) :=
    w250976.2 ⟨hA, (w250976.1 hBX).1, w908940⟩
  have w216720 : 0 < sc.T ^ 4 := by positivity
  have w242663 : (sc.T ^ 4)⁻¹ / 2 ≤ 1 / 8 := by
    have w144431 : 4 ≤ sc.T ^ 4 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num) : sc.T ≤ sc.T ^ 4)
    have : (sc.T ^ 4)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) w144431
    linarith
  have hq : (Q : ℝ) ≤ (sc.T ^ 4)⁻¹ / 2 * Q' := by
    have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have w240912 : sc.T ≤ sc.T ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have w754179 : (sc.T ^ 4)⁻¹ / 2 * ((Q : ℝ) * sc.T ^ 10) = Q * sc.T ^ 6 / 2 := by
      field_simp
    calc (Q : ℝ) ≤ Q * sc.T ^ 6 / 2 := by nlinarith only [w307765, w240912, w857782]
      _ = (sc.T ^ 4)⁻¹ / 2 * ((Q : ℝ) * sc.T ^ 10) := w754179.symm
      _ ≤ (sc.T ^ 4)⁻¹ / 2 * Q' := mul_le_mul_of_nonneg_left hQ' (by positivity)
  have key := w365595 w488843 w716763 w535100 hAB w242663 hq
  have w800729 : v156606 (fun o => W o + ((X o).val : ZMod Q')) (w136914 B) =
      fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') := by
    funext o
    simp only [v156606, w136914, Int.cast_natCast]
  rw [w800729] at key
  exact key.trans (w026140 w857782 sc.w126749.le sc.w174030 sc.w282656.le sc.w840497)

end w920300.w648824.w348364
