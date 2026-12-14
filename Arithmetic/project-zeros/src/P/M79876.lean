module
public import P.M05108
public import P.M52190
public import P.M37135
public import P.M70872
public import P.M47195
public import P.M23836
public import P.M89056
public import P.M99139
public import P.M28500

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w020674 (h : w222413) : w202927 := by
  obtain ⟨w333408, hW⟩ := h
  refine ⟨w176961.w986759 w333408, ?_⟩
  intro w T hT n j lam lo hi Y Y₀ ω q _ w517172 hjn w605702 hlo hlh hhi hwi w125360 w146394 hΛ w166180 w679150
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (100 * T ^ 2) ^ (w333408 + 1) := ⟨_, rfl⟩
  have w713276 : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 := ω.w654244
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := w713276
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have hc0 : w176961.w986759 w333408 ≠ 0 := by have := w176961.w505143 w333408; omega
  have w438896 : T ≤ lam := (le_self_pow₀ w857782 hc0).trans w605702
  have w585435 : (1 : ℝ) ≤ lam := by linarith
  have w803139 : lam ≤ lam ^ w176961.w986759 w333408 := le_self_pow₀ w585435 hc0
  have w799539 : (1 : ℝ) ≤ lam ^ w176961.w986759 w333408 := one_le_pow₀ w585435
  have w963949 := (hwi P₀ hP₀).1
  have w667156 := (hwi P₀ hP₀).2
  have w853981 : 0 < Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.w899016 P₀ hP₀
    linarith
  have w531065 : Y ≤ Real.exp T := by
    rw [← Real.exp_log w853981]; exact Real.exp_le_exp.2 w146394
  have hD : w176961.v999155 w333408 T lam lo hi S := ⟨hT, w605702, hlo, hlh, hhi, by linarith, hS⟩
  have w480655 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w142431 : Real.log q ≤ T := (Real.log_le_iff_le_exp w480655).2 w679150
  have w515559 : 0 ≤ Y ^ n := pow_nonneg w853981.le n
  have w773064 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := fun P hP =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hwi P hP).2 n
  have w998374 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ T := by
    intro P hP
    have w094430 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    rw [← Real.log_pow]
    refine le_trans (Real.log_le_log (pow_pos w094430 n) ?_) w142431
    calc ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := w773064 P hP
      _ ≤ Y ^ n * lam ^ w176961.w986759 w333408 := le_mul_of_one_le_right w515559 w799539
      _ ≤ q := w166180
  have hS0 : 0 < S := by linarith [hD.w572039]
  have hreg : w913560 ω S ((hi * S) ^ 50) :=
    ⟨by nlinarith [hD.w988571], hD.w963993, hD.w581138, hD.w391801.trans hΛ⟩
  have hst : w263960 ω S n (fun (_ : Nat.Primes) (_ : Unit) => v108763 j (Set.Ioc lo hi)) := by
    refine ⟨fun P _ => ⟨fun _ => w003311 hjn measurableSet_Ioc, fun _ m μ => ?_⟩, by simpa using hD.w572039,
      fun P hP => (w998374 P hP).trans hD.w260161⟩
    have h1 : ((v108763 j (Set.Ioc lo hi) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast w700128 j _ m μ
    linarith [hD.w572039]
  have w604799 : w323743 ω S n (fun _ : Unit => q) := fun _ => ⟨w142431.trans hD.w260161, fun P hP => by
    calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ Y ^ n * lam ^ w176961.w986759 w333408 := mul_le_mul (w773064 P hP) hD.w025366 (by positivity) w515559
      _ ≤ q := w166180⟩
  have w414016 : (1 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have w070144 : w.v753664 ω S n (fun (_ : Nat.Primes) (_ : Unit) => v108763 j (Set.Ioc lo hi)) (fun _ => q)
      (hi * (100 * T ^ 2) ^ w333408) (100 * T ^ 2)⁻¹ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hz : (fun (_ : Nat.Primes) (_ : Unit) => v108763 0 (Set.Ioc lo hi)) = 0 := by
        funext P u
        exact w037122 _
      rw [hz]
      intro X _
      exact (w.w194635 ω hS0.le n _).mono
        (mul_nonneg (by linarith [hD.w846955]) (pow_nonneg (by linarith) _)) (by positivity)
    · have hinv : (T ^ w176961.w986759 w333408)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos (one_le_pow₀ w857782)
      have w240249 : (0 : ℝ) ≤ Y₀ := Nat.cast_nonneg _
      have w793612 : (Y₀ : ℝ) < ((P₀ : ℕ) : ℝ) := by exact_mod_cast (w125360 P₀ hP₀).1
      have w331114 : (Y₀ : ℝ) ≤ Y := by linarith
      have w801588 : lam ^ w176961.w986759 w333408 ≤ 2 * Y₀ := by
        nlinarith [(w125360 P₀ hP₀).2, mul_le_of_le_one_right w240249 hinv]
      have w223238 : ω.v820467 Y₀ (S ^ w333408)⁻¹ := fun P hP =>
        ⟨(w125360 P hP).1, (w125360 P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith [hD.w667196]) w240249)⟩
      have w203211 : (n : ℝ) * Real.log (2 * Y₀) ≤ 100 * T   ^ 2 := by
        have h2p : (0 : ℝ) < 2 * Y₀ := by linarith
        have hl : Real.log (2 * Y₀) ≤ 1 + T := by
          have e := Real.log_le_log h2p (by linarith : (2    : ℝ) * Y₀ ≤ 2 * Y)
          rw [Real.log_mul (by norm_num) w853981.ne'] at e
          linarith [Real.log_two_lt_d9]
        have w308160 : 0 ≤ Real.log (2 * Y₀) := Real.log_nonneg (by linarith)
        calc (n : ℝ) * Real.log (2 * Y₀) ≤ T * (1 + T) :=    mul_le_mul w517172 hl w308160 (by linarith)
          _ ≤ 100 * T ^ 2 := by nlinarith
      have w896554 : (hi * S) ^ w333408 ≤ Y₀ := by linarith [hD.w734137]
      have hq' : (Y₀ : ℝ) ^ n * (hi * S) ^ w333408 ≤ q :=
        (mul_le_mul (pow_le_pow_left₀ w240249 w331114 n) hD.w756376
          (pow_nonneg (by linarith [hD.w250507]) _) w515559).trans w166180
      have w330425 : (q : ℝ) ≤ Real.exp (100 * T ^ 2) := w679150.trans (Real.exp_le_exp.2 (by nlinarith))
      exact hW w ω S ((hi * S) ^ 50) (100 * T ^ 2) lo hi     Y₀ n j q hreg (by nlinarith) hD.w239247 w223238 w203211
        hj hjn hD.w000700 hD.w748208 hlh w896554 (hD.w756376.trans hΛ) hq' w330425
  have he1 : (100 * T ^ 2)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos w414016
  have w358325 := w178017.v753664.exit hreg hst w604799 hD.w495478 (by positivity) he1 w070144
  have w441161 : ∀ X : w131897 → ZMod q, w369767 X → ∀ P ∈ ω.S, ∃ E : w131897 → ZMod ((P : ℕ) ^ n), w239044 (v918804 S) E (w136914 X) := by
    intro X hX P hP
    obtain ⟨E, hE⟩ := w104564 (m := (P : ℕ) ^ n) hX
    refine ⟨E, hE.mono ?_⟩
    have hf := (w604799 ()).2 P hP
    have w264161 : (0 : ℝ) < S ^ 20 := pow_pos hS0 20
    have w912229 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n
    unfold v918804
    rw [inv_pow, div_le_iff₀ w480655]
    push_cast
    calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (S ^ 20 * ((P : ℕ) : ℝ) ^ n) := (inv_mul_cancel_left₀ w264161.ne' _).symm
      _ ≤ (S ^ 20)⁻¹ * q :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg w912229 w264161.le]) (inv_nonneg.2 w264161.le)
  obtain ⟨ζ⟩ := w178017.w223076.w557796 (w003311 hjn measurableSet_Ioc) (ϱ := 1)
    (fun i μ => w700128 j _ i μ) (S := T) w998374 hD.w266981 hD.w816572 w441161 w358325
  have w032394 := hD.w595755
  have w528198 := hD.w183099
  have w404670 : 0 < T := by linarith
  have e : 1 / (4 * T) + 1 / (2 * T) = 3 / 4 * T⁻¹ := by field_simp; ring
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 w404670.le
  have w033666 : 1 / (4 * T) = 1 / 4 * T⁻¹ := by field_simp
  obtain ⟨ζ', -⟩ := w178017.w223076.mono w ζ hD.v351515 hD.v050269
    (by simp only [NNReal.coe_one, mul_one]; linarith) le_rfl (by linarith)
  exact ⟨ζ'⟩

end w883580
