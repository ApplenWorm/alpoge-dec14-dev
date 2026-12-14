module
public import P.M45469
public import P.M09036
public import P.M00371
public import P.M55214
public import P.M70872
public import P.M47195
public import P.M70818
public import P.M76719
public import P.M42796
public import P.M99139
public import P.M28500

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

private theorem w203464 {c : ℕ} {T lam lo hi S : ℝ} (hD : w176961.v999155 c T lam lo hi S) :
    3 * (Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S) ≤ 1 / (2 * T) := by
  have hT := hD.w896229
  have w404670 : 0 < T := by linarith
  have hA : 0 < 100 * T ^ 2 := by positivity
  have h1 : 1 / S ≤ (100 * T ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ hA hD.w988571
  have hu : (100 * T ^ 2)⁻¹ = 1 / 100 * T⁻¹ ^ 2 := by ring
  have w573381 : 1 / (2 * T) = 1 / 2 * T⁻¹ := by ring
  have w802658 : 0 < T⁻¹ := inv_pos.2 w404670
  have hi1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [hu] at h1 ⊢
  have hsq : Real.sqrt (1 / 100 * T⁻¹ ^ 2 + 1 / S) ≤ 3 / 20 * T⁻¹ := by
    calc Real.sqrt (1 / 100 * T⁻¹ ^ 2 + 1 / S) ≤ Real.sqrt ((3 / 20 * T⁻¹) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [h1, sq_nonneg T⁻¹])
      _ = 3 / 20 * T⁻¹ := Real.sqrt_sq (by positivity)
  rw [w573381]
  nlinarith [hsq, h1, w802658, hi1]

set_option maxHeartbeats 800000 in
theorem w020674 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : w222413 L) :
    w202927 L := by
  obtain ⟨w333408, hW⟩ := h
  refine ⟨w176961.w986759 (w333408 + 4), ?_⟩
  intro w β T hT w251034 n j lam lo hi Y Y₀ ω q _ w517172 hjn w605702 hlo hlh hhi hwi w125360 w146394 hΛ w166180 w679150
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (100 * T ^ 2) ^ (w333408 + 4 + 1) := ⟨_, rfl⟩
  have w713276 : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 := ω.w654244
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := w713276
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have hc0 : w176961.w986759 (w333408 + 4) ≠ 0 := by have := w176961.w505143 (w333408 + 4); omega
  have w438896 : T ≤ lam := (le_self_pow₀ w857782 hc0).trans w605702
  have w585435 : (1 : ℝ) ≤ lam := by linarith
  have w803139 : lam ≤ lam ^ w176961.w986759 (w333408 + 4) := le_self_pow₀ w585435 hc0
  have w799539 : (1 : ℝ) ≤ lam ^ w176961.w986759 (w333408 + 4) := one_le_pow₀ w585435
  have w963949 := (hwi P₀ hP₀).1
  have w667156 := (hwi P₀ hP₀).2
  have w853981 : 0 < Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.w899016 P₀ hP₀
    linarith
  have w531065 : Y ≤ Real.exp T := by
    rw [← Real.exp_log w853981]; exact Real.exp_le_exp.2 w146394
  have hD : w176961.v999155 (w333408 + 4) T lam lo hi S := ⟨hT, w605702, hlo, hlh, hhi, by linarith, hS⟩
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
      _ ≤ Y ^ n * lam ^ w176961.w986759 (w333408 + 4) := le_mul_of_one_le_right w515559 w799539
      _ ≤ q := w166180
  have hS0 : 0 < S := by linarith [hD.w572039]
  have w414016 : (1 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have w438916 : T ≤ 100 * T ^ 2 := by nlinarith
  have w715732 : (100 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have hcard : (Fintype.card w.D : ℝ) ≤ w.w809109 := w178017.w284840 w
  have w628739 : 0 ≤ w.w809109 := le_trans (Nat.cast_nonneg _) hcard
  have w881279 : w.w809109 ^ 10 ≤ S := by
    calc w.w809109 ^ 10 ≤ T ^ 10 := pow_le_pow_left₀ w628739 w251034 10
      _ = (T ^ 2) ^ 5 := by ring
      _ ≤ (100 * T ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) (by nlinarith) 5
      _ ≤ (100 * T ^ 2) ^ (w333408 + 4 + 1) := pow_le_pow_right₀ w414016 (by omega)
      _ = S := hS.symm
  have hIn : w.w231743 ω := w125360.2.1
  have hreg : w.w913560 ω S ((hi * S) ^ 50) :=
    ⟨⟨by nlinarith [hD.w988571], hD.w963993, hD.w581138, hD.w391801.trans hΛ⟩, hIn, w881279⟩
  have hst : w263960 ω S n (fun (_ : Nat.Primes) (_ : Unit) => v108763 j (Set.Ioc lo hi)) := by
    refine ⟨fun P _ => ⟨fun _ => w003311 hjn measurableSet_Ioc, fun _ m μ => ?_⟩, by simpa using hD.w572039,
      fun P hP => (w998374 P hP).trans hD.w260161⟩
    have h1 : ((v108763 j (Set.Ioc lo hi) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast w700128 j _ m μ
    linarith [hD.w572039]
  have w604799 : w.w323743 ω S n (fun _ : Unit => q) := fun _ => ⟨by
    calc (Fintype.card w.D : ℝ) * Real.log q ≤ T * T :=
          mul_le_mul (hcard.trans w251034) w142431 (Real.log_natCast_nonneg q) (by linarith)
      _ = T ^ 2 := by ring
      _ ≤ 100 * T ^ 2 := by linarith [sq_nonneg T]
      _ ≤ S := hD.w988571, fun P hP => by
    calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ Y ^ n * lam ^ w176961.w986759 (w333408 + 4) := mul_le_mul (w773064 P hP) hD.w025366 (by positivity) w515559
      _ ≤ q := w166180⟩
  have w236722 : (100 * T ^ 2) ^ w333408 ≤ (100 * T ^ 2) ^ (w333408 + 4) := pow_le_pow_right₀ w414016 (by omega)
  have w461631 : (hi * S) ^ w333408 ≤ (hi * S) ^ (w333408 + 4) := pow_le_pow_right₀ hD.w250507 (by omega)
  have w094699 : 0 ≤ hi := by linarith [hD.w846955]
  have w070144 : w.v753664 ω S n (fun (_ : Nat.Primes) (_ : Unit) => v108763 j (Set.Ioc lo hi)) β (fun _ => q)
      (hi * (100 * T ^ 2) ^ w333408) (100 * T ^ 2)⁻¹ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hz : (fun (_ : Nat.Primes) (_ : Unit) => v108763 0 (Set.Ioc lo hi)) = 0 := by
        funext P u
        exact w037122 _
      rw [hz]
      intro X _
      exact (w.w194635 ω hS0.le n _).mono (mul_nonneg w094699 (pow_nonneg (by linarith) _)) (by positivity)
    · have hinv : (T ^ w176961.w986759 (w333408 + 4))⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos (one_le_pow₀ w857782)
      have w240249 : (0 : ℝ) ≤ Y₀ := Nat.cast_nonneg _
      have w793612 : (Y₀ : ℝ) < ((P₀ : ℕ) : ℝ) := by exact_mod_cast (w125360.1 P₀ hP₀).1
      have w331114 : (Y₀ : ℝ) ≤ Y := by linarith
      have w801588 : lam ^ w176961.w986759 (w333408 + 4) ≤ 2 * Y₀ := by
        nlinarith [(w125360.1 P₀ hP₀).2, mul_le_of_le_one_right w240249 hinv]
      have hSc : (S ^ (w333408 + 4))⁻¹ ≤ (S ^ w333408)⁻¹ :=
        inv_anti₀ (pow_pos hS0 _) (pow_le_pow_right₀ hD.w572039    (by omega))
      have w223238 : w.w183439 ω Y₀ (S ^ w333408)⁻¹ := w178017.w183439.mono w (hD.w667196.trans hSc) w125360
      have w203211 : (n : ℝ) * Real.log (2 * Y₀) ≤ 100 * T ^ 2 :=  by
        have h2p : (0 : ℝ) < 2 * Y₀ := by linarith
        have hl : Real.log (2 * Y₀) ≤ 1 + T := by
          have e := Real.log_le_log h2p (by linarith : (2 : ℝ)     * Y₀ ≤ 2 * Y)
          rw [Real.log_mul (by norm_num) w853981.ne'] at e
          linarith [Real.log_two_lt_d9]
        have w308160 : 0 ≤ Real.log (2 * Y₀) := Real.log_nonneg (by linarith)
        calc (n : ℝ) * Real.log (2 * Y₀) ≤ T * (1 + T) := mul_le_mul w517172 hl w308160 (by linarith)
          _ ≤ 100 * T ^ 2 := by nlinarith
      have w896554 : (hi * S) ^ (w333408 + 4) ≤ Y₀ := by linarith [hD.w734137]
      have hq' : (Y₀ : ℝ) ^ n * (hi * S) ^ (w333408 + 4) ≤ q :=
        (mul_le_mul (pow_le_pow_left₀ w240249 w331114 n) hD.w756376
          (pow_nonneg (by linarith [hD.w250507]) _) w515559).trans w166180
      have hq'' : (Y₀ : ℝ) ^ n * (hi * S) ^ w333408 ≤ q :=
        (mul_le_mul_of_nonneg_left w461631 (pow_nonneg w240249 n)).trans hq'
      have hr1 : 1 ≤ S * hi / lo := by
        rw [le_div_iff₀ hD.w970058, one_mul]
        exact hlh.le.trans (le_mul_of_one_le_left w094699 hD.w572039)
      have w502249 : (S * hi / lo) ^ w333408 ≤ lo :=
        (pow_le_pow_right₀ hr1 (by omega)).trans hD.w748208
      have w330425 : (q : ℝ) ≤ Real.exp (100 * T ^ 2) := w679150.trans (Real.exp_le_exp.2 w438916)
      exact hW w ω β S ((hi * S) ^ 50) (100 * T ^ 2) lo hi Y₀      n j q hreg (w251034.trans w438916) w715732
        (w236722.trans hD.w239247) w223238 w203211 hj hjn hD.w000700 w502249 hlh (w461631.trans w896554)
        (w461631.trans (hD.w756376.trans hΛ)) hq'' w330425
  have he1 : (100 * T ^ 2)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos w414016
  have hB : hi * (100 * T ^ 2) ^ w333408 ≤ (hi * S) ^ 50 :=
    (mul_le_mul_of_nonneg_left w236722 w094699).trans hD.w495478
  have w358325 := w070144.exit hreg hst w604799 hB (by positivity) he1
  have w441161 : ∀ X : w131897 → w778835 w.D q, w369767 X → ∀ P ∈ ω.S, ∃ E : w131897 → ZMod ((P : ℕ) ^ n),
      w.w625872 P n (v918804 S) E (w.w623945 β X) := by
    intro X hX P hP
    have hSp : P ∈ w.w467740 := hIn (Finset.mem_coe.2 hP)
    obtain ⟨E, hE⟩ := w.w104564 hSp (n := n) (β := β) hX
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
  obtain ⟨ζ⟩ := w883580.Field.v690086.w178017.w223076.w557796 (w003311 hjn measurableSet_Ioc) (ϱ := 1)
    (fun i μ => w700128 j _ i μ) (S := T) w998374 hD.w266981 hD.w816572 w441161 w358325
  have w032394 := w203464 hD
  have w528198 := hD.w183099
  have w404670 : 0 < T := by linarith
  have e2 : 1 / (2 * T) + 1 / (2 * T) = T⁻¹ := by ring
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 w404670.le
  have w244452 : hi * (100 * T ^ 2) ^ w333408 + S ^ 30 ≤ lam * T ^ w176961.w986759 (w333408 + 4) := by
    nlinarith [hD.v050269, mul_le_mul_of_nonneg_left w236722 w094699]
  obtain ⟨ζ', -⟩ := w883580.Field.v690086.w178017.w223076.mono w ζ hD.v351515 w244452
    (by simp only [NNReal.coe_one, mul_one]; linarith) le_rfl (by linarith)
  exact ⟨ζ'⟩

end w883580.Field.v690086
