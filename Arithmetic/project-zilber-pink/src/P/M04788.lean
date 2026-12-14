module
public import P.M83155
public import P.M50202
public import P.M12170
public import P.M91053
public import P.M73312
public import P.M46026
public import P.M55214
public import P.M81228
public import P.M89322
public import P.M19309
public import P.M15633

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w420295 (h : w903334 L) : w127755 L := by
  obtain ⟨c₀, hc₀⟩ := h
  refine ⟨c₀ + 45, ?_⟩
  intro w ω β S G w046264 z lam Y n B N k q _ hreg w916902 w223238 hL2 w147088 w406982 w396579 w347809 w109975 hnS w790653 w988464 w794563 w108215 w726199 w604799 w922698 hqz
    w055033
  have w202966 := hreg.1
  have w088852 : (100 : ℝ) ≤ S := w202966.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have he0 : (0 : ℝ) ≤ 1 / (2 * (B : ℝ)) := by positivity
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · intro X hX
    have h0 : (fun (_ : Nat.Primes) (_ : Unit) => v872073 (w063852 k lam) (1 / (2 * (B : ℝ))) 0) = 0 := by
      funext P u
      exact w028708.w659204 _ _
    rw [h0]
    exact (w.w194635 ω hS0.le n _).mono (by simp) (by simp)
  have w498784 : (1 : ℝ) ≤ S ^ (c₀ + 45) := one_le_pow₀ hS1
  have w578897 : (1 : ℝ) ≤ k := w498784.trans w988464
  have w532320 : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have w302204 : S ^ (c₀ + 45) ≤ ((k : ℝ) * S) ^ (c₀ + 45) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left hS0.le w578897) _
  have ht : S ^ (c₀ + 45) ≤ lam / k := w302204.trans w794563
  have w740422 : 0 < lam := by
    by_contra hneg
    push Not at hneg
    have : lam / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg (by linarith)
    linarith [pow_pos hS0 (c₀ + 45)]
  have w326079 : lam / k ≤ lam := div_le_self w740422.le w578897
  have w250550 : S ^ (c₀ + 45) ≤ lam := ht.trans w326079
  have w585435 : (1 : ℝ) ≤ lam := w498784.trans w250550
  have w977201 : lam ≤ Y := (le_self_pow₀ w585435 (by omega)).trans w108215
  have w246507 : S ^ (c₀ + 45) ≤ Y := w250550.trans w977201
  have w722820 : (1 : ℝ) ≤ Y := w585435.trans w977201
  have w597482 : (0 : ℝ) < Y := by linarith
  have w666504 : (k : ℝ) * (lam / k) = lam := mul_div_cancel₀ lam (by linarith)
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra w713276
    rw [Finset.not_nonempty_iff_eq_empty] at w713276
    have := ω.w654244
    rw [w713276, Finset.sum_empty] at this
    norm_num at this
  have hfq : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := (w604799 ()).2
  have w264161 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
  have w773064 : ∀ P ∈ ω.S, (P : ℝ) ^ n ≤ q := by
    intro P hP
    have h1 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * S ^ 20 by linarith) h1
    linarith [hfq P hP]
  have w094685 : (1 : ℝ) ≤ q := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.w899016 P₀ hP₀
    exact (one_le_pow₀ (by linarith)).trans (w773064 P₀ hP₀)
  have w190203 : (0 : ℝ) < q := by linarith
  have w641307 : S ^ 20 ≤ (q : ℝ) := by
    have h1 : (1 : ℝ) ≤ 4 * (P₀ : ℝ) ^ n := by
      have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.w899016 P₀ hP₀
      linarith [one_le_pow₀ (show (1 : ℝ) ≤ (P₀ : ℕ) by linarith) (n := n)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ S ^ 20)
    linarith [hfq P₀ hP₀]
  have w344835 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ z := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast (P.2.pos)
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) (w773064 P hP)).trans hqz
  have w739633 : 20 * Real.log S ≤ z := by
    rw [show (20 : ℝ) * Real.log S = Real.log (S ^ 20) by rw [Real.log_pow]; norm_num]
    exact (Real.log_le_log (by positivity) w641307).trans hqz
  have w100453 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.w899016 P₀ hP₀
  have w386068 : 1 ≤ Real.log (P₀ : ℕ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have w702144 : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le hS0]
    linarith [Real.exp_one_lt_d9]
  have w498202 : (Y : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast (w178017.w183439.v879284 w w223238 P₀ hP₀).1.le
  have w146394 : Real.log Y ≤ Real.log (P₀ : ℕ) := Real.log_le_log w597482 w498202
  have w981415 : (n : ℝ) * Real.log Y ≤ z :=
    (mul_le_mul_of_nonneg_left w146394 (Nat.cast_nonneg _)).trans (w344835 P₀ hP₀)
  have hnz : (n : ℝ) ≤ z := by
    have h1 := w344835 P₀ hP₀
    have h2 := mul_le_mul_of_nonneg_left w386068 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have w948015 : 9 ≤ n := by omega
  have w396724 : (9 : ℝ) ≤ n := by exact_mod_cast w948015
  have w932745 : ((c₀ + 45 : ℕ) : ℝ) * Real.log S ≤ Real.log Y := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) w246507
  have w140203 : (360 : ℝ) ≤ z := by
    have w560937 : (40 : ℝ) ≤ ((c₀ + 45 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) c₀]
    have h1 := mul_le_mul w560937 w702144 (by norm_num) (by positivity)
    have h2 : (40 : ℝ) ≤ Real.log Y := by linarith
    have h3 := mul_le_mul w396724 h2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hsq : (360 : ℝ) ≤ Real.sqrt S := by linarith
  have w947350 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have w658205 : Real.sqrt S ≤ S := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.sqrt S by linarith) (Real.sqrt_nonneg S)
    linarith
  have w425411 : 360 * Real.sqrt S ≤ S := by
    have := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg S)
    linarith
  have w803838 : Real.log Y ≤ z := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) (Real.log_nonneg w722820)
    linarith
  have w594193 : 2 ≤ Y := by
    have : (2 : ℝ) ≤ Y := le_trans (le_trans (by linarith) (le_self_pow₀ hS1 (show c₀ + 45 ≠ 0 by omega))) w246507
    exact_mod_cast this
  set w856897 : ℕ := max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊ with w815254
  have hceil : 1 ≤ ⌈S ^ 20⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hmax : (2 * Y) ^ (n + 6) ≤ max q ((2 * Y) ^ (n + 6)) := le_max_right _ _
  have hpow2 : 2 ≤ (2 * Y) ^ (n + 6) := by
    calc 2 ≤ 2 * Y := by omega
      _ ≤ (2 * Y) ^ (n + 6) := Nat.le_self_pow (by omega) _
  have w697601 : 2 ≤ w856897 := by
    calc 2 ≤ max q ((2 * Y) ^ (n + 6)) := hpow2.trans hmax
      _ ≤ w856897 := Nat.le_mul_of_pos_right _ hceil
  have : NeZero (Y * w856897) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have w636936 : (2 * Y) ^ (n + 6) ≤ Y * w856897 := by
    calc (2 * Y) ^ (n + 6) ≤ max q ((2 * Y) ^ (n + 6)) := hmax
      _ ≤ w856897 := Nat.le_mul_of_pos_right _ hceil
      _ ≤ Y * w856897 := Nat.le_mul_of_pos_left _ (by omega)
  have w396221 : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * w856897 : ℕ) : ℝ) := by exact_mod_cast w636936
  have w216639 : Real.log ((Y * w856897 : ℕ) : ℝ) ≤ 7 * z :=
    w028708.w757718 hS1 (by omega) (by exact_mod_cast w094685) (by omega) hnz w981415 hqz w739633
  have w568200 : (1 : ℝ) ≤ ((Y * w856897 : ℕ) : ℝ) := by
    have : 1 ≤ Y * w856897 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact_mod_cast this
  have w875352 : 0 ≤ Real.log ((Y * w856897 : ℕ) : ℝ) := Real.log_nonneg w568200
  have w938553 : (Fintype.card w.D : ℝ) * Real.log ((Y * w856897 : ℕ) : ℝ) ≤ S / 2 :=
    w290103.w782951 (Nat.cast_nonneg _) w.w949725.w242273 w.w949725.hundred hreg.2.2 w875352 w216639 w055033
  have w985840 : (q : ℝ) * S ^ 20 ≤ ((Y * w856897 : ℕ) : ℝ) := by
    have h1 : (q : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have h2 : S ^ 20 ≤ ((⌈S ^ 20⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : (1 : ℝ) ≤ Y := w722820
    rw [w815254]
    push_cast
    have h4 : (0 : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (q : ℝ) * S ^ 20 ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) * ((⌈S ^ 20⌉₊ : ℕ) : ℝ) :=
          mul_le_mul h1 h2 (by positivity) h4
      _ ≤ (Y : ℝ) * (((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) * ((⌈S ^ 20⌉₊ : ℕ) : ℝ)) :=
          le_mul_of_one_le_left (by positivity) h3
      _ = _ := by push_cast; ring
  have w399077 : w.w323743 ω S n (fun _ : Unit => Y * w856897) := by
    intro _
    refine ⟨by linarith, fun P hP => ?_⟩
    calc 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := hfq P hP
      _ ≤ q * S ^ 20 := le_mul_of_one_le_right w190203.le w264161
      _ ≤ _ := w985840
  have hinv : (S ^ (c₀ + 45))⁻¹ ≤ (S ^ c₀)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))
  have w406659 : w.w183439 ω Y (S ^ c₀)⁻¹ := w178017.w183439.mono w hinv w223238
  have w712174 : S ^ c₀ ≤ S ^ (c₀ + 45) := pow_le_pow_right₀ hS1 (by omega)
  have w490480 : (B : ℝ) ≤ n := by exact_mod_cast (show B ≤ n by omega)
  have hBS : (B : ℝ) ≤ S := by linarith
  have w199744 : ((k : ℝ) * (lam / k)) ^ c₀ ≤ Y := by
    rw [w666504]; exact (pow_le_pow_right₀ w585435 (by omega)).trans w108215
  have w822758 : S ^ c₀ ≤ (Y : ℝ) := w712174.trans w246507
  obtain ⟨V, hR, w415846⟩ := hc₀ w β ω S G hreg Y n w856897 w406659 w396221 w938553 w822758
  have w878374 := w415846 (lam / k) k B B (w712174.trans ht) (w712174.trans w988464) w199744 w347809 hBS (by omega)
  have w435752 : (0 : ℝ) < lam / k := lt_of_lt_of_le (by positivity) ht
  have w418518 : Measurable (w610601 (lam / k) ((k : ℝ) * (lam / k))) := w028708.w314934 _ _
  have w591162 : ∀ μ, w610601 (lam / k) ((k : ℝ) * (lam / k)) μ ≤ 1 := fun μ =>
    w028708.w591395 (by rw [w666504]; exact w740422) μ
  have he1 : 1 / (2 * (B : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ B := by exact_mod_cast w347809
    linarith
  have hB1 : 1 ≤ B := by omega
  have w683593 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := fun P hP => (w344835 P hP).trans (w055033.trans w658205)
  have hswap := w512688 w (G := G) hreg hR w683593
  have w358325 := w537736 w (G := G) hreg hR w683593
  have w271105 : (N : ℝ) ≤ Real.sqrt S := w790653
  have w624816 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have w880662 : 4 * (N : ℝ) + 2 ≤ S := by linarith
  have hz : ∀ r < N, ∀ i, B ≤ i → ∀ μ, v872073 (w610601 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ = 0 := by
    intro r _ i hi μ
    show (w825613.v872073 _ _ r i).toNNReal = 0
    rw [w825613.w088863 (w591162 μ) hB1 r hi]
    simp
  have w766938 : ∀ r < N, ∀ i μ,
      (v872073 (w610601 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ : ℝ) ≤ S - 1 := by
    intro r hr i μ
    have h1 := w028708.w419511 w591162 he0 r i μ
    have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    linarith
  have hlip : ∀ r < N, ∀ i μ μ', 0 < μ → 0 < μ' →
      |(v872073 (w610601 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ : ℝ) -
        v872073 (w610601 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ'| ≤
        S * |Real.log μ - Real.log μ'| := by
    intro r hr i μ μ' hμ hμ'
    have h1 := w028708.w497086 (lam := (k : ℝ) * (lam / k)) w435752 (by rw [w666504]; exact w326079) he0 r i hμ hμ'
    have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    have h3 : (r : ℝ) / 2 ≤ S := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
  have w123776 : ∀ r < N, w.w733139 ω S n
      (fun _ => ![v872073 (w610601 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r,
        v872073 (w610601 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r]) V := by
    intro r hr
    refine ⟨?_, ?_, fun P hP => ⟨?_, ?_, w683593 P hP, ?_⟩⟩
    · exact fun α => hR.1 α
    · simp; linarith
    · intro α
      fin_cases α <;> exact w028708.w457645 w418518 w591162 hB1 r (by omega)
    · intro α m μ
      fin_cases α <;> (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [w766938 r hr m μ])
    · obtain ⟨E, hE, -⟩ := hR.2.2.2 P hP
      exact ⟨E, hE⟩
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have w487927 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log ((Y * w856897 : ℕ) : ℝ) := mul_nonneg w579870 w875352
  obtain ⟨hc, w215133⟩ : ∃ x : ℝ, x = S ^ 30 + 4 * w.w809109 * lam * (40 * Real.sqrt (2 * (Fintype.card w.D : ℝ) *
      Real.log ((Y * w856897 : ℕ) : ℝ) + 2) * (1 + Real.log (Real.sqrt (2 * (Fintype.card w.D : ℝ) *
      Real.log ((Y * w856897 : ℕ) : ℝ) + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * (Y : ℝ) ^ 2) := ⟨_, rfl⟩
  have hσ1 : 1 ≤ Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * w856897 : ℕ) : ℝ) + 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have w413779 : Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * w856897 : ℕ) : ℝ) + 2) ≤ S := by
    rw [Real.sqrt_le_iff]
    have := mul_le_mul_of_nonneg_right w088852 hS0.le
    exact ⟨hS0.le, by rw [sq]; linarith⟩
  have w387251 : (100 : ℝ) ≤ w.w809109 := w.w949725.hundred
  have w628739 : (0 : ℝ) ≤ w.w809109 := by linarith
  have w767044 : 0 ≤ hc := by
    rw [w215133]
    have w864974 : (1 : ℝ) ≤ (Y : ℝ) ^ 2 := one_le_pow₀ w722820
    have : 0 ≤ Real.log (2 * (Y : ℝ) ^ 2) := Real.log_nonneg (by linarith)
    positivity
  have w914767 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) w202966.2.1
  have w259586 : S ^ 40 ≤ lam := (pow_le_pow_right₀ hS1 (by omega)).trans w250550
  have w234599 : w.w809109 ≤ S := by
    have : w.w809109 ≤ w.w809109 ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [hreg.2.2]
  have w158879 : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * S ^ 5 := by
    rw [w215133]
    exact w290103.v050269 w624816 w088852 w914767 (by linarith) (by linarith [Real.log_le_sub_one_of_pos hS0])
      w202966.2.2.1 (by linarith) w722820 w922698 w055033 w568200 w216639 w259586 w579870 w.w949725.w242273 (by linarith) w234599
  have hHL : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * w046264 ^ 5 := by
    rw [w215133]
    exact w290103.v050269 w624816 w088852 w914767 hL2 w147088 w406982 w396579 w722820 w922698 w055033 w568200 w216639 w259586 w579870
      w.w949725.w242273 (by linarith) w916902
  have w811078 : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ G := by
    refine w158879.trans (le_trans ?_ w726199)
    have w990699 : (N : ℝ) * z ≤ S := by
      have := mul_le_mul w271105 w055033 (by linarith) (Real.sqrt_nonneg _)
      linarith
    have w667311 : 10 ^ 7 * S ^ 6 ≤ lam ^ 2 := by
      have h1 : S ^ 80 ≤ lam ^ 2 := by
        calc S ^ 80 = (S ^ 40) ^ 2 := by ring
          _ ≤ lam ^ 2 := pow_le_pow_left₀ (by positivity) w259586 2
      have h3 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
        calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
          _ ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) w088852 4
      have h4 : S ^ 4 * S ^ 6 ≤ S ^ 80 := by
        rw [← pow_add]; exact pow_le_pow_right₀ hS1 (by norm_num)
      have h5 := mul_le_mul_of_nonneg_right h3 (pow_pos hS0 6).le
      have w911673 := pow_pos hS0 6
      linarith
    calc 10 ^ 7 * (N : ℝ) * lam * z * S ^ 5 = 10 ^ 7 * ((N : ℝ) * z) * lam * S ^ 5 := by ring
      _ ≤ 10 ^ 7 * S * lam * S ^ 5 := by gcongr
      _ = (10 ^ 7 * S ^ 6) * lam := by ring
      _ ≤ lam ^ 2 * lam := by gcongr
      _ = lam ^ 3 := by ring
  have w417284 : (N : ℝ) * (hc + S ^ 30) ≤ G := by linarith [pow_pos hS0 30]
  have w223223 : (k : ℝ) * (lam / k) ≤ G := by
    rw [w666504]; linarith [le_self_pow₀ w585435 (show 3 ≠ 0 by norm_num)]
  have w691000 : Real.log (((Y ^ 2 : ℕ) : ℝ)) ≤ S := by
    push_cast
    rw [Real.log_pow]
    push_cast
    linarith [Real.sqrt_nonneg S]
  have w446512 : S ^ 4 ≤ lam / k := (pow_le_pow_right₀ hS1 (by omega)).trans ht
  have w635157 : ∀ r < N, ∀ B' e', 0 ≤ B' → B' ≤ G → e' ≤ 4 * r / S →
      w.w463243 ω S n (fun _ => ![v872073 (w610601 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r,
        v872073 (w610601 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r]) V B' e' →
      w.w463243 ω S n (fun _ => ![w321511 (w610601 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ)))
          (v872073 (w610601 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r),
        w136937 (1 / (2 * (B : ℝ))) (v872073 (w610601 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r)])
        V (B' + hc) (e' + 2 / S) := by
    intro r hr B' e' hB0 w489823 w681963 hH
    have w562510 : e' ≤ 3 / 2 := by
      have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
      have : 4 * (r : ℝ) / S ≤ 3 / 2 := by rw [div_le_iff₀ hS0]; linarith
      linarith
    have hst := w.w107363 hreg w878374 le_rfl w446512 (by rw [w666504]; exact w326079) w223223 hσ1 w413779 w691000 w418518 w591162 he0
      he1 (by omega) (w028708.w457645 w418518 w591162 hB1 r le_rfl) (w766938 r hr)
      (fun i μ => w028708.w739681 _ he0 r i μ) (hlip r hr) (w123776 r hr) hB0 w489823 w562510 hH
    refine hst.mono (le_of_eq ?_) le_rfl
    rw [w215133, w666504]
    push_cast
    ring
  have w736964 := w.w819947 hreg w418518 w591162 he0 he1 (by omega) hz w880662 w767044 w417284 hswap w358325 w635157
  have w171476 : w263960 ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      v872073 (w610601 (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) N) := by
    refine ⟨fun P _ => ⟨fun _ => w028708.w457645 w418518 w591162 hB1 N (by omega), fun _ m μ => ?_⟩, by simp; linarith, w683593⟩
    have h1 := w028708.w419511 w591162 he0 N m μ
    linarith
  have w800729 := w883580.Field.v690086.w178017.v753664.v092244 hreg w171476 (by simp; linarith) w399077 w604799 (fun _ => w985840)
    (by linarith) (by rw [div_le_one hS0]; linarith) w736964
  rw [w028708.w942079 w532320 w740422 he0 N]
  intro X hX
  refine (w800729 X hX).mono ?_ ?_
  · have hLc : (10 : ℝ) ^ 7 ≤ w046264 ^ (c₀ + 40) := by
      calc (10 : ℝ) ^ 7 ≤ 2 ^ 24 := by norm_num
        _ ≤ 2 ^ (c₀ + 40) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ w046264 ^ (c₀ + 40) := pow_le_pow_left₀ (by norm_num) hL2 _
    have w462571 : w046264 ^ (c₀ + 45) = w046264 ^ 5 * w046264 ^ (c₀ + 40) := by rw [← pow_add]; ring_nf
    have hpos : 0 ≤ (N : ℝ) * lam * z * w046264 ^ 5 := by positivity
    calc (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * w046264 ^ 5 := hHL
      _ = (N * lam * z * w046264 ^ 5) * 10 ^ 7 := by ring
      _ ≤ (N * lam * z * w046264 ^ 5) * w046264 ^ (c₀ + 40) := mul_le_mul_of_nonneg_left hLc hpos
      _ = N * lam * z * w046264 ^ (c₀ + 45) := by rw [w462571]; ring
  · rw [← add_div, div_le_div_iff_of_pos_right hS0]
    linarith

end w883580.Field.v690086
