module
public import P.M44372
public import P.M42796
public import P.M70160
public import P.M18728
public import P.M45469
public import P.M40170
public import P.M14498
public import P.M55214
public import P.M38376
public import P.M35224
public import P.M09885

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field w883580.v088177

private theorem w838889 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) (ω : v052466)
    {S : ℝ} (hS : 0 ≤ S) (h : ℕ) (β : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] (ℓ h₀ l : ℝ) (j : ℤ) {B e : ℝ}
    (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun μ =>
      (v117186 (2 ^ h) α (w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)) (1 / 20)
        h₀ l j j μ)).toNNReal) β (fun _ => q) B e := by
  have w990265 : (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun μ =>
      (v117186 (2 ^ h) α (w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)) (1 / 20)
        h₀ l j j μ)).toNNReal) = 0 := by
    funext P α n μ
    simp only [w994280.w825618, v117186, w710744, mul_zero, zero_sub]
    split_ifs <;> simp
  rw [w990265]
  intro X _
  exact (w.w194635 ω hS 1 _).mono hB he

set_option maxHeartbeats 800000 in
theorem w356502 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : w932320 L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (g : w566519) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (j₁ j₂ : ℤ),
      w.w911064 κ ω g Lp m h k Y ℓ S G wd → w755899 κ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.w274817 Lp / 2 * Real.exp (((j₂ : ℝ) + w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.v753664 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun μ =>
          (v117186 (2 ^ h) α (w725566 ((fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ))) (1 / 20)
            ((m : ℝ) ^ 40)⁻¹ (g.w274817 Lp / 2) j₁ j₂ μ)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, w725566 ((fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)))
            (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.w274817 Lp / 2) j₁ j₂ μ) +
          g.w274817 Lp / 2 * Real.exp (((j₂ : ℝ) + w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ))
        ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := w381523 L hP
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd j₁ j₂ w333706 w886819 hj₁ hj₁₂ htop
  have hR := w333706.1
  have hreg : w.w913560 ω S G := w333706.w219248
  rcases hj₁₂.lt_or_eq with hlt | heq
  swap
  · subst heq
    have hj0 : 0 ≤ g.w274817 Lp := by
      unfold w566519.w274817 w566519.w400052
      have := g.w751549
      positivity
    have w122429 : (0 : ℝ) ≤ 200 * ℓ := by linarith [hR.w378657]
    have w190203 : (0 : ℝ) ≤ Real.log q := Real.log_natCast_nonneg q
    refine w838889 w ω (by linarith [hR.w219248.1]) h β _ _ _ j₁ ?_ (by positivity)
    simp only [w994280.w825618, integral_zero, mul_zero, zero_add]
    positivity
  set h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹ with hh₀
  set ρ : ℕ := w108474 (1 / 20) h₀ with hρ
  set j₀ : ℝ := g.w274817 Lp with w095346
  set T : ℝ := 4 * ((m : ℝ) ^ 2 * wd) with hT
  set t : ℝ := j₀ / 2 * Real.exp (((j₂ : ℝ) + ρ) * h₀) with ht
  set φ : ℝ → ℝ := w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)) (1 / 20) h₀
    (j₀ / 2) j₁ j₂ with hφ
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have w661522 : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have w459427 : (m : ℝ) ^ 400 ≤ S := (pow_le_pow_right₀ hm1 (by omega)).trans hR.w414919
  have hS : (100 : ℝ) ≤ S := hR.w219248.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have w351207 : (m : ℝ) ≤ S := (le_self_pow₀ hm1 (by norm_num)).trans w459427
  have hℓ : (200 : ℝ) ≤ ℓ := hR.w378657
  have w831488 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have w169742 : (200 * ℓ) ^ c ≤ (m : ℝ) := (pow_le_pow_right₀ w831488 (by omega)).trans hR.w182705
  have w364097 : ℓ ≤ (m : ℝ) := by
    have := (le_self_pow₀ w831488 (by omega : c + 50 ≠ 0)).trans hR.w182705
    linarith
  have w702144 := hR.w769409
  have w496657 : Real.log m ≤ ℓ := (Real.log_le_log hm0 w351207).trans w702144
  have w812004 : (h : ℝ) ≤ 10 * ℓ := w994280.w736860 hm0 (by linarith) hR.w349825 w496657
  have hpr : 1 ≤ g.w400052 Lp := by
    unfold w566519.w400052
    exact Real.one_le_exp (by have := g.w890138; positivity)
  have w699330 : (1 : ℝ) ≤ S ^ (c + 50) := one_le_pow₀ hS1
  have w829891 : S ^ (c + 50) ≤ j₀ := by
    have h1 : S ^ (c + 50) ≤ (S * g.w400052 Lp) ^ (c + 50) :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _
    have h2 := hR.w911430
    have h3 : g.β ≤ j₀ := by
      rw [w095346]; unfold w566519.w274817; exact le_mul_of_one_le_right g.w751549.le hpr
    linarith
  have w646482 : S ^ 50 ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
  have w806308 : (100 : ℝ) ^ 50 ≤ S ^ 50 := pow_le_pow_left₀ (by norm_num) hS 50
  have w677238 : 1 ≤ j₀ / 2 := by norm_num at w806308; linarith
  have w226972 : 0 < j₀ / 2 := by linarith
  have w815159 : (0 : ℝ) ≤ j₂ := by exact_mod_cast hj₁.trans hj₁₂
  have w603626 : 1 ≤ Real.exp (((j₂ : ℝ) + ρ) * h₀) :=
    Real.one_le_exp (by positivity)
  have w271128 : j₀ / 2 ≤ t := le_mul_of_one_le_right w226972.le w603626
  have w846707 : 0 ≤ t := by linarith
  have htS : S ^ 50 / 2 ≤ t := by linarith
  have htT : t ≤ T := htop
  have w944431 : 2 ≤ T := by norm_num at w806308; linarith
  have w743664 : T ^ 4 ≤ G := hR.w014980
  have w154330 : Real.log T ≤ ℓ := by
    have h1 : Real.log (T ^ 4) ≤ Real.log G := Real.log_le_log (by positivity) w743664
    rw [Real.log_pow] at h1
    have h2 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have := hR.w911401
    push_cast at h1
    linarith
  have w354585 : ((j₂ : ℝ) + ρ) * h₀ ≤ ℓ := by
    have h1 : Real.exp (((j₂ : ℝ) + ρ) * h₀) ≤ T :=
      calc Real.exp (((j₂ : ℝ) + ρ) * h₀) ≤ j₀ / 2 * Real.exp (((j₂ : ℝ) + ρ) * h₀) :=
            le_mul_of_one_le_left (Real.exp_pos _).le w677238
        _ ≤ T := htT
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith
  have hD0 : (0 : ℝ) ≤ (((j₂ - j₁ : ℤ) : ℝ)) := by exact_mod_cast sub_nonneg.mpr hj₁₂
  have w348618 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ ℓ * (m : ℝ) ^ 40 := by
    have h1 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ (j₂ : ℝ) + ρ := by
      push_cast
      have : (0 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
      have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
      linarith
    calc (((j₂ - j₁ : ℤ) : ℝ)) ≤ (j₂ : ℝ) + ρ := h1
      _ = ((j₂ : ℝ) + ρ) * h₀ * (m : ℝ) ^ 40 := by rw [hh₀, inv_mul_cancel_right₀ w661522.ne']
      _ ≤ ℓ * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right w354585 w661522.le
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra w713276
    rw [Finset.not_nonempty_iff_eq_empty] at w713276
    have := ω.w654244
    rw [w713276, Finset.sum_empty] at this
    norm_num at this
  have w223238 := hR.thin
  have hTS : 1 ≤ T * S := one_le_mul_of_one_le_of_one_le (by linarith) hS1
  have w127033 : S ^ (c + 50) ≤ (T * S) ^ (c + 50) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)) _
  have w417589 : (T * S) ^ (c + 50) ≤ (Y : ℝ) := hR.w024252
  have w722820 : (1 : ℝ) ≤ Y := by linarith
  have w768970 : ∀ P ∈ ω.S, (Y : ℝ) < P ∧ (P : ℝ) ≤ 2 * Y := by
    intro P hP
    obtain ⟨h1, h2⟩ := w223238 P hP
    refine ⟨by exact_mod_cast h1, h2.trans ?_⟩
    have : (S ^ (c + 50))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w699330
    calc (Y : ℝ) * (1 + (S ^ (c + 50))⁻¹) ≤ Y * (1 + 1) := by gcongr
      _ = 2 * Y := by ring
  have w146394 : Real.log Y ≤ ℓ :=
    (Real.log_le_log (by linarith) (w768970 P₀ hP₀).1.le).trans (hR.w278835 P₀ hP₀)
  obtain ⟨w407423, w142431⟩ := w886819
  have w715305 : (Y : ℝ) * (T * S) ^ (c + 50) ≤ q := by
    have := w407423 P₀ hP₀
    rw [pow_one] at this
    exact (mul_le_mul_of_nonneg_right (w768970 P₀ hP₀).1.le (by positivity)).trans this
  have w094685 : (1 : ℝ) ≤ q := (one_le_mul_of_one_le_of_one_le w722820 (one_le_pow₀ hTS)).trans w715305
  have w563214 : 0 ≤ Real.log q := Real.log_nonneg w094685
  have w224482 : 4 * S ^ 20 ≤ (T * S) ^ (c + 50) :=
    calc 4 * S ^ 20 ≤ S * S ^ 20 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = S ^ 21 := by ring
      _ ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
      _ ≤ (T * S) ^ (c + 50) := w127033
  have w158248 : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ 1 * S ^ 20 ≤ q := by
    intro P hP
    have h1 := w407423 P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    rw [pow_one] at h1 ⊢
    calc 4 * (P : ℝ) * S ^ 20 = P * (4 * S ^ 20) := by ring
      _ ≤ P * (T * S) ^ (c + 50) := mul_le_mul_of_nonneg_left w224482 hP0
      _ ≤ q := h1
  obtain ⟨w121573, D₁, w831166, w731726, w904699⟩ := w994280.w820414 (q := q) (h := h) w094685 hS1 (by linarith) w702144 w812004
  set q₁ : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * h) with hq₁
  have : NeZero q₁ := ⟨by
    intro h0
    have : (q₁ : ℝ) = 0 := by exact_mod_cast h0
    linarith⟩
  set z : ℝ := Real.log q₁ with hz
  have w333658 : 0 ≤ z := by rw [w904699]; linarith
  have w633831 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) w364097 2
    calc (m : ℝ) * ℓ ^ 2 ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this hm0.le
      _ = (m : ℝ) ^ 3 := by ring
  have hz2 : z ≤ 2 * (m : ℝ) ^ 3 := by
    rw [w904699]
    have : 420 * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) w364097 2
      calc 420 * ℓ ^ 2 ≤ 420 * (m : ℝ) ^ 2 := by linarith
        _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (m : ℝ) ^ 3 := by ring
    linarith
  have w621600 : 2 * (m : ℝ) ^ 3 ≤ S := by
    calc 2 * (m : ℝ) ^ 3 ≤ m * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := w459427
  have hd : (Fintype.card w.D : ℝ) ≤ m := (w.w284840).trans (w333706.2.2.trans w364097)
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have w441784 : (Fintype.card w.D : ℝ) * z ≤ S := by
    have h1 : (Fintype.card w.D : ℝ) * z ≤ m * (2 * (m : ℝ) ^ 3) :=
      mul_le_mul hd hz2 w333658 hm0.le
    have h2 : (m : ℝ) * (2 * (m : ℝ) ^ 3) ≤ (m : ℝ) ^ 400 := by
      have h5 : (m : ℝ) * (2 * (m : ℝ) ^ 3) ≤ (m : ℝ) ^ 5 := by
        have : (2 : ℝ) * (m : ℝ) ^ 4 ≤ m * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith [this]
      exact h5.trans (pow_le_pow_right₀ hm1 (by norm_num))
    linarith
  have w877104 : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    (mul_le_mul_of_nonneg_left w142431 w579870).trans w333706.v582706
  have w716695 : w.w323743 ω S 1 (fun _ : Unit => q₁) := fun _ =>
    ⟨w441784, fun P hP => (w158248 P hP).trans w121573⟩
  have w604799 : w.w323743 ω S 1 (fun _ : Fin (2 ^ h) => q) := fun _ =>
    ⟨w877104, w158248⟩
  obtain ⟨b, w743982, w978234, w435326, w657298⟩ := w994280.w972812 w722820 hS hℓ w146394 w702144
  have : NeZero b := ⟨w743982.ne'⟩
  have w052579 : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b := by
    intro P hP
    have h1 := (w768970 P hP).2
    calc 8 * (P : ℝ) * S ^ 21 ≤ 8 * (2 * Y) * S ^ 21 := by gcongr
      _ = 16 * Y * S ^ 21 := by ring
      _ ≤ b := w978234
  have w113303 : b ≤ q₁ := by
    have h1 : (2 : ℝ) ^ 25 * S ^ 21 ≤ (T * S) ^ (c + 50) := by
      have h4 : (100 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS 4
      calc (2 : ℝ) ^ 25 * S ^ 21 ≤ S ^ 4 * S ^ 21 :=
            mul_le_mul_of_nonneg_right (by norm_num at h4 ⊢; linarith) (by positivity)
        _ = S ^ 25 := by ring
        _ ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
        _ ≤ (T * S) ^ (c + 50) := w127033
    have h2 : (b : ℝ) ≤ q₁ :=
      calc (b : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 := w435326
        _ = Y * (2 ^ 25 * S ^ 21) := by ring
        _ ≤ Y * (T * S) ^ (c + 50) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ q := w715305
        _ ≤ q₁ := w121573
    exact_mod_cast h2
  have w348666 : 0 < h₀ := by positivity
  have w476452 : h₀ ≤ (1 / 20) ^ 2 / 100 := by
    calc h₀ ≤ ((10 : ℝ) ^ 6)⁻¹ := inv_anti₀ (by norm_num) (hm.trans (le_self_pow₀ hm1 (by norm_num)))
      _ ≤ (1 / 20) ^ 2 / 100 := by norm_num
  have w147088 : (200 * ℓ) ^ c ≤ S ^ ((1 : ℝ) / 4) := by
    apply w994280.w300367 (by positivity)
    calc ((200 * ℓ) ^ c) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) w169742 4
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := w459427
  have w868476 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S := by
    rw [Real.le_sqrt hD0 (by linarith)]
    have : ℓ * (m : ℝ) ^ 40 ≤ (m : ℝ) ^ 41 :=
      calc ℓ * (m : ℝ) ^ 40 ≤ m * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right w364097 w661522.le
        _ = (m : ℝ) ^ 41 := by ring
    calc (((j₂ - j₁ : ℤ) : ℝ)) ^ 2 ≤ ((m : ℝ) ^ 41) ^ 2 := pow_le_pow_left₀ hD0 (w348618.trans this) 2
      _ = (m : ℝ) ^ 82 := by ring
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := w459427
  have hSc : S ^ c ≤ j₀ / 2 * Real.exp (j₁ * h₀) := by
    have h1 : 1 ≤ Real.exp (j₁ * h₀) := Real.one_le_exp (by
      have : (0 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
      positivity)
    have h2 : S ^ c * 2 ≤ S ^ (c + 50) := by
      rw [pow_add]
      have : (2 : ℝ) ≤ S ^ 50 := by norm_num at w806308; linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    calc S ^ c ≤ j₀ / 2 := by linarith
      _ ≤ j₀ / 2 * Real.exp (j₁ * h₀) := le_mul_of_one_le_right w226972.le h1
  have htY : t ^ c ≤ (Y : ℝ) :=
    (pow_le_pow_left₀ w846707 (htT.trans (le_mul_of_one_le_right (by linarith) hS1)) c).trans
      ((pow_le_pow_right₀ hTS (by omega)).trans w417589)
  have w449538 : t ^ 4 ≤ G := (pow_le_pow_left₀ w846707 htT 4).trans w743664
  have w503192 : ω.v804745 (t ^ c) (Real.exp (200 * ℓ)) := by
    intro P hP
    refine ⟨htY.trans (w768970 P hP).1.le, ?_⟩
    have w094430 : (0 : ℝ) < P := by have := (w768970 P hP).1; linarith
    rw [← Real.log_le_iff_le_exp w094430]
    have := hR.w278835 P hP
    linarith
  have w375492 : w.w183439 ω Y (S ^ c)⁻¹ :=
    w178017.w183439.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) w333706.2.1
  have w055033 : z ≤ S ^ ((1 : ℝ) / 4) := by
    apply w994280.w300367 w333658
    calc z ^ 4 ≤ (2 * (m : ℝ) ^ 3) ^ 4 := pow_le_pow_left₀ w333658 hz2 4
      _ = 16 * (m : ℝ) ^ 12 := by ring
      _ ≤ (m : ℝ) ^ 400 := by
          have : (m : ℝ) ^ 16 ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
          have w306891 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hm 4
            norm_num at this ⊢; linarith
          have : (16 : ℝ) * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 16 :=
            calc (16 : ℝ) * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 12 :=
                  mul_le_mul_of_nonneg_right w306891 (by positivity)
              _ = (m : ℝ) ^ 16 := by ring
          linarith
      _ ≤ S := w459427
  have w912974 : w.w809109 ≤ 200 * ℓ := by linarith [w333706.2.2]
  have w220554 := hc w ω β S G (200 * ℓ) (1 / 20) h₀ (j₀ / 2) z Y b q₁ j₁ j₂ hreg w912974 (by linarith)
    (w702144.trans (by linarith)) (hR.w911401.trans (by linarith)) w147088 (by norm_num) (by norm_num)
    (by rw [one_div_one_div]; linarith) w348666 w476452 hlt w868476 w226972 hSc htY w449538 w503192 w375492 w052579 w657298 w716695 w113303 le_rfl w055033
  have hmem := w994280.w741152 (β := j₀ / 2) w831488 w348666 w476452 j₁ j₂
  have hIS := w994280.w253163 w831488 w348666 w476452 w226972 j₁ j₂
  obtain ⟨hst, w508644⟩ := w994280.w107348 (β := j₀ / 2) w831488 w348666 w476452 j₁ j₂
  have w532384 : ∀ P ∈ ω.S, w849085 1 ((fun (_ : Nat.Primes) => w710744 fun μ => (φ μ).toNNReal) P) :=
    fun _ _ => hst
  have hΘ : ∀ P ∈ ω.S, ∀ n μ, (((fun (_ : Nat.Primes) => w710744 fun μ => (φ μ).toNNReal) P n μ : ℝ≥0) : ℝ) ≤ 1 :=
    fun _ _ => w508644
  have hA : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply w994280.w300367 (by positivity)
    calc ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hR.w349825 4
      _ = 16 * (m : ℝ) ^ 24 := by ring
      _ ≤ (m : ℝ) ^ 400 := by
          have : (m : ℝ) ^ 28 ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
          have w306891 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hm 4
            norm_num at this ⊢; linarith
          have : (16 : ℝ) * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 28 :=
            calc (16 : ℝ) * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 24 :=
                  mul_le_mul_of_nonneg_right w306891 (by positivity)
              _ = (m : ℝ) ^ 28 := by ring
          linarith
      _ ≤ S := w459427
  have w437587 : (0 : ℝ) ≤ (200 * ℓ) ^ c := by positivity
  have w032394 := w994280.w334701 (h := h) hm w459427 w364097 w437587 w169742 hD0 w348618 hR.w349825 w812004
  have w323166 : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm1)
  have w729437 : 0 ≤ 1 / S := by positivity
  have w912953 := w994280.w162687 (h := h) (Λ := (200 * ℓ) ^ c) hm w351207 hS hR.w219248.2.1 w944431 w743664 hIS.1 hIS.2 htT w333658 hz2 w437587 w169742
    w364097 w812004
  have w204975 := w130911 w hreg hA le_rfl hS1 rfl w604799 w716695 w532384 hΘ w912953
    (by rw [div_one] at w032394; linarith) w220554
  rw [← w994280.w354956 (φ := φ) (fun μ => (hmem μ).1)]
  refine w204975.v319936 ?_ ?_
  · rw [div_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_add]
    exact w994280.w176768 hm w351207 hS hℓ w364097 htS hIS.1 hIS.2 w904699 w731726 hz2
      (one_le_pow₀ w831488) (pow_le_pow_right₀ w831488 (by norm_num)) w812004
  · exact w032394

end w883580.Field.v690086
