import P.M06135
import P.M35846
import P.M56065
import P.M10022
import P.M45247

set_option autoImplicit false

noncomputable section
namespace w299695.G
open w810138 w810138.N Matrix

theorem w470592 (k x : ℕ) : w731930 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, w835149, pow_add]
    have h1 : 2 ^ w731930 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ w731930 k x = z at h1 ⊢
    omega

theorem w671346 {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, w781078]
    refine (w470592 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem w988549 (g : ℕ) : 65536 + g ≤ ack 5 (g + 14) := by
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) le_rfl)
  have h3 := g.lt_two_pow_self
  rw [ack_three, add_assoc, pow_add]
  generalize 2 ^ g = y at h3 ⊢
  omega

theorem w531677 (l1 : v804937) (w079641 : v972529) (w367541 : w468798.w153466) (w896944 : w468798.w709517) (w823203 : w468798.w561525) (conn : w468798.w911734) (w584494 : w468798.w998285)
    (p1 : w250134.w047994) : w101002 := by
  intro g M hM hd
  obtain ⟨w418967, hbase, hconj, w240261, hrel⟩ := v417229
  obtain ⟨R, hR, hg, hA⟩ : ∃ R, w524132 R ∧ g ≤ R ∧ E 4 R ≤ ack 5 (g + 99) := ⟨65536 + g, Nat.le_add_right _ _,
    Nat.le_add_left _ _, (w671346 (w988549 g) 4).trans (ack_le_ack le_rfl (by omega))⟩
  have w269440 : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M := fun a h0 h => (Nat.dvd_factorial h0 (h.trans hA)).trans hd
  have w627551 : E 4 R ≤ M := hA.trans ((Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd))
  have bM : w524132 M := (hR.E 4).mono w627551
  have w285131 : g ≤ M := (w718892 4 hg).trans w627551
  have w575353 := w546157 g
  have r1 := w517979 hR hg
  have w224354 : v040221 g ≤ M := le_trans (by omega) ((up r1).trans w627551)
  have w187344 : ∀ n, n ≤ E 1 R → w023402 g n * w969275 g ∣ M := fun n hn => w269440 _ (Nat.mul_pos (w856901 g n) (w931955 g))
    (up (j := 2) (w579519 1 1 R ▸ w580827 (hR.E 1) (w718892 1 hg) (by omega) hn))
  obtain ⟨w485701, w747348, w685942⟩ := hbase g (v040221 g) M w575353 hM ((dvd_mul_right _ _).trans (w187344 _ (by omega)))
  obtain ⟨-, w709898, -⟩ := hbase g (8 * v040221 g) M (by omega) hM ((dvd_mul_right _ _).trans (w187344 _ r1))
  have c0 : (0 : ℝ) < 1 / v040221 g := by positivity
  rw [show (1 : ℝ) / ((8 * v040221 g : ℕ) : ℝ) = 1 / v040221 g / 8 by push_cast; ring] at w709898
  have hL : w816164 g M (w102747 g M) := ⟨hM, w485701, _, _, _, by positivity, by linarith, by positivity,
    fun τ hτ => ((w418967 g).1 τ hτ).imp fun γ h => (w418967 g).2 _ h, w671528 g _ c0, w709898⟩
  have s1 := (w240261 g).2 M hM (w269440 _ (w240261 g).1 (w873496 w503045 hR hg (v764192 hR)))
  have s2 := w813017 w503045 bM w285131 le_rfl (v764192 bM)
  have w087246 := (hrel g).2 M hM (w269440 _ (hrel g).1 (up (w527805 hR hg)))
  have w105579 : rel g M ≤ E 20 M := up (w687889 bM w285131 le_rfl)
  have e1 : v989340 g (v040221 g) ≤ E 20 M := up (w785350 bM w285131 w224354)
  have w624511 : w494734 w606751.size g M ≤ E 20 M := up s2.1
  have w886459 : w623747 w606751.size g ≤ E 20 M := up s2.2
  have h1 : M ≤ E 20 M := w633640 20 M
  have h2 : M ^ (2 * g) ≤ E 20 M := up (w671802 bM w285131 le_rfl).2
  generalize E 20 M = b at w105579 e1 w624511 w886459 h1 h2 ⊢
  generalize w494734 w606751.size g M = A at s1 w624511
  generalize w623747 w606751.size g = B at s1 w886459
  have e0 : (0 : ℝ) < v989340 g (v040221 g) := Nat.cast_pos.2 (by unfold v989340; positivity)
  have e2 : (v989340 g (v040221 g) : ℝ) ≤ b := Nat.cast_le.2 e1
  have w694113 : 1 / (b : ℝ) ≤ 1 / v989340 g (v040221 g) := one_div_le_one_div_of_le e0 e2
  refine ⟨(up (w671802 hR hg hg).1).trans w627551, ⟨h1, h2⟩, w269440 64 (by norm_num) (le_trans (by norm_num) (hR.E 4)), hL,
    w994896.w913776 l1 w079641 (fun L h h' => ?_) (hconj g) hM (w187344 1 (by omega)), w468798.w837534 w367541 w896944 w823203 conn w584494 hL,
    ⟨(w418967 g).1, (w418967 g).2, w224354.trans h1⟩, w747348, fun τ hτ => ?_, fun τ k _ c₀ y w456038 w475049 w303567 => ?_, fun c => ?_,
    fun e c => ?_⟩
  · obtain ⟨w456038, w475049, -⟩ := hbase g 1 L one_pos h h'
    rw [Nat.cast_one, div_one] at w475049
    exact ⟨w456038, _, w475049⟩
  · obtain ⟨⟨i, w456038⟩, w475049, w303567⟩ := w685942 τ hτ
    refine ⟨⟨i, w694113.trans w456038⟩, fun i => (w475049 i).trans e2, fun T hT => (w303567 T hT).trans ?_⟩
    exact mul_le_mul e2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right w694113
      (Finset.sum_nonneg fun i _ => c0.le.trans (hτ.2.1 i))))) (Real.exp_pos _).le (Nat.cast_nonneg _)
  · refine (s1 τ k c₀ y w456038 w475049 w303567).trans (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 w624511)
      (pow_le_pow_right₀ (Nat.one_le_cast.2 Module.finrank_pos) w886459) (by positivity) (Nat.cast_nonneg _)) ?_)
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)))
  · obtain ⟨P, p0, w603763, w165243⟩ := w087246.1 c
    exact ⟨P, p0, w603763.mono w105579 (pow_le_pow_right₀ one_le_two w105579), fun τ hτ s => w165243 s τ hτ⟩
  · obtain ⟨P, p0, w603763, w165243⟩ := w087246.2 e c
    have hi : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
    refine ⟨MvPolynomial.map (algebraMap ℤ ℂ) P, fun h => p0 (MvPolynomial.map_injective _ hi (h.trans (map_zero _).symm)),
      le_trans ?_ ((p1 _ P _ _ w603763).1.trans w105579), fun τ hτ s => ?_⟩
    · exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, w113447, ← det_transpose]
      exact w165243 s τ hτ

end w299695.G
