module
public import P.M92276
public import P.M53884
public import P.M42796
public import P.M94669
public import P.M52401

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

theorem w178017.v753664.v319936 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.v753664 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.v753664 ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, w029106, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, w029106, hfe.trans he, hf⟩

set_option maxHeartbeats 800000 in
theorem w564259 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : w932320 L) :
    ∃ c : ℕ, ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (S G w046264 η l a : ℝ) (Y b q : ℕ) [NeZero b] [NeZero q],
    w.w913560 ω S G → w.w809109 ≤ w046264 → 100 ≤ w046264 → Real.log S ≤ w046264 → Real.log G ≤ w046264 → w046264 ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ w046264 → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.v804745 (a ^ c) (Real.exp w046264) → w.w183439 ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * w046264 →
    w.w323743 ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => w913031 w046264 (w002557 η) (μ / l)) β
      (fun _ => q) (l * (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) * Real.log q + l * w046264 ^ c) (w046264 ^ c / S) := by
  obtain ⟨c₁, hc₁⟩ := hP
  obtain ⟨c₂, hc₂⟩ := w757103 L (3 * c₁)
  obtain ⟨c₃, hc₃⟩ := w097265 L (c₂ + 3)
  refine ⟨c₁ + c₂ + c₃ + 60, ?_⟩
  intro w ω β S G w046264 η l a Y b q _ _ hreg w916902 hL w147088 w406982 hLc w458178 hη w265395 w285604 hla w956776 haG hW hT hb hlb hq hbq hlq
  set c := c₁ + c₂ + c₃ + 60 with w839225
  have w088852 : 100 ≤ S := hreg.1.1
  have hd : (Fintype.card w.D : ℝ) ≤ w046264 := w.w284840.trans w916902
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have w831488 : 1 ≤ w046264 := by linarith
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have w951782 : 100 ≤ l := by linarith
  have w239942 : 1 ≤ l := by linarith
  have w350689 : 1 ≤ a := w239942.trans hla
  have w229907 : w046264 ^ 4 ≤ S := w695140 (by omega) hL hS0 hLc
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have w423175 : S ^ (1 / 4 : ℝ) ≤ √S := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have w846967 : ∀ m : ℕ, m ≤ c → w046264 ^ m ≤ w046264 ^ c := fun m hm => pow_le_pow_right₀ w831488 hm
  have w851775 : 250 * w046264 ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
  have hPa : ∀ P ∈ ω.S, a ^ c ≤ (P : ℝ) := fun P hP => (hW P hP).1
  have w387655 : ∀ P ∈ ω.S, Real.log P ≤ w046264 := fun P hP => by
    have hpos : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) (hPa P hP)
    exact (Real.log_le_iff_le_exp hpos).2 (hW P hP).2
  have w158765 : a ^ 2 ≤ a ^ c := pow_le_pow_right₀ w350689 (by omega)
  have w646323 : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) := fun P hP =>
    (pow_le_pow_left₀ (by linarith) hla 2).trans (w158765.trans (hPa P hP))
  have w778855 : ∀ P ∈ ω.S, 2 * l ≤ (P : ℝ) := fun P hP => by nlinarith [w646323 P hP]
  have w134757 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P := fun P hP => by
    refine ⟨?_, w778855 P hP⟩
    have : (7 : ℝ) ≤ P := by linarith [w778855 P hP]
    exact_mod_cast this
  have w688451 : l ^ 2 ≤ G := (w068040 w239942 hla (by norm_num)).trans haG
  have w626430 : l ^ 3 ≤ G := (w068040 w239942 hla (by norm_num)).trans haG
  have w394784 : l ^ 4 ≤ G := (pow_le_pow_left₀ (by linarith) hla 4).trans haG
  have w327424 : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 (by omega)).trans w285604
  have w055743 : b ≠ 0 := NeZero.ne b
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr w055743
  have w031357 : ⌈S ^ 20⌉₊ ≠ 0 := by
    intro h0; rw [Nat.ceil_eq_zero] at h0; have : (0 : ℝ) < S ^ 20 := by positivity
    linarith
  haveI : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨Nat.mul_ne_zero (pow_ne_zero 6 w055743) w031357⟩
  haveI : NeZero (b ^ 6) := ⟨pow_ne_zero 6 w055743⟩
  have w360148 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * w046264 := w154249 w055743 hS1 w831488 hlb w147088
  have w535042 : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
  have hPb : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := fun P hP => by
    have h := hb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have w598726 : w046264 * (250 * w046264) ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 2]
  have w716695 : w.w323743 ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · calc (Fintype.card w.D : ℝ) * Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ (Fintype.card w.D : ℝ) * (250 * w046264) :=
            mul_le_mul_of_nonneg_left w360148 w579870
        _ ≤ w046264 * (250 * w046264) := mul_le_mul_of_nonneg_right hd (by linarith)
        _ ≤ S := w598726
    have hc : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    have h1 := hPb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    rw [pow_one]
    calc 4 * (P : ℝ) * S ^ 20 ≤ b := h1
      _ ≤ (b : ℝ) ^ 6 := w535042
      _ = (b : ℝ) ^ 6 * 1 := (mul_one _).symm
      _ ≤ (b : ℝ) ^ 6 * ⌈S ^ 20⌉₊ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (one_le_pow₀ hS1).trans hc
  have hT₁ : w.w183439 ω Y (S ^ c₁)⁻¹ :=
    w178017.w183439.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) hT
  have hW₁ : ω.v804745 (l ^ c₁) (Real.exp (250 * w046264)) := fun P hP => by
    refine ⟨(w068040 w239942 hla (by omega)).trans (hW P hP).1, (hW P hP).2.trans ?_⟩
    exact Real.exp_le_exp.2 (by linarith)
  have hsq : 100 * (250 * w046264) ≤ √S := by
    have h4 : w046264 ^ 4 ≤ w046264 ^ c := w846967 4 (by omega)
    have h3 : 25000 * w046264 ≤ w046264 ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
    linarith [hLc.trans w423175]
  obtain ⟨U, w262958, w721042, w819670, w340323⟩ := hc₁ w ω β S G (250 * w046264) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith) (by linarith)
    (by linarith) (by linarith) hW₁ hT₁ hsq ((pow_le_pow_right₀ hS1 (by omega)).trans w285604) w688451 w626430 w394784
    ((w068040 w239942 hla (by omega)).trans w956776) w716695 w360148
  have w011334 : (250 * w046264) ^ c₁ ≤ w046264 ^ (3 * c₁) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    have w257914 : (100 : ℝ) * 100 ≤ w046264 * w046264 := mul_le_mul hL hL (by norm_num) (by linarith)
    calc 250 * w046264 ≤ (w046264 * w046264) * w046264 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = w046264 ^ 3 := by ring
  have w324669 := w340323.v319936 (mul_le_mul_of_nonneg_left w011334 (by linarith)) le_rfl
  have w089110 : w.w323743 ω S 1 (fun _ : Unit => b ^ 6) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      have w911673 : (Fintype.card w.D : ℝ) * (6 * Real.log b) ≤ (Fintype.card w.D : ℝ) * (250 * w046264) :=
        mul_le_mul_of_nonneg_left (by linarith) w579870
      have h7 : (Fintype.card w.D : ℝ) * (250 * w046264) ≤ w046264 * (250 * w046264) := mul_le_mul_of_nonneg_right hd (by linarith)
      linarith
    · push_cast; rw [pow_one]; exact (hPb P hP).trans w535042
  have w715732 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ (b ^ 6 : ℕ) := fun P hP => by
    have h := hb P hP
    have hP1 : (1 : ℝ) ≤ P := by linarith [w778855 P hP]
    have w917417 : (8 * (P : ℝ) * S ^ 21) ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have w654217 : S ^ 40 * S ^ 2 = S ^ 42 := by ring
    have : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) ^ 2 := by
      have w962639 : (100 : ℝ) ≤ S ^ 2 := (by norm_num : (100 : ℝ) ≤ 100 ^ 2).trans (pow_le_pow_left₀ (by norm_num) w088852 2)
      have w572634 : 0 ≤ (P : ℝ) * S ^ 40 := by positivity
      have w062919 : (100 : ℝ) ≤ 64 * (P : ℝ) * S ^ 2 := by
        have : S ^ 2 ≤ (P : ℝ) * S ^ 2 := le_mul_of_one_le_left (by positivity) hP1
        linarith
      have key : (8 * (P : ℝ) * S ^ 21) ^ 2 - 100 * (P : ℝ) * S ^ 40 =
          ((P : ℝ) * S ^ 40) * (64 * (P : ℝ) * S ^ 2 - 100) := by ring
      have : 0 ≤ ((P : ℝ) * S ^ 40) * (64 * (P : ℝ) * S ^ 2 - 100) := mul_nonneg w572634 (by linarith)
      linarith
    push_cast
    linarith
  have w136580 : 100 * w046264 ≤ √S := by
    have h1 : 100 * w046264 ≤ w046264 ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL (by linarith)
    linarith [w846967 2 (by omega), hLc, w423175]
  have w086919 := hc₂ w ω β S G w046264 l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg w916902 (by linarith) w147088 w387655
    ((w846967 c₂ (by omega)).trans (hLc.trans hq4)) w136580
    w327424 w688451 w394784 (w716695 ()).1 w458178 hη w265395 (by linarith) w134757 w089110 w715732 (by push_cast; ring) w262958 w721042 w819670 w324669
  have w990265 : (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => (w054048 η (μ / l)).toNNReal) =
      (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => w002557 η (μ / l)) := by
    funext P u
    congr 1
    funext μ
    simp only [w002557, w578153, w054048]
    rw [max_comm]
  rw [w990265] at w086919
  have w852081 := w086919.v319936 (w406437 (le_trans zero_le_one w239942) w831488 w458178 w265395 c₂)
    (w996431 (lt_of_lt_of_le one_pos hS1) hL w458178 w265395 c₂)
  have w696288 := hc₃ w ω β S G w046264 l b (w002557 η) hreg w916902 hL w147088 w387655 (w846967 c₃ (by omega) |>.trans hLc) w327424 w688451
    w646323 (w858260 η) (w747246 w458178) (fun x hx => w597464 w458178 hη x hx)
    (w309087 w458178 hη (by linarith)) hb hlb w852081 q hq hbq hlq
  refine w696288.v319936 ?_ ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (w846967 c₃ (by omega)) (le_trans zero_le_one w239942))
  · exact div_le_div_of_nonneg_right (w846967 c₃ (by omega)) hS0

end w883580.Field.v690086
