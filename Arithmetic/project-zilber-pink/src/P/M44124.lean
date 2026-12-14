module
public import P.M92276
public import P.M53884
public import P.M55214
public import P.M42796
public import P.M06917
public import P.M94669

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w720855
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem w595992 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.v753664 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.v753664 ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

private theorem w512110 {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) :
    x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

private theorem w304907 {b : ℕ} {S w046264 : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ w046264)
    (hlb : Real.log b ≤ 30 * w046264) (w604852 : Real.log S ≤ w046264) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * w046264 := by
  have w264161 : 1 ≤ S ^ 20 := one_le_pow₀ hS
  have hcpos : (0 : ℝ) < ⌈S ^ 20⌉₊ := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by linarith)
    exact_mod_cast this
  have w055743 : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb
  have hceil : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S ^ 20)
    linarith
  push_cast
  rw [Real.log_mul (pow_ne_zero 6 w055743) hcpos.ne', Real.log_pow]
  have h2 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log 2 + 20 * Real.log S := by
    calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log hcpos hceil
      _ = Real.log 2 + 20 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have w667311 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  push_cast
  linarith

private theorem w584516 (η : ℝ) (l : ℝ) :
    (fun μ => (w054048 η (μ / l)).toNNReal) = fun μ => w002557 η (μ / l) := by
  funext μ
  simp only [w002557, w578153, w054048]
  rw [max_comm]

theorem w564259 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : w932320 L) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ (w : w178017 L) (ω : v052466) (β : L ≃ₐ[ℚ] L) (S G w046264 η l a : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q],
    w.w913560 ω S G → w.w809109 ≤ w046264 → 100 ≤ w046264 → Real.log S ≤ w046264 → Real.log G ≤ w046264 → w046264 ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ w046264 → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.v804745 (a ^ c) (Real.exp w046264) → w.w183439 ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * w046264 →
    w.w323743 ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => w913031 w046264 (w002557 η) (μ / l)) β
      (fun _ => q) (l * (∫ x, (w913031 w046264 (w002557 η) x : ℝ)) * Real.log q + l * w046264 ^ c₁) (w046264 ^ c₁ / S) := by
  obtain ⟨w593578, w351247⟩ := hP
  obtain ⟨w908345, w226034⟩ := w757103 L (3 * w593578)
  obtain ⟨w591178, hchain⟩ := w097265 L (w908345 + 3)
  refine ⟨w593578 + w908345 + w591178 + 60, ?_⟩
  intro c hc w ω β S G w046264 η l a Y b q _ _ hreg w916902 hL w604852 w726199 hLc hη w018422 w265395 w285604 hla w956776 haG hW hT w523364 hlb w604799 hbq hlq
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have w831488 : (1 : ℝ) ≤ w046264 := by linarith
  have w860387 : w593578 ≤ c := by omega
  have w251034 : w908345 ≤ c := by omega
  have w772902 : w591178 ≤ c := by omega
  have w755268 : 60 ≤ c := by omega
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have hL2 : w046264 ^ 2 ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ w831488 (by omega : 2 ≤ c)).trans hLc
  have w229907 : w046264 ^ 4 ≤ √S := by
    have h0 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : (S ^ (1 / 4 : ℝ)) ^ 2 = √S := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    calc w046264 ^ 4 = (w046264 ^ 2) ^ 2 := by ring
      _ ≤ (S ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
      _ = √S := h1
  have w257914 : (10000 : ℝ) ≤ w046264 ^ 2 := by
    calc (10000 : ℝ) = 100 * 100 := by norm_num
      _ ≤ w046264 * w046264 := mul_le_mul hL hL (by norm_num) (by linarith)
      _ = w046264 ^ 2 := by ring
  have w643367 : 10000 * w046264 ≤ w046264 ^ 3 := by
    have : w046264 ^ 3 = w046264 ^ 2 * w046264 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right w257914 (by linarith)
  have w422107 : 1000000 * w046264 ≤ w046264 ^ 4 := by
    calc 1000000 * w046264 = (10000 * w046264) * 100 := by ring
      _ ≤ w046264 ^ 3 * w046264 := mul_le_mul w643367 hL (by norm_num) (by positivity)
      _ = w046264 ^ 4 := by ring
  have w977415 : 100 * (250 * w046264) ≤ √S := by linarith
  have w147088 : w046264 ^ 4 ≤ S := by
    have h2 : √S ≤ S := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have := mul_le_mul_of_nonneg_left hS1 (by linarith : (0 : ℝ) ≤ S)
      linarith
    exact w229907.trans h2
  have w851775 : 250 * w046264 ≤ S := by linarith
  have w579870 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by positivity
  have hd : (Fintype.card w.D : ℝ) ≤ w046264 := w.w284840.trans w916902
  have w702709 : w046264 * (250 * w046264) ≤ S := by
    have e : w046264 ^ 4 = w046264 ^ 2 * w046264 ^ 2 := by ring
    nlinarith [w257914, w147088]
  have w317364 : ∀ x : ℝ, x ≤ 250 * w046264 → (Fintype.card w.D : ℝ) * x ≤ S := fun x hx =>
    (mul_le_mul_of_nonneg_left hx w579870).trans ((mul_le_mul_of_nonneg_right hd (by linarith)).trans w702709)
  have w525613 : w046264 ^ w908345 ≤ S := (pow_le_pow_right₀ w831488 w251034).trans (hLc.trans hq4)
  have w209352 : w046264 ^ w591178 ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ w831488 w772902).trans hLc
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have w951782 : (100 : ℝ) ≤ l := by linarith
  have w239942 : (1 : ℝ) ≤ l := by linarith
  have w667311 : (2 : ℝ) ≤ l := by linarith
  have w327424 : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 w755268).trans w285604
  have w413531 : S ^ w593578 ≤ l := (pow_le_pow_right₀ hS1 w860387).trans w285604
  have w726199 : ∀ k, k ≤ 4 → l ^ k ≤ G := fun k hk => (w512110 w239942 hla hk).trans haG
  have w108215 : l ^ w593578 ≤ (Y : ℝ) := (w512110 w239942 hla w860387).trans w956776
  have w325611 : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) ∧ 2 * l ≤ (P : ℝ) ∧ l ^ w593578 ≤ (P : ℝ) ∧ Real.log P ≤ w046264 ∧
      (P : ℝ) ≤ Real.exp w046264 := by
    intro P hP
    obtain ⟨h1, h2⟩ := hW P hP
    have w119712 : l ^ 2 ≤ (P : ℝ) := (w512110 w239942 hla (by omega : 2 ≤ c)).trans h1
    have w094430 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have w126279 : 2 * l ≤ l * l := mul_le_mul_of_nonneg_right w667311 (by linarith)
    refine ⟨w119712, by linarith [w126279, show l ^ 2 = l * l by ring], (w512110 w239942 hla w860387).trans h1, ?_, h2⟩
    calc Real.log P ≤ Real.log (Real.exp w046264) := Real.log_le_log w094430 h2
      _ = w046264 := Real.log_exp w046264
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne b)
  have w535042 : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have w091771 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
  have w998519 : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := by
    intro P hP
    have w094430 : (0 : ℝ) ≤ (P : ℝ) := by positivity
    have := w523364 P hP
    have : (P : ℝ) * S ^ 20 ≤ (P : ℝ) * S ^ 21 := mul_le_mul_of_nonneg_left w091771 w094430
    have : (0 : ℝ) ≤ (P : ℝ) * S ^ 21 := by positivity
    linarith
  have hceil : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hq₁ : b ^ 6 * ⌈S ^ 20⌉₊ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (NeZero.ne b)) (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))
  have : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨hq₁⟩
  have : NeZero (b ^ 6) := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  have w868462 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * w046264 := w304907 (NeZero.ne b) hS1 w831488 hlb w604852
  have w722016 : (Fintype.card w.D : ℝ) * Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ S := w317364 _ w868462
  have w716695 : w.w323743 ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := by
    intro _
    refine ⟨w722016, fun P hP => ?_⟩
    push_cast
    have := w998519 P hP
    have w353486 : (b : ℝ) ^ 6 ≤ (b : ℝ) ^ 6 * (⌈S ^ 20⌉₊ : ℝ) := le_mul_of_one_le_right (by positivity) hceil
    rw [pow_one]
    linarith
  have w089110 : w.w323743 ω S 1 (fun _ : Unit => b ^ 6) := by
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      exact w317364 _ (by linarith)
    · push_cast
      rw [pow_one]
      linarith [w998519 P hP]
  have w715732 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    intro P hP
    push_cast
    have w134757 : (7 : ℝ) ≤ (P : ℝ) := by exact_mod_cast ω.w899016 P hP
    have h1 := w523364 P hP
    have w924689 : (0 : ℝ) ≤ S ^ 21 := by positivity
    have h2 : 8 * S ^ 21 ≤ (b : ℝ) := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (P : ℝ)) (by positivity : (0 : ℝ) ≤ 8 * S ^ 21)
      linarith
    have h3 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) ≤ (b : ℝ) * b :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (b : ℝ) * b ≤ (b : ℝ) ^ 6 := by
      have : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
      linarith
    have h5 : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) := by
      have e1 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) = 64 * (P : ℝ) * S ^ 40 * S ^ 2 := by ring
      rw [e1]
      have w911673 : (10000 : ℝ) ≤ S ^ 2 := by
        calc (10000 : ℝ) = 100 * 100 := by norm_num
          _ ≤ S * S := mul_le_mul hS hS (by norm_num) (by linarith)
          _ = S ^ 2 := by ring
      have w572634 : (0 : ℝ) ≤ (P : ℝ) * S ^ 40 := by positivity
      have := mul_le_mul_of_nonneg_left w911673 w572634
      linarith
    linarith
  have hW' : ω.v804745 (l ^ w593578) (Real.exp (250 * w046264)) := fun P hP =>
    ⟨(w325611 P hP).2.2.1, (w325611 P hP).2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  have hT' : w.w183439 ω Y (S ^ w593578)⁻¹ :=
    w178017.w183439.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 w860387)) hT
  obtain ⟨U, w262958, w721042, hUI, w164510⟩ := w351247 w ω β S G (250 * w046264) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith) (by linarith)
    (by linarith) (by linarith) hW' hT' w977415 w413531
    (w726199 2 (by norm_num)) (w726199 3 (by norm_num)) (w726199 4 le_rfl) w108215 w716695 w868462
  have w011886 : ∀ P ∈ ω.S, Real.log P ≤ w046264 := fun P hP => (w325611 P hP).2.2.2.1
  have w976118 : 250 * w046264 ≤ w046264 ^ 3 := by linarith
  have w929724 : w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 U) β (fun _ => b ^ 6 * ⌈S ^ 20⌉₊)
      (l * w046264 ^ (3 * w593578)) (200 / S) := by
    refine w595992 w164510 ?_ le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) w976118 w593578
  have w214097 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ (P : ℝ) := fun P hP => ⟨ω.w899016 P hP, (w325611 P hP).2.1⟩
  have ht := w226034 w ω β S G w046264 l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg w916902 (by linarith) w604852 w011886 w525613
    (by linarith) w327424 (w726199 2 (by norm_num)) (w726199 4 le_rfl) w722016 hη w018422 w265395 w667311 w214097 w089110 w715732 rfl
    w262958 w721042 hUI w929724
  rw [w584516] at ht
  have w117014 : 0 < η := hη
  have ht' : w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => w002557 η (μ / l)) β
      (fun _ => b ^ 6) (l * w046264 ^ (w908345 + 3)) (w046264 ^ (w908345 + 3) / S) := by
    refine w595992 ht ?_ ?_
    · have w717807 : 0 ≤ l * w046264 ^ w908345 := by positivity
      calc l * w046264 ^ w908345 / η = (l * w046264 ^ w908345) * (1 / η) := by ring
        _ ≤ (l * w046264 ^ w908345) * w046264 := mul_le_mul_of_nonneg_left      w265395 w717807
        _ ≤ (l * w046264 ^ w908345) * w046264 ^ 3 := mul_le_mul_of_nonneg_left  (le_self_pow₀ w831488 (by norm_num)) w717807
        _ = l * w046264 ^ (w908345 + 3) := by ring
    · have hS0 : 0 < S := by linarith
      have h1 : 900 * (1 / η) ≤ w046264 ^ (w908345 + 3) := by
        have h2 : w046264 ^ 3 ≤ w046264 ^ (w908345 + 3) := pow_le_pow_right₀ w831488 (by omega)
        have h3 : 900 * (1 / η) ≤ 900 * w046264 := by linarith
        linarith
      calc 900 / (η * S) = 900 * (1 / η) / S := by field_simp
        _ ≤ w046264 ^ (w908345 + 3) / S := div_le_div_of_nonneg_right h1 hS0.le
  have hc := hchain w ω β S G w046264 l b (w002557 η) hreg w916902 hL w604852 w011886 w209352 w327424 (w726199 2 (by norm_num))
    (fun P hP => (w325611 P hP).1) (w858260 η) (w747246 hη)
    (fun x hx => w597464 hη w018422 x hx) (fun x hx => w309087 hη w018422 w667311 x hx) w523364 hlb ht' q w604799
    hbq hlq
  refine w595992 hc ?_ ?_
  · have : l * w046264 ^ w591178 ≤ l * w046264 ^ (w593578 + w908345 + w591178 + 60) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w831488 (by omega)) (by linarith)
    linarith
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ w831488 (by omega)) (by linarith)

end w883580.Field.v690086.w720855
