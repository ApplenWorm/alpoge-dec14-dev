module
public import P.M28411
public import P.M06917
public import P.M94669

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w178017.v753664.v319936 {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.v753664 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.v753664 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, w029106, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, w029106, hfe.trans he, hf⟩

theorem w068040 {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) : x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

theorem w995270 {S : ℝ} (hS : 0 ≤ S) : (S ^ (1 / 4 : ℝ)) ^ 4 = S := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

theorem w695140 {L S : ℝ} {c : ℕ} (hc : 1 ≤ c) (hL : 100 ≤ L) (hS : 0 ≤ S)
    (h : L ^ c ≤ S ^ (1 / 4 : ℝ)) : L ^ 4 ≤ S := by
  have h1 : L ≤ L ^ c := le_self_pow₀ (by linarith) (by omega)
  have h2 : L ≤ S ^ (1 / 4 : ℝ) := h1.trans h
  have h3 := pow_le_pow_left₀ (by linarith) h2 4
  rwa [w995270 hS] at h3

theorem w154249 {b : ℕ} {S L : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ L) (hlb : Real.log b ≤ 30 * L)
    (w604852 : Real.log S ≤ L) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := by
  have w264161 : 1 ≤ S ^ 20 := one_le_pow₀ hS
  have hc0 : (⌈S ^ 20⌉₊ : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ ⌈S ^ 20⌉₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
    linarith
  have w055743 : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb
  have hceil : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S ^ 20)
    linarith
  have hcpos : (0 : ℝ) < ⌈S ^ 20⌉₊ := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc0)
  push_cast
  rw [Real.log_mul (pow_ne_zero 6 w055743) hc0, Real.log_pow]
  have h2 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log 2 + 20 * Real.log S := by
    calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log hcpos hceil
      _ = Real.log 2 + 20 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have w667311 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have w911673 : ((6 : ℕ) : ℝ) = 6 := by norm_num
  rw [w911673]
  linarith

theorem w406437 {l L η : ℝ} (hl : 0 ≤ l) (hL : 1 ≤ L) (hη : 0 < η) (w794970 : 1 / η ≤ L) (c : ℕ) :
    l * L ^ c / η ≤ l * L ^ (c + 3) := by
  have h3 : L ≤ L ^ 3 := le_self_pow₀ hL (by norm_num)
  have h2 : 1 / η ≤ L ^ 3 := w794970.trans h3
  have hA : 0 ≤ l * L ^ c := mul_nonneg hl (by positivity)
  calc l * L ^ c / η = l * L ^ c * (1 / η) := by ring
    _ ≤ l * L ^ c * L ^ 3 := mul_le_mul_of_nonneg_left h2 hA
    _ = l * L ^ (c + 3) := by ring

theorem w996431 {S L η : ℝ} (hS : 0 < S) (hL : 100 ≤ L) (hη : 0 < η) (w794970 : 1 / η ≤ L) (c : ℕ) :
    900 / (η * S) ≤ L ^ (c + 3) / S := by
  have w831488 : 1 ≤ L := by linarith
  have w018422 : 1 ≤ L * η := by
    have := (div_le_iff₀ hη).1 w794970
    linarith
  have w257914 : (100 : ℝ) * 100 ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
  have w237901 : 900 ≤ L * L * (L * η) := by
    have : L * L * 1 ≤ L * L * (L * η) := mul_le_mul_of_nonneg_left w018422 (by positivity)
    linarith
  have hc : 1 ≤ L ^ c := one_le_pow₀ w831488
  have w036682 : 900 ≤ L ^ (c + 3) * η := by
    have : L * L * (L * η) = L ^ 3 * η := by ring
    have h3 : L ^ 3 * η ≤ L ^ c * L ^ 3 * η := by
      have : 0 ≤ L ^ 3 * η := by positivity
      nlinarith
    rw [pow_add]
    linarith
  rw [div_le_div_iff₀ (by positivity) hS]
  have := mul_le_mul_of_nonneg_right w036682 hS.le
  linarith

set_option maxHeartbeats 800000 in
theorem w564259 (hP : w932320) : ∃ c : ℕ, ∀ (w : w178017) (ω : v052466) (S G L η l a : ℝ) (Y b q : ℕ)
    [NeZero b] [NeZero q],
    w913560 ω S G → 100 ≤ L → Real.log S ≤ L → Real.log G ≤ L → L ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.v804745 (a ^ c) (Real.exp L) → ω.v820467 Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L →
    w323743 ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => w913031 L (w002557 η) (μ / l))
      (fun _ => q) (l * (∫ x, (w913031 L (w002557 η) x : ℝ)) * Real.log q + l * L ^ c) (L ^ c / S) := by
  obtain ⟨c₁, hc₁⟩ := hP
  obtain ⟨c₂, hc₂⟩ := w757103 (3 * c₁)
  obtain ⟨c₃, hc₃⟩ := w097265 (c₂ + 3)
  refine ⟨c₁ + c₂ + c₃ + 60, ?_⟩
  intro w ω S G L η l a Y b q _ _ hreg hL w147088 w406982 hLc w458178 hη w794970 w285604 hla w956776 haG hW hT hb hlb hq hbq hlq
  set c := c₁ + c₂ + c₃ + 60 with w839225
  have w088852 : 100 ≤ S := hreg.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have w831488 : 1 ≤ L := by linarith
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have w951782 : 100 ≤ l := by linarith
  have w239942 : 1 ≤ l := by linarith
  have w350689 : 1 ≤ a := w239942.trans hla
  have w229907 : L ^ 4 ≤ S := w695140 (by omega) hL hS0 hLc
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have w423175 : S ^ (1 / 4 : ℝ) ≤ √S := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have w846967 : ∀ m : ℕ, m ≤ c → L ^ m ≤ L ^ c := fun m hm => pow_le_pow_right₀ w831488 hm
  have w851775 : 250 * L ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
  have hPa : ∀ P ∈ ω.S, a ^ c ≤ (P : ℝ) := fun P hP => (hW P hP).1
  have w387655 : ∀ P ∈ ω.S, Real.log P ≤ L := fun P hP => by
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
  have w360148 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := w154249 w055743 hS1 w831488 hlb w147088
  have w535042 : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
  have hPb : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := fun P hP => by
    have h := hb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have w716695 : w323743 ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := fun _ => by
    refine ⟨w360148.trans w851775, fun P hP => ?_⟩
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
  have hT₁ : ω.v820467 Y (S ^ c₁)⁻¹ := fun P hP => by
    refine ⟨(hT P hP).1, (hT P hP).2.trans ?_⟩
    have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    have : (S ^ c)⁻¹ ≤ (S ^ c₁)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))
    nlinarith
  have hW₁ : ω.v804745 (l ^ c₁) (Real.exp (250 * L)) := fun P hP => by
    refine ⟨(w068040 w239942 hla (by omega)).trans (hW P hP).1, (hW P hP).2.trans ?_⟩
    exact Real.exp_le_exp.2 (by linarith)
  have hsq : 100 * (250 * L) ≤ √S := by
    have h4 : L ^ 4 ≤ L ^ c := w846967 4 (by omega)
    have h3 : 25000 * L ≤ L ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
    linarith [hLc.trans w423175]
  obtain ⟨U, w262958, w721042, w819670, w340323⟩ := hc₁ w ω S G (250 * L) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith)
    (by linarith) (by linarith) hW₁ hT₁ hsq ((pow_le_pow_right₀ hS1 (by omega)).trans w285604) w688451 w626430 w394784
    ((w068040 w239942 hla (by omega)).trans w956776) w716695 w360148
  have w011334 : (250 * L) ^ c₁ ≤ L ^ (3 * c₁) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    have w257914 : (100 : ℝ) * 100 ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
    calc 250 * L ≤ (L * L) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = L ^ 3 := by ring
  have w324669 := w340323.v319936 (mul_le_mul_of_nonneg_left w011334 (by linarith)) le_rfl
  have w089110 : w323743 ω S 1 (fun _ : Unit => b ^ 6) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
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
  have w136580 : 100 * L ≤ √S := by
    have h1 : 100 * L ≤ L ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL (by linarith)
    linarith [w846967 2 (by omega), hLc, w423175]
  have w086919 := hc₂ w ω S G L l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg (by linarith) w147088 w387655
    ((w846967 c₂ (by omega)).trans (hLc.trans hq4)) w136580
    w327424 w688451 w394784 (w360148.trans w851775) w458178 hη w794970 (by linarith) w134757 w089110 w715732 (by push_cast; ring) w262958 w721042 w819670 w324669
  have w990265 : (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => (w054048 η (μ / l)).toNNReal) =
      (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => w002557 η (μ / l)) := by
    funext P u
    congr 1
    funext μ
    simp only [w002557, w578153, w054048]
    rw [max_comm]
  rw [w990265] at w086919
  have w852081 := w086919.v319936 (w406437 (le_trans zero_le_one w239942) w831488 w458178 w794970 c₂)
    (w996431 (lt_of_lt_of_le one_pos hS1) hL w458178 w794970 c₂)
  have w696288 := hc₃ w ω S G L l b (w002557 η) hreg hL w147088 w387655 (w846967 c₃ (by omega) |>.trans hLc) w327424 w688451
    w646323 (w858260 η) (w747246 w458178) (fun x hx => w597464 w458178 hη x hx)
    (w309087 w458178 hη (by linarith)) hb hlb w852081 q hq hbq hlq
  refine w696288.v319936 ?_ ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (w846967 c₃ (by omega)) (le_trans zero_le_one w239942))
  · exact div_le_div_of_nonneg_right (w846967 c₃ (by omega)) hS0
