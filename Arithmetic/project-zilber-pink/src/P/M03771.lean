module
public import P.M44372
public import P.M95510
public import P.M62434
public import P.M08946
public import P.M13029
public import P.M08306
public import P.M75943

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field w883580.v088177 w883580.w548397

namespace w548397

section w116301
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {κ : ℕ} {ω : v052466} {g : w566519} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}
  {iA w563421 : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L}

theorem w091274 (w907243 : w.w911064 κ ω g Lp m h k Y ℓ S G wd) (hE : w878463 g Lp m h ℓ wd iA w563421)
    (w105730 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q] (hq : w755899 κ ω m ℓ S wd (2 * m) q)
    {κ₃ : ℕ} (w488986 : 10 ≤ κ₃) (w911296 : κ₃ ≤ κ)
    (H : ∀ j₁ j₂ : ℤ, w.w911064 κ₃ ω g Lp m h k Y ℓ S G wd → w755899 κ₃ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.w274817 Lp / 2 * Real.exp (((j₂ : ℝ) + w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.v753664 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun μ =>
          (v117186 (2 ^ h) α (w725566 ((fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.w274817 Lp / 2) j₁ j₂ μ)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, w725566 ((fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ))) (1 / 20) ((m : ℝ) ^ 40)⁻¹
            (g.w274817 Lp / 2) j₁ j₂ μ) +
          g.w274817 Lp / 2 * Real.exp (((j₂ : ℝ) + w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ₃))
        ((m : ℝ) ^ 30)⁻¹) :
    w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) => w710744 fun ν =>
              (v117186 (2 ^ h) (2 ^ h - 1 - ((w105730 x).1 : ℕ)) (w794037 g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  classical
  have hR1 := w907243.1
  have w417044 := w907243.w219248
  have hreg := hR1.w219248
  have w469271 := hR1.w451418
  have w829658 : (10 : ℝ) ^ 6 ≤ m := hR1.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) w829658
  have w946990 : (2 : ℝ) ≤ m := le_trans (by norm_num) w829658
  have w304552 : 2 ≤ m := by exact_mod_cast w946990
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have w848464 : (1 : ℝ) ≤ ℓ := by linarith [hR1.w378657]
  have w321437 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have w364097 : 200 * ℓ ≤ m := le_trans (le_self_pow₀ w321437 (by omega)) hR1.w182705
  have w898539 : (m : ℝ) ^ 13 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) hR1.w414919
  have w990224 : S ^ 10 ≤ wd := w930348 hR1
  have w807260 : 0 < wd := lt_of_lt_of_le (by positivity) w990224
  have hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hR1.w349825
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have w732227 : (2 : ℝ) ^ h * (2 : ℝ) ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    have := mul_le_mul hA hA (by positivity) (by positivity)
    nlinarith
  have w462342 : 4 * (m : ℝ) ^ 12 ≤ S := by
    have : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < m by linarith) 12]
    linarith
  have w301569 : (Fintype.card (Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_fin]
    push_cast
    nlinarith
  have w920477 : (Fintype.card (Fin (2 ^ h) × Fin (2 ^ h)) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    linarith
  have hA2 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by
    push_cast
    nlinarith
  have w773064 : ∀ n : ℕ, n ≤ 2 * m → ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro n hn P hP
    have hl := hR1.w278835 P hP
    have w308160 : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
    have w210232 : ℓ ≤ m := by linarith
    calc (n : ℝ) * Real.log P ≤ (2 * m) * m := mul_le_mul hn' (hl.trans w210232) w308160 (by positivity)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith [sq_nonneg (m : ℝ)]
      _ ≤ (m : ℝ) ^ 13 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := w898539
  have hj : 0 < g.w274817 Lp := by
    unfold w566519.w274817 w566519.w400052
    exact mul_pos g.w751549 (Real.exp_pos _)
  have w493926 : g.w274817 Lp ≤ (m : ℝ) * wd := by
    calc g.w274817 Lp ≤ g.w274817 Lp * (m : ℝ) ^ (40 * κ + 2) :=
          le_mul_of_one_le_right hj.le (one_le_pow₀ hm1)
      _ ≤ wd := hR1.w622578
      _ ≤ (m : ℝ) * wd := le_mul_of_one_le_left w807260.le hm1
  obtain ⟨hj₂, w354342⟩ := w141735 w946990 hj w493926
  have w515705 : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    rw [sq, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hm1
  have w142167 := w354342.trans (show 3 * ((m : ℝ) * wd) ≤ 4 * ((m : ℝ) ^ 2 * wd) by linarith)
  have H1 := H 0 (w893857 g Lp m ((m : ℝ) * wd)) (w907243.mono w488986 w911296)
    (w323483 hR1 w911296 (w903494 hR1 hq)) le_rfl hj₂ w142167
  have hint := w695935 w304552 w848464 w807260 hj hE
  have w802455 : 0 ≤ ∫ μ, w794037 g Lp m ℓ wd μ :=
    integral_nonneg fun μ => (w475529 w304552 w848464 μ).1
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w881253 : 0 ≤ Real.log q := Real.log_nonneg w094685
  have hlq : Real.log q ≤ m * ℓ ^ 2 := hq.2
  have w462571 : (200 * ℓ) ^ κ₃ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ w321437 w911296
  have hP0 : 0 ≤ (200 * ℓ) ^ κ := by positivity
  have hpow2 : 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ κ := by
    calc 2 * ℓ ^ 2 ≤ (200 * ℓ) ^ 2 := by nlinarith
      _ ≤ (200 * ℓ) ^ κ := pow_le_pow_right₀ w321437 (by omega)
  have w646646 : 0 ≤ (m : ℝ) * wd := by positivity
  have w076856 : 0 ≤ g.w274817 Lp / 2 * Real.exp (((w893857 g Lp m ((m : ℝ) * wd) : ℝ) +
      w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := by positivity
  have w137697 : Real.log q * (∫ μ, w794037 g Lp m ℓ wd μ) +
      g.w274817 Lp / 2 * Real.exp (((w893857 g Lp m ((m : ℝ) * wd) : ℝ) +
        w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) * (200 * ℓ) ^ κ₃ ≤
      5 * (m * (m * wd)) * (200 * ℓ) ^ κ := by
    have h1 : Real.log q * (∫ μ, w794037 g Lp m ℓ wd μ) ≤ (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) :=
      mul_le_mul hlq hint w802455 (by positivity)
    have h2 := mul_le_mul w354342 w462571 (by positivity) (by positivity)
    have h3 : (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      calc (m * ℓ ^ 2) * (2 * ((m : ℝ) * wd)) = (m * ((m : ℝ) * wd)) * (2 * ℓ ^ 2) := by ring
        _ ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have h4 : 3 * ((m : ℝ) * wd) * (200 * ℓ) ^ κ ≤ 4 * (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by
      have : 3 * ((m : ℝ) * wd) ≤ 4 * (m * ((m : ℝ) * wd)) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hP0
    have h5 : 0 ≤ (m * ((m : ℝ) * wd)) * (200 * ℓ) ^ κ := by positivity
    linarith
  have w789047 := mul_le_mul_of_nonneg_left w137697 (show (0 : ℝ) ≤ 2 ^ h by positivity)
  have w048192 : (m : ℝ) ^ 7 ≤ wd :=
    le_trans (le_trans (pow_le_pow_right₀ hm1 (by norm_num : 7 ≤ 13)) w898539)
      (le_trans (le_self_pow₀ hS1 (by norm_num)) w990224)
  have w655779 : 1 ≤ wd := le_trans (one_le_pow₀ hm1) w048192
  have w022361 : (200 * ℓ) ^ κ ≤ m := hR1.w182705
  have w905260 : (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ≤ G := by
    have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 := w048192.trans (le_self_pow₀ w655779 (by norm_num))
    have w376869 : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
    calc (2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
        = ((2 : ℝ) ^ h * (2 : ℝ) ^ h) * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) := by ring
      _ ≤ (4 * (m : ℝ) ^ 12) * (5 * (m * (m * wd)) * m) :=
          mul_le_mul w732227 (mul_le_mul_of_nonneg_left w022361 (by positivity)) (by positivity) (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd) * (m : ℝ) ^ 7 := by ring
      _ ≤ 20 * ((m : ℝ) ^ 8 * wd) * wd ^ 3 := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 20 * ((m : ℝ) ^ 8 * wd ^ 4) := by ring
      _ ≤ 256 * ((m : ℝ) ^ 8 * wd ^ 4) := by nlinarith
      _ = (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by ring
      _ ≤ G := hR1.w014980
  have w247230 : (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ) ≤ G :=
    le_trans (le_mul_of_one_le_left (by positivity) hA1) w905260
  have hmeas : ∀ α : ℕ, Measurable fun ν => (v117186 (2 ^ h) α (w794037 g Lp m ℓ wd ν)).toNNReal :=
    fun α => w455611 g Lp m (2 ^ h) α ℓ wd
  have w399561 : ∀ (α : ℕ) μ, (v117186 (2 ^ h) α (w794037 g Lp m ℓ wd μ)).toNNReal ≤ 1 :=
    fun α μ => w195650 _ _ _
  have H2 : w.v753664 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun ν =>
      (v117186 (2 ^ h) α (w794037 g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    w178017.v753664.mono' H1 w789047 le_rfl
  have w508644 : w263960 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun ν =>
      (v117186 (2 ^ h) α (w794037 g Lp m ℓ wd ν)).toNNReal) :=
    w148684 le_rfl (fun α => hmeas α) (fun α => w399561 α) hS1 w301569 (w773064 1 (by omega))
  have w478572 : w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun ν =>
      (v117186 (2 ^ h) α (w794037 g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ :=
    fun X hX => w178017.w463243.v310850 (by omega) w508644 (H2 X hX)
  have w216564 : w263960 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun ν =>
      (v117186 (2 ^ h) α (w794037 g Lp m ℓ wd ν)).toNNReal) :=
    w148684 (by omega) (fun α => hmeas α) (fun α => w399561 α) hS1 w301569 (w773064 (2 * m) le_rfl)
  have w836303 : w.v753664 ω S (2 * m) (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun ν =>
      (v117186 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (w794037 g Lp m ℓ wd ν)).toNNReal) β (fun _ => q)
      ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) ((m : ℝ) ^ 30)⁻¹ := by
    refine w230065.w912861 Fin.revPerm (fun _ => rfl) w216564 (fun P _ α => ?_) w478572
    have hα := α.isLt
    have w501435 : 2 ^ h - 1 - ((Fin.revPerm α : Fin (2 ^ h)) : ℕ) = (α : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    simp only [w501435]
  have w678560 := w178017.v753664.v227210 (w := w) w417044 (A := 2 ^ h) hA2
    (s := fun (_ : Fin (2 ^ h)) (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun ν =>
      (v117186 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (w794037 g Lp m ℓ wd ν)).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => w247230)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact w905260)
    (fun _ => inv_le_one_of_one_le₀ (one_le_pow₀ hm1))
    (fun _ P _ α => w837991 (by omega) (hmeas _) (w399561 _))
    (fun _ P α d μ => w652929 (w399561 _) d μ)
    (w907243.w949667 hq w907243.v582706 (Fin (2 ^ h) × Fin (2 ^ h))).1 (fun _ => w836303)
  have w835137 : w263960 ω S (2 * m) (fun (_ : Nat.Primes) (y : Fin (2 ^ h) × Fin (2 ^ h)) => w710744 fun ν =>
      (v117186 (2 ^ h) (2 ^ h - 1 - (y.1 : ℕ)) (w794037 g Lp m ℓ wd ν)).toNNReal) :=
    w148684 (by omega) (fun y => hmeas _) (fun y => w399561 _) hS1 w920477 (w773064 (2 * m) le_rfl)
  have w009958 := w230065.w912861 w105730.symm (q := fun _ => q) (fun _ => rfl) w835137
    (a' := fun (_ : Nat.Primes) (x : σ) => w710744 fun ν =>
      (v117186 (2 ^ h) (2 ^ h - 1 - ((w105730 x).1 : ℕ)) (w794037 g Lp m ℓ wd ν)).toNNReal)
    (fun P _ y => by simp only [Equiv.apply_symm_apply]) w678560
  refine w178017.v753664.mono' w009958 (le_of_eq ?_) (le_of_eq ?_)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end w116301

end w548397

end w883580.Field.v690086
