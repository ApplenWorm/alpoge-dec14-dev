import Mathlib
import P.M07912

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w299695.w061498
open Finset w920401 w920401.A Real Matrix
variable {g : ℕ}

def v873229 (a : ℝ) : ℝ := a * (√(1 + a * a))⁻¹
def v310244 (a : ℝ) : ℝ := 1 / 3 + a + (1 + a * a) * (√(1 + a * a))⁻¹

theorem w830144 (a : ℝ) : 0 < 1 + a * a := by nlinarith [mul_self_nonneg a]
theorem w799418 (a : ℝ) : v873229 a = sin (arctan a) := by rw [sin_arctan, v873229, sq, div_eq_mul_inv]
theorem w076744 (a : ℝ) : v310244 a = 1 / 3 + exp (arsinh a) := by
  rw [exp_arsinh, v310244, sq, ← div_eq_mul_inv, div_sqrt, add_assoc]

theorem w269086 (a : ℝ) : |v873229 a| < 1 := by
  have h := sqrt_pos.2 (w830144 a)
  rw [v873229, ← div_eq_mul_inv, abs_div, abs_of_pos h, div_lt_one h]
  exact lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

theorem w059722 {a b : ℝ} (h : v873229 a = v873229 b) : a = b := by
  rw [w799418, w799418, sin_arctan, sin_arctan] at h
  exact arctan_injective (by rw [arctan_eq_arcsin, arctan_eq_arcsin, h])

theorem w138395 {c u : ℝ} (h : |u| < c) : ∃ a, c * v873229 a = u := by
  have c0 := (abs_nonneg u).trans_lt h
  have k : |u / c| < 1 := by rwa [abs_div, abs_of_pos c0, div_lt_one c0]
  rw [abs_lt] at k
  refine ⟨tan (arcsin (u / c)), ?_⟩
  rw [w799418, arctan_tan (neg_pi_div_two_lt_arcsin.2 k.1) (arcsin_lt_pi_div_two.2 k.2), sin_arcsin k.1.le k.2.le,
    mul_div_cancel₀ _ c0.ne']

theorem w402670 {c : ℝ} (h : 0 ≤ c) (a : ℝ) : |c * v873229 a| ≤ c := by
  rw [abs_mul, abs_of_nonneg h]; exact mul_le_of_le_one_right h (w269086 a).le

theorem w060524 (a : ℝ) : 1 / 3 < v310244 a := by rw [w076744]; linarith [exp_pos (arsinh a)]
theorem w651825 (a : ℝ) : 0 < (v310244 a)⁻¹ ∧ (v310244 a)⁻¹ < 3 :=
  ⟨inv_pos.2 (by linarith [w060524 a]), inv_lt_of_inv_lt₀ three_pos (by linarith [w060524 a])⟩

def w916375 (l : w632472 g) (a : ℝ) : ℝ :=
  l.elim (fun _ => 3 / 4 * v873229 a) fun p => if p.1.1 = p.1.2 then (v310244 a)⁻¹ / 2 - 1 else 3 / 4 * v873229 a
def w488808 (x : w632472 g → ℝ) : w632472 g → ℝ := fun l => tan (π / 2 * w916375 l (x l))

theorem w927363 (x : w632472 g → ℝ) (l : w632472 g) : w456816 (w488808 x l) = w916375 l (x l) := by
  have h := fun a => (w402670 (c := 3 / 4) (by norm_num) a).trans_lt (show (3 / 4 : ℝ) < 1 by norm_num)
  refine w980865 ?_
  rcases l with p | p
  · exact h _
  · simp only [w916375, Sum.elim_inr]
    split_ifs
    exacts [abs_lt.2 ⟨by linarith [(w651825 (x (.inr p))).1], by linarith [(w651825 (x (.inr p))).2]⟩, h _]

theorem w709536 {x y : w632472 g → ℝ} (h : w488808 x = w488808 y) : x = y := funext fun l => by
  have k := (w927363 x l).symm.trans (h ▸ w927363 y l)
  rcases l with p | p
  · exact w059722 (mul_left_cancel₀ (by norm_num) k)
  · simp only [w916375, Sum.elim_inr] at k
    split_ifs at k
    · have : v310244 (x (.inr p)) = v310244 (y (.inr p)) := inv_injective (by linarith)
      rw [w076744, w076744] at this
      exact arsinh_injective (exp_injective (add_left_cancel this))
    · exact w059722 (mul_left_cancel₀ (by norm_num) k)

theorem w017422 (p : w279396 g) (x : w632472 g → ℝ) : w351761 p (w488808 x) = 3 / 4 * v873229 (x (.inl p)) := w927363 x _
theorem w241032 {i j : Fin g} (h : i < j) (x : w632472 g → ℝ) : v885041 i j (w488808 x) = 3 / 4 * v873229 (x (.inr ⟨(i, j), h.le⟩)) := by
  rw [v885041, dif_pos h]; exact (w927363 x _).trans (if_neg h.ne)
theorem w282618 (i : Fin g) (x : w632472 g → ℝ) : v153280 i (w488808 x) = (v310244 (x (.inr ⟨(i, i), le_rfl⟩)))⁻¹ := by
  rw [v153280, dif_pos i.2]
  simp only [w927363, w916375, Sum.elim_inr, if_true, Fin.eta]
  ring

theorem w094091 (t : w632472 g → ℝ) (i : Fin g) : v153280 i t * w396367 i t = (w221971 i t)⁻¹ := by
  rw [w396367, w095077, mul_inv, mul_left_comm, mul_inv_cancel₀ (w816147 _ t).1.ne', mul_one]

theorem w306295 (x : w632472 g → ℝ) : (∀ i j : Fin g, (i : ℕ) + 1 = j → w396367 i (w488808 x) ≤ 3 * w396367 j (w488808 x)) ∧
    ∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ w396367 i (w488808 x) := by
  have k : ∀ j : Fin g, (w221971 j (w488808 x))⁻¹ ≤ 3 * w396367 j (w488808 x) := fun j => by
    rw [← w094091, w282618]; exact mul_le_mul_of_nonneg_right (w651825 _).2.le ((w972652 _).pos j).le
  refine ⟨fun i j h => by have := k j; rwa [← h] at this, fun i h => ?_⟩
  have := k i
  rw [h, show w221971 0 (w488808 x) = 1 from rfl, inv_one] at this
  linarith

theorem w237756 {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : w279396 g → ℝ) (hX : ∀ p, |X p| < 3 / 4)
    (n1 : ∀ i, ν i i = 1) (w570428 : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |v341924 Y i j - d i * ν i j| ≤ η) :
    ∃ x, (∀ p, w351761 p (w488808 x) = X p) ∧ ∀ i j, i ≤ j → w281531 i j (w488808 x) = Y i j := by
  obtain ⟨t, a1, a2, a3⟩ := w959180 X (fun p => (hX p).trans (by norm_num)) n1 w570428 d0 d1 d2 hη h
  have w : ∀ i, d i - η ≤ w396367 i t ∧ w396367 i t ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1, ← a2] at this
    constructor <;> linarith [this.1, this.2]
  have k : ∀ l, ∃ a, w916375 l a = w456816 (t l) := by
    rintro (p | ⟨⟨i, j⟩, hij⟩)
    · exact w138395 (show |w351761 p t| < _ from a1 p ▸ hX p)
    rcases hij.eq_or_lt with e | l
    · obtain rfl : i = j := e
      have w080042 : v153280 i t < 3 := lt_of_mul_lt_mul_right (a := w396367 i t) (by
        rw [w094091]
        obtain ⟨_ | k, hk⟩ := i
        · rw [show w221971 _ t = 1 from rfl, inv_one]; linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]
        · have hk' := Nat.lt_of_succ_lt hk
          change w396367 ⟨k, hk'⟩ t < _
          linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩])
        ((w972652 t).pos i).le
      have w773159 : 0 < (v153280 i t)⁻¹ - 1 / 3 := by rw [sub_pos, one_div]; exact inv_strictAnti₀ (w816147 _ t).1 w080042
      refine ⟨sinh (log ((v153280 i t)⁻¹ - 1 / 3)), ?_⟩
      simp only [w916375, Sum.elim_inr, if_true]
      rw [w076744, arsinh_sinh, exp_log w773159, add_sub_cancel, inv_inv, v153280, dif_pos i.2]
      ring
    · have l : i < j := l
      have e := w792595 (w317477 t) (w972652 t).pos (fun i j l => (a3 i j l).symm) i j hij
      have b := abs_sub_abs_le_abs_sub (v341924 Y i j) (d i * ν i j)
      have c := h i j hij
      rw [e] at b c
      rw [abs_mul, abs_mul, abs_of_pos (d0 i), abs_of_pos ((w972652 t).pos i)] at b
      have : |v885041 i j t| < 3 / 4 := lt_of_mul_lt_mul_left (a := w396367 i t) (by
        linarith [(w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (w570428 i j l) (d0 i).le]) ((w972652 t).pos i).le
      rw [v885041, dif_pos l] at this
      simp only [w916375, Sum.elim_inr, if_neg l.ne]
      exact w138395 this
  choose x hx using k
  obtain rfl : w488808 x = t := funext fun l => w513494 ((w927363 x l).trans (hx l))
  exact ⟨x, a1, a3⟩

theorem w252732 {Y : Matrix (Fin g) (Fin g) ℝ} {N ε : ℝ} (w314287 : 0 < N) (h1 : ∀ i, 1 < N * Y i i)
    (h2 : ∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, Y i i * m i ^ 2 < N * (m ⬝ᵥ Y *ᵥ m)) {m : Fin g → ℝ} (h : ∀ i, |(Y *ᵥ m) i| ≤ ε)
    (i : Fin g) : |m i| ≤ N ^ 2 * (g * ε) := by
  obtain ⟨a, -, ha⟩ := exists_max_image univ (fun j => |m j|) ⟨i, mem_univ i⟩
  have e0 := (abs_nonneg _).trans (h i)
  refine (ha i (mem_univ i)).trans ?_
  rcases eq_or_ne (m a) 0 with z | z
  · rw [z, abs_zero]; positivity
  have w456038 := h2 m fun e => z (congrFun e a)
  have w475049 := single_le_sum (f := fun i => Y i i * m i ^ 2) (fun i _ => mul_nonneg
    ((mul_pos_iff_of_pos_left w314287).1 (one_pos.trans (h1 i))).le (sq_nonneg _)) (mem_univ a)
  have w303567 : m ⬝ᵥ Y *ᵥ m ≤ g * (|m a| * ε) := (le_abs_self _).trans (w471840 univ (by positivity) fun j _ =>
    (abs_mul _ _).trans_le (mul_le_mul (ha j (mem_univ j)) (h j) (abs_nonneg _) (abs_nonneg _)))
  have w824431 := mul_le_mul_of_nonneg_left ((w475049.trans w456038.le).trans (mul_le_mul_of_nonneg_left w303567 w314287.le)) w314287.le
  have w353047 := mul_le_mul_of_nonneg_right (h1 a).le (sq_nonneg (m a))
  rw [← sq_abs] at w824431 w353047
  exact le_of_mul_le_mul_left (by linarith) (abs_pos.2 z)

section
variable {ι : Type} {L : List (w523590 ι)} (hL : ∀ l, (fun x : ι → ℝ => (√(1 + x l * x l))⁻¹) ∈ L)
include hL

theorem w540509 (c : ℝ) (l : ι) : (fun x => c * v873229 (x l)) ∈ W L ^ 2 :=
  Submodule.smul_mem _ c (A.v681293 ((pow_one (W L)).ge (w169297 l)) (w247127 (hL l)))

theorem w480350 (l : ι) : (fun x => v310244 (x l)) ∈ W L ^ 3 :=
  have c := (pow_one (W L)).ge (w169297 l)
  add_mem (add_mem (w320738 _) (up (by norm_num) c)) (A.v681293 (add_mem (w320738 1) (A.v681293 c c)) (w247127 (hL l)))

theorem w239454 (e : w632472 g → ι) (i j : Fin g) : (fun x => w281531 i j (w488808 (x ∘ e))) ∈ W L ^ (3 * g + 2 + 2) := by
  have a : ∀ i j, (fun x => v885041 i j (w488808 (x ∘ e))) ∈ W L ^ 2 := fun i j => by
    by_cases h : i < j
    · simp only [w241032 h]; exact w540509 hL _ _
    · rw [v885041, dif_neg h]; exact w320738 _
  have b : ∀ k ≤ g, (fun x => (w221971 k (w488808 (x ∘ e)))⁻¹) ∈ W L ^ (3 * k) := fun k hk => by
    induction k with
    | zero => exact w320738 (1 : ℝ)⁻¹
    | succ k ih =>
      simp only [w095077, mul_inv, w282618 ⟨k, hk⟩, inv_inv]
      exact A.v681293 (ih (Nat.le_of_succ_le hk)) (w480350 hL _)
  have c : (fun x => w281531 i j (w488808 (x ∘ e))) =
      ∑ k : Fin g, (fun x => (w221971 (k + 1) (w488808 (x ∘ e)))⁻¹) * (fun x => v885041 k i (w488808 (x ∘ e))) * fun x => v885041 k j (w488808 (x ∘ e)) :=
    funext fun x => by simp [w281531, w639108, w396367]
  rw [c]
  exact sum_mem fun k _ => A.v681293 (A.v681293 (up (Nat.mul_le_mul_left 3 k.2) (b _ k.2)) (a k i)) (a k j)

theorem w531058 [Fintype ι] [DecidableEq ι] (h : ∀ f ∈ L, ∃ l, (fun x : ι → ℝ => (√(1 + x l * x l))⁻¹) = f) : w451596 4 L := by
  intro f hf
  obtain ⟨l, rfl⟩ := h f hf
  have p := fun a => (sqrt_pos.2 (w830144 a)).ne'
  refine ⟨fun k => (ContDiff.sqrt (by fun_prop) fun x => (w830144 _).ne').inv fun x => p _, fun j => ?_⟩
  have d : ∀ a : ℝ, HasDerivAt (fun a : ℝ => (√(1 + a * a))⁻¹)
      (-(a * ((√(1 + a * a))⁻¹ * ((√(1 + a * a))⁻¹ * (√(1 + a * a))⁻¹)))) a := fun a =>
    (((((hasDerivAt_id' a).fun_mul (hasDerivAt_id' a)).const_add 1).sqrt (w830144 a).ne').fun_inv (p a)).congr_deriv (by
      have := p a
      field_simp
      ring)
  have w := w247127 (hL l)
  refine Set.mem_of_eq_of_mem (funext fun x => (w519081 (u := fun x => x l) (differentiableAt_apply l x) (d (x l)) _).trans
    (congrArg _ (DFunLike.congr_fun (hasFDerivAt_apply l x).fderiv _))) ?_
  exact A.v681293 (D' := 0) (neg_mem (A.v681293 ((pow_one (W L)).ge (w169297 l)) (A.v681293 w (A.v681293 w w)))) (w320738 _)
end

end w299695.w061498
