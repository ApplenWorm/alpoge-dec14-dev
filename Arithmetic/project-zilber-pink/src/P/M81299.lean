import Mathlib
import P.M07912

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w299695.w061498
open Finset w920401 w920401.A Real
variable {g : ℕ}

theorem w765139 {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : w279396 g → ℝ) (hX : ∀ p, |X p| < 1)
    (n1 : ∀ i, ν i i = 1) (w570428 : ∀ i j, i < j → |ν i j| ≤ 3 / 4) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i)
    (hη : ∀ i, 16 * η ≤ d i) (h : ∀ i j, i ≤ j → |v341924 Y i j - d i * ν i j| ≤ η) :
    ∃ t, (∀ p, w351761 p t = X p) ∧ (∀ i, w396367 i t = v341924 Y i i) ∧ ∀ i j, i ≤ j → w281531 i j t = Y i j := by
  have w : ∀ i, d i - η ≤ v341924 Y i i ∧ v341924 Y i i ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1] at this
    constructor <;> linarith [this.1, this.2]
  have w579066 : ∀ i, 0 < v341924 Y i i := fun i => by linarith [(w i).1, hη i, d0 i]
  let D : ℕ → ℝ := fun k => k.casesOn 1 fun k => if h : k < g then v341924 Y ⟨k, h⟩ ⟨k, h⟩ else 1
  have D1 : ∀ i : Fin g, D (i + 1) = v341924 Y i i := fun i => dif_pos i.2
  have D2 : ∀ i : Fin g, 0 < D i ∧ D i < 4 * v341924 Y i i := by
    rintro ⟨_ | k, hk⟩
    · exact ⟨one_pos, show (1 : ℝ) < _ by linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]⟩
    · have hk' := Nat.lt_of_succ_lt hk
      rw [show D (⟨k + 1, hk⟩ : Fin g) = _ from D1 ⟨k, hk'⟩]
      exact ⟨w579066 _, by linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩]⟩
  let t : w632472 g → ℝ := fun l => tan (π / 2 * l.elim X fun p =>
    if p.1.1 = p.1.2 then D p.1.1 / v341924 Y p.1.1 p.1.1 / 2 - 1 else v341924 Y p.1.1 p.1.2 / v341924 Y p.1.1 p.1.1)
  have r : ∀ i : Fin g, v153280 i t = D i / v341924 Y i i := fun i => by
    have a := div_pos (D2 i).1 (w579066 i)
    have b := (div_lt_iff₀ (w579066 i)).2 (D2 i).2
    rw [v153280, dif_pos i.2]
    simp only [t, Sum.elim_inr, if_true, Fin.eta]
    rw [w980865 (abs_lt.2 ⟨by linarith, by linarith⟩)]
    ring
  have e : ∀ k ≤ g, w221971 k t = (D k)⁻¹ := fun k hk => by
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      rw [w095077, ih (Nat.le_of_succ_le hk), r ⟨k, hk⟩, D1 ⟨k, hk⟩, div_eq_mul_inv, inv_mul_cancel_left₀ (D2 ⟨k, hk⟩).1.ne']
  have e1 : ∀ i, w396367 i t = v341924 Y i i := fun i => by rw [w396367, e _ i.2, inv_inv, D1]
  have e2 : ∀ i j, i ≤ j → v885041 i j t = v341924 Y i j / v341924 Y i i := fun i j hij => by
    rcases hij.eq_or_lt with rfl | l
    · rw [div_self (w579066 i).ne']; exact (w317477 t).one i
    · rw [v885041, dif_pos l]
      simp only [t, Sum.elim_inr, if_neg l.ne]
      refine w980865 ?_
      have a := abs_sub_abs_le_abs_sub (v341924 Y i j) (d i * ν i j)
      rw [abs_mul, abs_of_pos (d0 i)] at a
      rw [abs_div, abs_of_pos (w579066 i), div_lt_one (w579066 i)]
      linarith [h i j hij, (w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (w570428 i j l) (d0 i).le]
  refine ⟨t, fun p => w980865 (hX p), e1, fun i j hij => ?_⟩
  rw [w281531, w323383 (w317477 t), e1, e2 i j hij, mul_div_cancel₀ _ (w579066 i).ne', w341084, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Iio.1 hk).le
  rw [e1, e2 k i hk, e2 k j (hk.trans hij), mul_div_cancel₀ _ (w579066 k).ne', mul_div_assoc]

theorem w819445 {a b : ℝ} (h : HasDerivAt (fun s : ℝ => w456816 (a + s * b)) 0 0) : b = 0 := by
  have k := ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).arctan.const_mul (2 / π)).unique h
  have p : (2 / π) * (1 / (1 + (a + id 0 * b) ^ 2)) ≠ 0 := by positivity
  exact (mul_eq_zero.1 (by linarith : (2 / π) * (1 / (1 + (a + id 0 * b) ^ 2)) * b = 0)).resolve_left p

def w447730 (t ξ : w632472 g → ℝ) (f : w523590 (w632472 g)) : Prop := HasDerivAt (fun s : ℝ => f (t + s • ξ)) 0 0

theorem w790798 {t ξ : w632472 g → ℝ} (h : ∀ p, HasDerivAt (fun s : ℝ => v458770 (t + s • ξ) p) 0 0) : ξ = 0 := by
  have mul : ∀ {f f'}, w447730 t ξ f → w447730 t ξ f' → w447730 t ξ fun x => f x * f' x := fun a b => (HasDerivAt.mul a b).congr_deriv (by simp)
  have inv : ∀ {f}, w447730 t ξ f → (∀ x, f x ≠ 0) → w447730 t ξ fun x => (f x)⁻¹ := fun a b => (HasDerivAt.inv a (b _)).congr_deriv (by simp)
  have y : ∀ i j, i ≤ j → w447730 t ξ (w281531 i j) := fun i j l => by
    simpa [w447730, v458770, Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (h ⟨(i, j), l⟩)
  have k : ∀ i, w447730 t ξ (w396367 i) ∧ ∀ j, i ≤ j → w447730 t ξ (v885041 i j) := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
    have a : ∀ j, i ≤ j → w447730 t ξ fun x => w396367 i x * v885041 i j x := fun j l => by
      have e : (fun x => w396367 i x * v885041 i j x) = fun x => w281531 i j x - ∑ k ∈ Iio i, w396367 k x * v885041 k i x * v885041 k j x :=
        funext fun x => by rw [w281531, w323383 (w317477 x), add_sub_cancel_right]
      rw [e]
      have m : ∀ k ∈ Iio i, w447730 t ξ fun x => w396367 k x * v885041 k i x * v885041 k j x := fun k hk =>
        have hk := mem_Iio.1 hk
        mul (mul (ih k hk).1 ((ih k hk).2 i hk.le)) ((ih k hk).2 j (hk.le.trans l))
      exact (HasDerivAt.fun_sub (y i j l) (HasDerivAt.fun_sum m)).congr_deriv (by simp)
    have b : w447730 t ξ (w396367 i) := by simpa only [(w317477 _).one, mul_one] using a i le_rfl
    exact ⟨b, fun j l => by
      simpa only [inv_mul_cancel_left₀ ((w972652 _).pos i).ne'] using mul (inv b fun x => ((w972652 x).pos i).ne') (a j l)⟩
  have e : ∀ n ≤ g, w447730 t ξ (w221971 n) := fun n hn => by
    cases n with
    | zero => exact hasDerivAt_const _ (1 : ℝ)
    | succ n => simpa only [w396367, inv_inv] using inv (k ⟨n, hn⟩).1 fun x => ((w972652 x).pos _).ne'
  funext l
  rcases l with p | ⟨⟨i, j⟩, hij⟩
  · exact w819445 (a := t (.inl p)) (by
      simpa [v458770, w351761, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h p))
  rcases hij.eq_or_lt with q | l
  · obtain rfl : i = j := q
    have r := mul (inv (e i i.2.le) fun x => (w323637 _ x).ne') (e (i + 1) i.2)
    simp only [w095077, inv_mul_cancel_left₀ (w323637 _ _).ne', v153280, dif_pos i.2] at r
    exact w819445 (a := t (.inr ⟨(i, i), hij⟩)) (by simpa using (HasDerivAt.sub_const 2 r).const_mul (1 / 2 : ℝ))
  · have r := (k i).2 j hij
    rw [v885041, dif_pos (show i < j from l)] at r
    exact w819445 r

end w299695.w061498
