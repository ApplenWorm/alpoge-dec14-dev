module

public import P.M87689

@[expose] public section

open Finset

namespace w357961.w080086.w349568

noncomputable def v749107 (i : Fin 2) (x y : ℝ) : v297605 := WithLp.toLp 2 fun j => if j = i then x else y

theorem w499562 (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) : |v749107 i x y j| ≤ 2 := by
  simp only [v749107]
  split_ifs <;> assumption

theorem w055912 (i : Fin 2) (x x' y : ℝ) :
    |v749107 i x y 0 - v749107 i x' y 0| + |v749107 i x y 1 - v749107 i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [v749107]

theorem w832431 (i : Fin 2) (x y x' y' : ℝ) :
    dist (v749107 i x y) (v749107 i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  fin_cases i <;> simp [v749107, EuclideanSpace.dist_eq, Real.dist_eq, add_comm]

theorem w896109 (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (v749107 i x y) (v749107 i x' y') := by
  rw [w832431]
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem w311679 (i : Fin 2) (x y x' y' : ℝ) : dist (v749107 i x y) (v749107 i x' y') ≤ |x - x'| + |y - y'| := by
  rw [w832431, Real.sqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
  linarith [mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem w958406 (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (v749107 i x y) (v749107 i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [w832431, Real.sqrt_le_left (by positivity), add_sq, sq_abs]
  nlinarith [sq_nonneg (y - y'), sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def v516291 (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem w788705 {n : ℕ} (hn : n ≤ g) : |v516291 g n| ≤ 2 := by
  have h0 : 0 ≤ 2 * (n : ℝ) / g := by positivity
  have h1 : 2 * (n : ℝ) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    gcongr
  rw [v516291, abs_le]
  constructor <;> linarith

theorem w113734 (n : Fin g) : |mid g n| ≤ 2 := by
  have h0 : 0 ≤ (2 * (n : ℝ) + 1) / g := by positivity
  have h1 : (2 * (n : ℝ) + 1) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    have : (n : ℝ) + 1 ≤ g := by exact_mod_cast n.2
    linarith
  rw [mid, abs_le]
  constructor <;> linarith

theorem w472177 (g n : ℕ) : mid g n - v516291 g n = 1 / g := by
  rw [mid, v516291]; ring

theorem w626097 (g n : ℕ) : mid g n - v516291 g (n + 1) = -(1 / g) := by
  rw [mid, v516291]; push_cast; ring

theorem w878848 (hh : 0 < h) (a : ℕ) : v516291 (2 * m * h) (a * h) = a / m - 1 := by
  have : (h : ℝ) ≠ 0 := by positivity
  rw [v516291]; push_cast
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp; ring

theorem w307746 (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hg : 0 < 2 * m * h := n.pos
  have hh : 0 < h := Nat.pos_of_mul_pos_left hg
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by nlinarith [Nat.pos_of_mul_pos_right hg])
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hn : (n : ℝ) = h * (n.divNat : ℕ) + (n % h : ℕ) := by exact_mod_cast (Nat.div_add_mod n h).symm
  have hk : ((n % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt n hh
  have e : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) = (2 * (n % h : ℕ) + 1) / (2 * m * h) := by
    rw [mid, hn]; push_cast; field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hm]
  nlinarith

def v963957 (i : Fin 2) (x r : Fin g) : w379801 g := fun j => if j = i then x else r

@[simp] theorem w528375 (i : Fin 2) (x r : Fin g) : v963957 i x r i = x := ite_eq_left rfl

@[simp] theorem w233326 (i : Fin 2) (x r : Fin g) : v963957 i x r i.rev = r := by
  fin_cases i <;> rfl

theorem w478795 {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) : v382616 (v963957 i x r) = v963957 i x.divNat r.divNat := by
  funext j
  simp only [v382616, v963957]
  split_ifs <;> rfl

theorem w132472 (i : Fin 2) (f : w379801 g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (v963957 i x r) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun s => (s i.rev, s i), fun p => v963957 i p.2 p.1, fun s => ?_, fun p => ?_⟩ _ _
    fun s => congrArg f ?_
  · funext j; fin_cases i <;> fin_cases j <;> rfl
  · simp
  · funext j; fin_cases i <;> fin_cases j <;> rfl

theorem w770331 (s : w379801 g) (i : Fin 2) : w917702 s = v749107 i (mid g (s i)) (mid g (s i.rev)) := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

theorem w652622 (e : w552288 g) : w134817 e = v749107 e.1 (v516291 g e.2.1) (mid g e.2.2) := rfl

theorem w063126 (s : w379801 g) (i : Fin 2) (b : Bool) :
    w134817 (w544040 s (i, b)) = v749107 i (v516291 g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> rfl

theorem w285281 (s : w379801 g) (j : Fin 2) : |w917702 s j| ≤ 2 := w113734 (s j)

theorem w925720 (e : w552288 g) (j : Fin 2) : |w134817 e j| ≤ 2 :=
  w499562 _ (w788705 (Nat.lt_succ_iff.1 e.2.1.2)) (w113734 _) j

theorem w934271 (α : w379801 (2 * m)) (i : Fin 2) (b : Bool) : w301100 (target α (i, b)) =
    v749107 i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (α i).pos; omega)
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [w301100, target, v749107] <;> field_simp <;> ring

theorem w052316 (e : v879065 (2 * m)) :
    w301100 (w545243 e) = v749107 e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := e.2.2.pos; omega)
  obtain ⟨i, b, r⟩ := e
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [w301100, w545243, v749107] <;> field_simp <;> ring

theorem w352551 (e : v879065 g) : w134817 (v614483 e) = v749107 e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast e.2.2.pos.ne'
  obtain ⟨i, b, r⟩ := e
  rw [w652622]
  cases b
  · simp [v614483, v516291]
  · simp only [v614483, v516291, ite_true, Fin.val_last, mul_div_cancel_right₀ _ hg]
    norm_num

theorem w642645 (e : v879065 (2 * m * h)) : dist (w134817 (v614483 e)) (w301100 (w545243 (w387122 e))) ≤ 1 / m := by
  have w573381 := w307746 e.2.2
  have w788120 : w301100 (w545243 (w387122 e)) = v749107 e.1 (if e.2.1 then 1 else -1) ((e.2.2.divNat : ℕ) / m - 1) :=
    w052316 _
  rw [w352551, w788120]
  refine (w311679 ..).trans ?_
  rw [sub_self, abs_zero, zero_add, abs_of_nonneg w573381.1]
  exact w573381.2

theorem w390818 (s : w379801 (2 * m * h)) (l : w651222) :
    |dist (w917702 s) (w301100 (target (v382616 s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  have hu := w307746 (s i)
  have w573381 := w307746 (s i.rev)
  rw [w770331 s i, w934271]
  simp only [v382616]
  generalize mid _ (s i) = x at *
  generalize mid _ (s i.rev) = y at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = a at *
  generalize (((s i.rev).divNat : ℕ) : ℝ) / m - 1 = β at *
  have hb : |(if b then 1 else -1 : ℝ)| = 1 := by cases b <;> simp
  generalize (if b then 1 else -1 : ℝ) = σ at *
  have h1 := w896109 i x y (a + σ) β
  have h2 := w311679 i x y (a + σ) β
  have h3 : |(|x - (a + σ)| - 1)| ≤ x - a := by
    rw [← hb, abs_sub_comm x]
    refine (abs_abs_sub_abs_le _ _).trans_eq ?_
    rw [show a + σ - x - σ = -(x - a) by ring, abs_neg, abs_of_nonneg hu.1]
  rw [abs_of_nonneg w573381.1] at h2
  rw [abs_le] at h3 ⊢
  have h4 : (2 : ℝ) / m = 1 / m + 1 / m := by ring
  constructor <;> linarith [hu.1, hu.2, w573381.1, w573381.2]

theorem w666033 (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m)) (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (v749107 i (v516291 (2 * m * h) (a * h)) (mid (2 * m * h) r)) (w301100 (target (v963957 i a r.divNat) (i, b))) -
        dist (v749107 i (v516291 (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (w301100 (target (v963957 i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_mul_pos_left r.pos
  have w573381 := w307746 r
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  have w304552 : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  rw [w934271, w878848 hh, w878848 hh, w528375, w233326, Nat.cast_succ, add_div, ← one_div_pow]
  generalize mid _ r = y at *
  generalize ((r.divNat : ℕ) : ℝ) / m - 1 = β at *
  generalize ((a : ℕ) : ℝ) / m = x
  generalize (1 : ℝ) / m = μ at *
  have hsq : (y - β) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ w573381.1 w573381.2 2
  cases b
  · have e₁ : |x - 1 - (x - 1 + -1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + -1)| = 1 + μ := by rw [abs_of_nonneg] <;> linarith
    have h₁ := w958406 i y β ((by norm_num      : (1 : ℝ) / 2 ≤ 1).trans e₁.ge)
    have h₂ := w896109 i (x + μ - 1) y (x - 1   + -1) β
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · have e₁ : |x - 1 - (x - 1 + 1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + 1)| = 1 - μ := by rw [abs_of_nonpos] <;> linarith
    have h₁ := w896109 i (x - 1) y (x - 1 +    1) β
    have h₂ := w958406 i y β ((by linarith     : (1 : ℝ) / 2 ≤ 1 - μ).trans e₂.ge)
    simp only [ite_true]
    linarith

end w357961.w080086.w349568
