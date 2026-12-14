module

public import P.M87689

@[expose] public section

open Finset

namespace w357961.w080086.w349568

noncomputable def v749107 (i : Fin 2) (x y : ℝ) : v297605 := WithLp.toLp 2 fun j => if j = i then x else y

theorem w499562 (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) :
    |v749107 i x y j| ≤ 2 := by
  simp only [v749107, PiLp.toLp_apply]; split_ifs <;> assumption

theorem w055912 (i : Fin 2) (x x' y : ℝ) :
    |v749107 i x y 0 - v749107 i x' y 0| + |v749107 i x y 1 - v749107 i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [v749107]

theorem w832431 (i : Fin 2) (x y x' y' : ℝ) :
    dist (v749107 i x y) (v749107 i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  fin_cases i <;> simp [v749107, Real.dist_eq, sq_abs, add_comm]

theorem w896109 (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (v749107 i x y) (v749107 i x' y') := by
  rw [w832431]; exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem w311679 (i : Fin 2) (x y x' y' : ℝ) :
    dist (v749107 i x y) (v749107 i x' y') ≤ |x - x'| + |y - y'| := by
  rw [w832431, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (x - x'), sq_abs (y - y'), abs_nonneg (x - x'), abs_nonneg (y - y'),
    mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem w958406 (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (v749107 i x y) (v749107 i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [w832431, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (x - x'), mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (y - y')),
    sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def v516291 (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem w788705 {n : ℕ} (hn : n ≤ g) : |v516291 g n| ≤ 2 := by
  have : (n : ℝ) ≤ g := by exact_mod_cast hn
  have : 2 * (n : ℝ) / g ≤ 2 := div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  rw [v516291, abs_le]; constructor <;> linarith [show 0 ≤ 2 * (n : ℝ) / g by positivity]

theorem w113734 (n : Fin g) : |mid g n| ≤ 2 := by
  have : ((n : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast n.isLt
  have : (2 * ((n : ℕ) : ℝ) + 1) / g ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  rw [mid, abs_le]; constructor <;> linarith [show 0 ≤ (2 * ((n : ℕ) : ℝ) + 1) / g by positivity]

theorem w472177 (g n : ℕ) : mid g n - v516291 g n = 1 / g := by
  simp only [mid, v516291]; ring

theorem w626097 (g n : ℕ) : mid g n - v516291 g (n + 1) = -(1 / g) := by
  simp only [mid, v516291]; push_cast; ring

theorem w878848 (hh : 0 < h) (a : ℕ) : v516291 (2 * m * h) (a * h) = a / m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [v516291]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  simp only [v516291]; push_cast; field_simp; ring

theorem w307746 (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hpos := n.pos
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hd : ((n : ℕ) : ℝ) = h * (n.divNat : ℕ) + ((n : ℕ) % h : ℕ) := by
    rw [Fin.coe_divNat]; exact_mod_cast (Nat.div_add_mod _ _).symm
  have hr : (((n : ℕ) % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt _ hh
  have w944736 : (0 : ℝ) < m := by exact_mod_cast hm
  have w180800 : (0 : ℝ) < h := by exact_mod_cast hh
  have key : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) =
      (2 * (((n : ℕ) % h : ℕ) : ℝ) + 1) / (2 * m * h) := by
    rw [mid, hd]; push_cast; field_simp; ring
  rw [key, Set.mem_Icc]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) w944736]
  nlinarith [mul_le_mul_of_nonneg_left hr w944736.le]

def v963957 (i : Fin 2) (x r : Fin g) : w379801 g := fun j => if j = i then x else r

@[simp] theorem w528375 (i : Fin 2) (x r : Fin g) : v963957 i x r i = x := by
  simp [v963957]

@[simp] theorem w233326 (i : Fin 2) (x r : Fin g) : v963957 i x r i.rev = r := by
  fin_cases i <;> rfl

theorem w478795 {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) :
    v382616 (v963957 i x r) = v963957 i x.divNat r.divNat := by
  funext j; simp only [v382616, v963957]; split_ifs <;> rfl

theorem w132472 (i : Fin 2) (f : w379801 g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (v963957 i x r) := by
  have hs : ∀ s : w379801 g, v963957 i (s i) (s i.rev) = s := fun s => by
    funext j; fin_cases i <;> fin_cases j <;> rfl
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun s : w379801 g => (s i.rev, s i), fun p => v963957 i p.2 p.1, hs,
    fun p => by simp⟩ _ _ fun s => congrArg f (hs s).symm

theorem w770331 (s : w379801 g) (i : Fin 2) :
    w917702 s = v749107 i (mid g (s i)) (mid g (s i.rev)) := by
  simp only [w917702, v749107, mid]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> simp

theorem w652622 (e : w552288 g) : w134817 e = v749107 e.1 (v516291 g e.2.1) (mid g e.2.2) := rfl

theorem w063126 (s : w379801 g) (i : Fin 2) (b : Bool) :
    w134817 (w544040 s (i, b)) = v749107 i (v516291 g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> simp [w652622, w544040]

theorem w285281 (s : w379801 g) (j : Fin 2) : |w917702 s j| ≤ 2 :=
  w113734 (s j)

theorem w925720 (e : w552288 g) (j : Fin 2) : |w134817 e j| ≤ 2 := by
  rw [w652622]
  exact w499562 _ (w788705 (Nat.lt_succ_iff.mp e.2.1.isLt)) (w113734 _) j

theorem w934271 (α : w379801 (2 * m)) (i : Fin 2) (b : Bool) : w301100 (target α (i, b)) =
    v749107 i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (α 0).pos; omega)
  simp only [w301100, v749107, target]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring

theorem w052316 (e : v879065 (2 * m)) :
    w301100 (w545243 e) = v749107 e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  obtain ⟨i, b, r⟩ := e
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := r.pos; omega)
  simp only [w301100, v749107, w545243]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring

theorem w352551 (e : v879065 g) :
    w134817 (v614483 e) = v749107 e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  obtain ⟨i, b, r⟩ := e
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.pos.ne'
  rw [w652622]
  cases b <;> simp [v614483, v516291, mul_div_assoc, hg] <;> norm_num

theorem w642645 (e : v879065 (2 * m * h)) :
    dist (w134817 (v614483 e)) (w301100 (w545243 (w387122 e))) ≤ 1 / m := by
  obtain ⟨i, b, r⟩ := e
  rw [w352551, w052316]
  refine (w311679 _ _ _ _ _).trans ?_
  have := w307746 r
  have key : |mid (2 * m * h) r - (((r.divNat : ℕ) : ℝ) / m - 1)| ≤ 1 / m := by
    rw [abs_of_nonneg this.1]; exact this.2
  cases b <;> simpa [w387122] using key

theorem w390818 (s : w379801 (2 * m * h)) (l : w651222) :
    |dist (w917702 s) (w301100 (target (v382616 s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  obtain ⟨hu0, hu1⟩ := w307746 (s i)
  obtain ⟨w961853, hv1⟩ := w307746 (s i.rev)
  have hσ : (if b then 1 else -1 : ℝ) = 1 ∨ (if b then 1 else -1 : ℝ) = -1 := by cases b <;> simp
  rw [w770331 s i, w934271, abs_le]
  simp only [v382616]
  generalize (if b then 1 else -1 : ℝ) = σ at *
  generalize mid (2 * m * h) (s i) = x at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = x' at *
  have : 2 / (m : ℝ) = 2 * (1 / m) := by ring
  refine ⟨le_trans ?_ (sub_le_sub_right (w896109 ..) 1),
    (sub_le_sub_right (w311679 ..) 1).trans ?_⟩ <;> try rw [abs_of_nonneg w961853]
  all_goals rcases abs_cases (x - (x' + σ)) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;>
    rcases hσ with rfl | rfl <;> linarith

theorem w666033 (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m))
    (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (v749107 i (v516291 (2 * m * h) (a * h)) (mid (2 * m * h) r))
          (w301100 (target (v963957 i a r.divNat) (i, b))) -
        dist (v749107 i (v516291 (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (w301100 (target (v963957 i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by have := r.pos; simp [h0] at this
  have hμ : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  have hμ0 : 0 ≤ 1 / (m : ℝ) := by positivity
  obtain ⟨w961853, hv1⟩ := w307746 r
  have hsq := pow_le_pow_left₀ w961853 hv1 2
  rw [w878848 hh, w878848 hh, w934271, w528375, w233326, Nat.cast_succ, add_div,
    add_sub_right_comm, ← one_div_pow]
  generalize 1 / (m : ℝ) = μ at *
  generalize ((a : ℕ) : ℝ) / m - 1 = x
  cases b
  · rw [if_neg Bool.false_ne_true, neg_one_mul, neg_sub]
    refine le_trans ?_ (sub_le_sub (w896109 ..) (w958406 _ _ _ ?_)) <;>
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, sub_neg_eq_add, neg_neg, abs_one,
        abs_of_nonneg (by linarith : 0 ≤ μ + 1)] <;> linarith
  · rw [if_pos rfl, one_mul]
    refine le_trans ?_ (sub_le_sub (w896109 ..) (w958406 _ _ _ ?_)) <;>
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, abs_neg, abs_one, abs_sub_comm μ 1,
        abs_of_nonneg (by linarith : 0 ≤ 1 - μ)] <;> linarith

end w357961.w080086.w349568
