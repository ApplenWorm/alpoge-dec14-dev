module

public import P.M87689
public import P.M37047

@[expose] public section

open Finset

namespace w357961

namespace w080086.v640539
variable {g m : ℕ}

theorem w499873 (a b : v297605) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

private theorem w922852 {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 2 * g) : |-1 + x / g| ≤ 2 := by
  have h1 : 0 ≤ x / g := by positivity
  have h2 : x / g ≤ 2 := div_le_of_le_mul₀ (Nat.cast_nonneg g) zero_le_two h
  rw [abs_le]
  constructor <;> linarith

private theorem w587231 (j : Fin g) : 2 * (j : ℝ) + 1 ≤ 2 * g := by
  have : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.2
  linarith

theorem w285281 (s : w379801 g) (i : Fin 2) : |w917702 s i| ≤ 2 :=
  w922852 (by positivity) (w587231 (s i))

theorem w925720 (e : w552288 g) (i : Fin 2) : |w134817 e i| ≤ 2 := by
  have h : (e.2.1 : ℝ) ≤ g := by exact_mod_cast e.2.1.is_le
  simp only [w134817]
  split_ifs
  · exact w922852 (by positivity) (by linarith)
  · exact w922852 (by positivity) (w587231 e.2.2)

theorem w902856 (s : w379801 g) (l : w651222) :
    |w917702 s 0 - w134817 (w544040 s l) 0| + |w917702 s 1 - w134817 (w544040 s l) 1| = 1 / g := by
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  have fwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * (x + 1) / g| = 1 / g := fun x => by
    rw [abs_sub_comm, ← abs_of_nonneg hg]; congr 1; ring
  have bwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * x / g| = 1 / g := fun x => by
    rw [← abs_of_nonneg hg]; congr 1; ring
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> simp [w917702, w134817, w544040, -one_div, fwd, bwd]

theorem w759081 (p : w566519 m) (i : Fin 2) : |w301100 p i| ≤ 2 := by
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast (p i).is_le
  have h1 : 0 ≤ (p i : ℝ) / m := by positivity
  have h2 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (Nat.cast_nonneg m) zero_le_four h
  simp only [w301100]
  rw [abs_le]
  constructor <;> linarith

theorem w874512 (hm : 0 < m) (a b : Bool) :
    w301100 (v394629 m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have : (m : ℝ) ≠ 0 := by positivity
  ext i
  fin_cases i <;> cases a <;> cases b <;> simp [w301100, v394629, this] <;> norm_num

def v903378 (m : ℕ) : w566519 m := fun _ => ⟨2 * m, by omega⟩

theorem w210660 (hm : 0 < m) {d : w566519 m → w566519 m → ℝ} (hd : v026118 d) (p : w566519 m) : d (v903378 m) p ≤ 4 := by
  have h0 : ∀ i, w301100 (v903378 m) i = 0 := fun i => by
    have : (m : ℝ) ≠ 0 := by positivity
    simp [w301100, v903378, this]
  refine (hd _ _ fun a b h => ?_).trans ((w499873 _ _).trans ?_)
  · have := congrArg (fun w837989 => (w837989.1 0 : ℕ)) h
    cases a <;> simp [v903378, v394629] at this <;> omega
  · rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [w759081 p 0, w759081 p 1]

private theorem w669583 (hm : 0 < m) {a b a' b' : Bool} (h : v394629 m a b = v394629 m a' b') : a = a' ∧ b = b' := by
  have h0 := congrArg (fun p => (p 0 : ℕ)) h
  have h1 := congrArg (fun p => (p 1 : ℕ)) h
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [v394629] at h0 h1 ⊢ <;> omega

private theorem w050013 (hm : 0 < m) {d : w566519 m → w566519 m → ℝ} (hd : v026118 d) {a b a' b' : Bool}
    (h : a = a' ∨ b = b') : d (v394629 m a b) (v394629 m a' b') ≤ 4 := by
  refine (hd _ _ fun a₀ b₀ h₀ => ?_).trans ((w499873 _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h₀
    obtain ⟨rfl, rfl⟩ := w669583 hm h1
    obtain ⟨rfl, rfl⟩ := w669583 hm h2
    simp at h
  · rw [w874512 hm, w874512 hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h ⊢ <;> norm_num

theorem w144633 (hm : 0 < m) (F : v412880 (w566519 m)) (hd : v026118 F.d) : w461774 F.d ≤ 8 * √2 := by
  have sq : ∀ {a b a' b' : Bool}, a = a' ∨ b = b' → F.d (v394629 m a b) (v394629 m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.w147118 ..) (w050013 hm hd h) 2
  have hq := F.w098123 (v394629 m true true) (v394629 m true false) (v394629 m false false) (v394629 m false true)
  have h1 := sq (a := true) (b := true) (a' := true) (b' := false) (.inl rfl)
  have h2 := sq (a := true) (b := false) (a' := false) (b' := false) (.inr rfl)
  have h3 := sq (a := false) (b := false) (a' := false) (b' := true) (.inl rfl)
  have h4 := sq (a := false) (b := true) (a' := true) (b' := true) (.inr rfl)
  unfold w461774
  generalize F.d (v394629 m true true) (v394629 m false false) = x at hq ⊢
  generalize F.d (v394629 m true false) (v394629 m false true) = y at hq ⊢
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (x - y)]

end w080086.v640539

end w357961
