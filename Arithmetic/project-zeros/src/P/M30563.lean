module

public import P.M87689
public import P.M37047
import P.M65961

@[expose] public section

open Finset

namespace w357961

namespace w080086.v640539
variable {g m : ℕ}

theorem w499873 (a b : v297605) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_abs (a 0 - b 0), sq_abs (a 1 - b 1),
    mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

theorem w285281 (s : w379801 g) (i : Fin 2) : |w917702 s i| ≤ 2 := w349568.w285281 s i

theorem w925720 (e : w552288 g) (i : Fin 2) : |w134817 e i| ≤ 2 :=
  w349568.w925720 e i

theorem w902856 (s : w379801 g) (l : w651222) :
    |w917702 s 0 - w134817 (w544040 s l) 0| + |w917702 s 1 - w134817 (w544040 s l) 1| = 1 / g := by
  obtain ⟨i, b⟩ := l
  rw [w349568.w770331 s i, w349568.w063126, w349568.w055912]
  cases b <;> simp [w349568.w472177, w349568.w626097]

theorem w759081 (p : w566519 m) (i : Fin 2) : |w301100 p i| ≤ 2 := by
  show |(p i : ℝ) / m - 2| ≤ 2
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast Nat.lt_succ_iff.1 (p i).2
  have h4 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (by positivity) (by norm_num) h
  exact abs_le.2 ⟨by linarith [show 0 ≤ (p i : ℝ) / m by positivity], by linarith⟩

theorem w874512 (hm : 0 < m) (a b : Bool) :
    w301100 (v394629 m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i; fin_cases i <;> cases a <;> cases b <;> simp [w301100, v394629, hm'] <;> norm_num

def v903378 (m : ℕ) : w566519 m := fun _ => ⟨2 * m, by omega⟩

theorem w210660 (hm : 0 < m) {d : w566519 m → w566519 m → ℝ} (hd : v026118 d) (p : w566519 m) :
    d (v903378 m) p ≤ 4 := by
  refine (hd _ _ fun a b h => ?_).trans ((w499873 _ _).trans ?_)
  · have h0 := congrFun (Prod.ext_iff.1 h).1 0
    cases a <;> simp [v903378, v394629, Fin.ext_iff] at h0 <;> omega
  · have hm' : (m : ℝ) ≠ 0 := by positivity
    have h0 : ∀ i, w301100 (v903378 m) i = 0 := fun i => by
      show (((2 * m : ℕ) : ℝ)) / m - 2 = 0
      field_simp; push_cast; ring
    rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [w759081 p 0, w759081 p 1]

private theorem w669583 (hm : 0 < m) {a b a' b' : Bool} (h : v394629 m a b = v394629 m a' b') :
    a = a' ∧ b = b' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [v394629, Fin.ext_iff] at h0 h1 ⊢ <;> omega

private theorem w050013 (hm : 0 < m) {d : w566519 m → w566519 m → ℝ} (hd : v026118 d)
    {a b a' b' : Bool} (h : a = a' ∨ b = b') : d (v394629 m a b) (v394629 m a' b') ≤ 4 := by
  refine (hd _ _ fun c e h' => ?_).trans ((w499873 _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    obtain ⟨rfl, rfl⟩ := w669583 hm h1
    obtain ⟨rfl, rfl⟩ := w669583 hm h2
    cases a <;> cases b <;> simp at h
  · rw [w874512 hm, w874512 hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h <;> norm_num

theorem w144633 (hm : 0 < m) (F : v412880 (w566519 m)) (hd : v026118 F.d) :
    w461774 F.d ≤ 8 * √2 := by
  have q := F.w098123 (v394629 m true true) (v394629 m true false) (v394629 m false false)
    (v394629 m false true)
  have sq : ∀ {a b a' b' : Bool}, (a = a' ∨ b = b') →
      F.d (v394629 m a b) (v394629 m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.w147118 _ _) (w050013 hm hd h) 2
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  unfold w461774
  nlinarith [sq (a := true) (b := true) (a' := true) (b' := false) (Or.inl rfl),
    sq (a := true) (b := false) (a' := false) (b' := false) (Or.inr rfl),
    sq (a := false) (b := false) (a' := false) (b' := true) (Or.inl rfl),
    sq (a := false) (b := true) (a' := true) (b' := true) (Or.inr rfl),
    sq_nonneg (F.d (v394629 m true true) (v394629 m false false)
      - F.d (v394629 m true false) (v394629 m false true))]

end w080086.v640539

end w357961
