module
public import P.M02563

@[expose] public section

namespace w439130.w966260.w930355

section
variable {L : Type} [Field L]

theorem w435146 (t : ℝ) : max (-t) 0 - max t 0 = -t := by
  rcases le_total t 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

theorem w180835 (w085426 : AbsoluteValue L ℝ) {y : L} (h1 : y ≠ 1)
    (h : 1 / 2 ≤ w085426 (1 - y)) :
    w173320 (fun z => -Real.log (w085426 z)) y + Real.log (w085426 y) ≤ Real.log 2 := by
  have hb : 0 < w085426 (1 - y) := w085426.pos (sub_ne_zero.mpr (Ne.symm h1))
  have w463900 : -Real.log 2 ≤ Real.log (w085426 (1 - y)) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by rw [inv_eq_one_div]; exact h)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := w435146 (Real.log (w085426 y))
  show max (-Real.log (w085426 y)) 0 + max (-Real.log (w085426 (1 - y))) 0 - max (- -Real.log (w085426 y)) 0 +
    Real.log (w085426 y) ≤ Real.log 2
  rw [neg_neg]
  have : max (-Real.log (w085426 (1 - y))) 0 ≤ Real.log 2 := max_le (by linarith) h2.le
  linarith

theorem w856985 (w085426 : AbsoluteValue L ℝ) {y : L} (h1 : y ≠ 1)
    (h : w085426 (1 - y) < 1 / 2) :
    w173320 (fun z => -Real.log (w085426 z)) y + Real.log (w085426 (1 - y)) ≤ Real.log 2 := by
  have hb : 0 < w085426 (1 - y) := w085426.pos (sub_ne_zero.mpr (Ne.symm h1))
  have w631905 : (1 : ℝ) ≤ w085426 y + w085426 (1 - y) := by
    have e : y + (1 - y) = 1 := by ring
    have := w085426.add_le y (1 - y)
    rwa [e, w085426.map_one] at this
  have hlb : Real.log (w085426 (1 - y)) < 0 := Real.log_neg hb (by linarith)
  have hla : -Real.log 2 < Real.log (w085426 y) := by
    rw [← Real.log_inv]
    exact Real.log_lt_log (by norm_num) (by rw [inv_eq_one_div]; linarith)
  have hm := w435146 (Real.log (w085426 y))
  show max (-Real.log (w085426 y)) 0 + max (-Real.log (w085426 (1 - y))) 0 - max (- -Real.log (w085426 y)) 0 +
    Real.log (w085426 (1 - y)) ≤ Real.log 2
  rw [neg_neg, max_eq_left (by linarith : (0 : ℝ) ≤ -Real.log (w085426 (1 - y)))]
  linarith

theorem w787271 (w085426 : AbsoluteValue L ℝ) {N : L} (hN : N ≠ 0) {y : L} (hy : y ≠ 0)
    (h1 : y ≠ 1) :
    ∃ u : Fin 3, w228258 u y ≠ 0 ∧ w172581 u y ≠ 0 ∧
      w173320 (fun z => -Real.log (w085426 z)) y - (Real.log 2 - Real.log (w085426 N)) ≤
        Real.log (w085426 (N * w172581 u y / w228258 u y)) := by
  have ha : 0 < w085426 y := w085426.pos hy
  have hb' : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hn : 0 < w085426 N := w085426.pos hN
  have c0 : w228258 (0 : Fin 3) y = y := rfl
  have d0 : w172581 (0 : Fin 3) y = 1 := rfl
  have c1 : w228258 (1 : Fin 3) y = 1 - y := rfl
  have d1 : w172581 (1 : Fin 3) y = -1 := rfl
  by_cases h : 1 / 2 ≤ w085426 (1 - y)
  · refine ⟨0, by rw [c0]; exact hy, by rw [d0]; exact one_ne_zero, ?_⟩
    rw [c0, d0, mul_one, map_div₀, Real.log_div hn.ne' ha.ne']
    have := w180835 w085426 h1 h
    linarith
  · push_neg at h
    refine ⟨1, by rw [c1]; exact hb', by rw [d1]; exact neg_ne_zero.mpr one_ne_zero, ?_⟩
    have e : N * -1 / (1 - y) = -(N / (1 - y)) := by ring
    rw [c1, d1, e, AbsoluteValue.map_neg, map_div₀, Real.log_div hn.ne' (w085426.pos hb').ne']
    have := w856985 w085426 h1 h
    linarith

def w404393 {d : ℕ} (u : Fin 3) (i : Fin d) : v719381 d :=
  ⟨1, u, i, ⟨0, Nat.factorial_pos d⟩, false⟩

theorem w525262 {d : ℕ} (ζ : L) (x : Fin d → L) (u : Fin 3) (i : Fin d) :
    (w404393 u i).v929462 ζ x = (d.factorial : L) * w228258 u (x i) := by
  simp [w404393, v719381.v929462]

theorem w682703 {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (u : Fin 3)
    (i : Fin d) :
    (w404393 u i).w466165 ζ x g = ((d.factorial : L) * w172581 u (x i)) • g i := by
  ext k
  simp [w404393, v719381.w466165, Finset.sum_apply, mul_assoc]

theorem w369973 {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (u : Fin 3)
    (i : Fin d) (hN : (d.factorial : L) ≠ 0) (hu : w228258 u (x i) ≠ 0) :
    ((d.factorial : L) / (w404393 u i).v929462 ζ x) • (w404393 u i).w466165 ζ x g =
      ((d.factorial : L) * w172581 u (x i) / w228258 u (x i)) • g i := by
  rw [w525262, w682703, smul_smul]
  congr 1
  field_simp

end

theorem w232753 : w079235 := by
  intro L _ _ d s ζ x g A w085426 hx w557112
  have hN : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  choose u hu0 hu1 hu using fun a : Fin s => w787271 w085426 hN (hx (A a)).1 (hx (A a)).2
  set c : Fin s → L := fun a => (d.factorial : L) * w172581 (u a) (x (A a)) / w228258 (u a) (x (A a))
    with hc
  have hc0 : ∀ a, c a ≠ 0 := fun a => div_ne_zero (mul_ne_zero hN (hu1 a)) (hu0 a)
  have w083319 : v882934 ζ x g (fun a => w404393 (u a) (A a)) =
      (∏ a, c a) * (Matrix.of fun a => g (A a)).det := by
    unfold v882934
    have hM : (Matrix.of fun a => ((d.factorial : L) / (w404393 (u a) (A a)).v929462 ζ x) •
        (w404393 (u a) (A a)).w466165 ζ x g) = Matrix.diagonal c * Matrix.of fun a => g (A a) := by
      ext a k
      rw [Matrix.of_apply, w369973 ζ x g (u a) (A a) hN (hu0 a), Matrix.diagonal_mul]
      simp [hc]
    rw [hM, Matrix.det_mul, Matrix.det_diagonal]
  have w728137 : (∏ a, c a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hc0 a
  refine ⟨fun a => w404393 (u a) (A a), fun a => ⟨rfl, fun h => by simp [w404393] at h⟩, ?_, ?_⟩
  · rw [w083319]; exact mul_ne_zero w728137 w557112
  · rw [w083319, map_mul, map_prod, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun a _ => (w085426.pos (hc0 a)).ne') (w085426.pos w557112).ne',
      Real.log_prod fun a _ => (w085426.pos (hc0 a)).ne']
    have hs : ∑ a, (w173320 (fun y => -Real.log (w085426 y)) (x (A a)) -
        (Real.log 2 - Real.log (w085426 ((d.factorial : ℕ) : L)))) ≤ ∑ a, Real.log (w085426 (c a)) :=
      Finset.sum_le_sum fun a _ => hu a
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith

end w439130.w966260.w930355
