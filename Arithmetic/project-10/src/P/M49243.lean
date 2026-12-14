module
public import P.M54080

@[expose] public section

namespace w387988

open w351061 Real

section w920155

variable {A : Type*} [AddCommGroup A] {q : A → ℝ}

private lemma w273900 (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) :
    q 0 = 0 := by
  have h := hq 0 0
  simp only [add_zero, sub_zero] at h
  linarith

private lemma w665981 (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x : A) : q (x + x) = 4 * q x := by
  have h := hq x x
  rw [sub_self, w273900 hq] at h
  linarith

private lemma w958281 (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x y z : A) :
    q (x + y + z) = q (x + y) + q (x + z) + q (y + z) - q x - q y - q z := by
  have h₁ := hq (x + z) y
  have h₂ := hq (y + z) x
  have h₃ := hq z (x - y)
  have h₄ := hq x y
  rw [show x + z + y = x + y + z by abel] at h₁
  rw [show y + z + x = x + y + z by abel] at h₂
  rw [show z + (x - y) = x + z - y by abel, show z - (x - y) = y + z - x by abel] at h₃
  linarith

private noncomputable def w534940 (q : A → ℝ) (x y : A) : ℝ :=
  (q (x + y) - q x - q y) / 2

private lemma w430731
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (x y z : A) :
    w534940 q (x + y) z = w534940 q x z + w534940 q y z := by
  unfold w534940
  linarith [w958281 hq x y z]

private lemma w540659 (x y : A) :
    w534940 q x y = w534940 q y x := by
  unfold w534940
  rw [add_comm x y]
  ring

private noncomputable def w387229
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (z : A) : A →+ ℝ :=
  AddMonoidHom.mk' (fun x => w534940 q x z)
    (fun x y => w430731 hq x y z)

private lemma w916190 {k : ℕ}
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (v : Fin k → ℤ) (P : Fin k → A)
    (z : A) :
    w534940 q (∑ i, v i • P i) z =
      ∑ i, (v i : ℝ) * w534940 q (P i) z := by
  have h := map_sum (w387229 hq z) (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at h
  exact h

private lemma w279419 {k : ℕ}
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (v : Fin k → ℤ) (P : Fin k → A) :
    q (∑ i, v i • P i) =
      ∑ i, ∑ j, Matrix.of (fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) i j *
        (v i : ℝ) * (v j : ℝ) := by
  have w547274 : ∀ x, q x = w534940 q x x := fun x => by
    unfold w534940
    rw [w665981 hq]
    ring
  rw [w547274, w916190 hq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w540659, w916190 hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [w540659, Matrix.of_apply]
  unfold w534940
  ring

end w920155

private lemma w101323 (w147258 : w516861) (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    0 < w822358 W := by
  have w557343 : 0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
    by_contra h
    push Not at h
    have h₄ : W.c₄ = 0 := by
      by_contra h'
      have := pow_pos (abs_pos.2 h') 3
      linarith [le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)]
    have h₆ : W.c₆ = 0 := by
      by_contra h'
      have := pow_pos (abs_pos.2 h') 2
      rw [sq_abs] at this
      linarith [le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)]
    have hrel := W.c_relation
    rw [h₄, h₆] at hrel
    apply hΔ
    linarith
  have := w147258 W hΔ
  have hpos : 0 < (1 / 3 : ℝ) * max (|W.c₄| ^ 3) (W.c₆ ^ 2) ^ (-(1 / 12 : ℝ)) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos w557343 _)
  linarith

private lemma w280087 {A : Type*} [AddCommGroup A] {k : ℕ} {P : Fin k → A}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (w573381 : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro h
  obtain ⟨n, hn, w143865⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
  have w264725 := Fintype.linearIndependent_iff.1 hP (fun i => (n : ℤ) * v i) (by
    rw [← w143865, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, natCast_zsmul])
  apply w573381
  funext i
  have := w264725 i
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' (by exact_mod_cast hn.ne')
  · exact h'

private lemma w102582 {k : ℕ} (U : GL (Fin k) ℤ) (l : Fin k) :
    (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
  intro h
  have w557112 := congrArg Matrix.det U.mul_inv
  rw [Matrix.det_mul, Matrix.det_one,
    Matrix.det_eq_zero_of_row_eq_zero l (fun j => congrFun h j), zero_mul] at w557112
  exact zero_ne_one w557112

private lemma w376640 {A : Type*} [AddCommGroup A] {k : ℕ} (U : GL (Fin k) ℤ)
    (P : Fin k → A) :
    Submodule.span ℤ (Set.range fun l => ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i) =
      Submodule.span ℤ (Set.range P) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hU : U.inv * (U : Matrix (Fin k) (Fin k) ℤ) = 1 := U.inv_val
    have hP : ∑ l, U.inv i l • ∑ m, (U : Matrix (Fin k) (Fin k) ℤ) l m • P m = P i := by
      calc _ = ∑ m, (U.inv * (U : Matrix (Fin k) (Fin k) ℤ)) i m • P m := by
            simp_rw [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
            exact Finset.sum_comm
        _ = P i := by rw [hU]; simp [Matrix.one_apply]
    rw [← hP]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private lemma w763366 {h C X : ℝ} {d e k : ℕ} (hd : 0 < (d : ℝ)) (hh : 0 ≤ h)
    (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hle : h * (log 2 / d) ^ (k - 1) ≤ (4 / 3 : ℝ) ^ e * (C * X)) :
    h ≤ 2 ^ e * C * (2 * d) ^ (k - 1) * X := by
  have w463900 : (1 : ℝ) ≤ 2 * log 2 := by linarith [Real.log_two_gt_d9]
  have w313712 : (1 : ℝ) ≤ (2 * log 2) ^ (k - 1) := one_le_pow₀ w463900
  have hsplit : (2 * log 2) ^ (k - 1) = (log 2 / d) ^ (k - 1) * (2 * d) ^ (k - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
  have w954857 : (4 / 3 : ℝ) ^ e ≤ 2 ^ e := pow_le_pow_left₀ (by norm_num) (by norm_num) e
  have w469865 : 0 ≤ (2 * (d : ℝ)) ^ (k - 1) := by positivity
  calc h ≤ h * (2 * log 2) ^ (k - 1) := le_mul_of_one_le_right hh w313712
    _ = h * (log 2 / d) ^ (k - 1) * (2 * d) ^ (k - 1) := by rw [hsplit]; ring
    _ ≤ (4 / 3 : ℝ) ^ e * (C * X) * (2 * d) ^ (k - 1) := mul_le_mul_of_nonneg_right hle w469865
    _ ≤ 2 ^ e * (C * X) * (2 * d) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w954857 (by positivity)) w469865
    _ = 2 ^ e * C * (2 * d) ^ (k - 1) * X := by ring

theorem w485418 : w647114 := by
  intro S d s w858625 w147258 w742125 w361493 w634877 w846492 k n W L M f G θ hW hG hθ P hP w064394
  obtain ⟨hc, w634877⟩ := w634877
  have hd : (0 : ℝ) < d := one_div_pos.mp hc
  set c : ℝ := 1 / (d : ℝ)
  have hμ : 0 < c * log 2 := mul_pos hc (Real.log_pos (by norm_num))
  have w517617 : c * log 2 = log 2 / d := by simp only [c]; ring
  obtain ⟨hΔ, w159613, -, -, -⟩ := id hW
  set X := (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))
  set C₀ : ℝ := (S k 0 n : ℝ)
  have w501073 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.map_Δ] using hΔ
  have w976298 := w101323 w147258 _ w501073
  set Ω := w822358 (W.map (Int.castRingHom ℝ))
  have hR : v292456 (W.baseChange ℚ) P ≤ C₀ * X := by
    have h0 := w858625 k 0 n W L M f G θ hW hG hθ ![] linearIndependent_empty_type
    have w109371 : v292456 (W.baseChange ℚ) (![] : Fin 0 → (W.baseChange ℚ).toAffine.Point) = 1 :=
      Matrix.det_fin_zero
    rw [w109371, mul_one] at h0
    have h1 : Ω * v292456 (W.baseChange ℚ) P ≤ Ω * (C₀ * X) := by
      have := w064394.trans h0
      linarith
    exact le_of_mul_le_mul_left h1 w976298
  obtain ⟨A, B, e, hdisc, w418967, -, he⟩ := w742125 W hΔ w159613
  set q := w663271 (W.baseChange ℚ)
  have hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y := fun x y => by
    rw [he, he, he, he, map_add, map_sub]
    exact w361493 A B hdisc _ _
  have w800715 : ∀ x, ¬ IsOfFinAddOrder x → c * log 2 ≤ q x := fun x hx => by
    rw [he]
    have hfin : ¬ IsOfFinAddOrder (e x) := fun h' => hx (by
      obtain ⟨m, hm, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h'
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, ?_⟩
      rw [← map_nsmul] at hm0
      exact e.injective (hm0.trans (map_zero e).symm))
    have hsize : log 2 ≤ w444119 A B :=
      Real.log_le_log (by norm_num) (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left hsize hc.le).trans (w634877 A B hdisc w418967 _ hfin)
  obtain ⟨U, hU⟩ := w846492 k (Matrix.of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2)
    (c * log 2) (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      rw [add_comm (P j) (P i)]
      ring) hμ (fun v w573381 => by
      rw [← w279419 hq]
      exact w800715 _ (w280087 hP w573381))
  set Q : Fin k → (W.baseChange ℚ).toAffine.Point :=
    fun l => ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have hQ : ∀ l, q (Q l) = ∑ i, ∑ j,
      Matrix.of (fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) i j *
        ((U : Matrix (Fin k) (Fin k) ℤ) l i : ℝ) * ((U : Matrix (Fin k) (Fin k) ℤ) l j : ℝ) :=
    fun l => w279419 hq _ P
  have w965036 : ∀ l, c * log 2 ≤ q (Q l) := fun l =>
    w800715 _ (w280087 hP (w102582 U l))
  have w728137 : ∏ l, q (Q l) ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * (C₀ * X) := by
    simp_rw [hQ]
    refine hU.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact hR
  refine ⟨Q, w376640 U P, fun l => ?_⟩
  have w313138 : q (Q l) * (c * log 2) ^ (k - 1) ≤ ∏ m, q (Q m) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    refine mul_le_mul_of_nonneg_left ?_ (hμ.le.trans (w965036 l))
    calc (c * log 2) ^ (k - 1) = ∏ _m ∈ Finset.univ.erase l, c * log 2 := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
            Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ m ∈ Finset.univ.erase l, q (Q m) :=
          Finset.prod_le_prod₀ (fun _ _ => hμ.le) (fun m _ => w965036 m)
  have hX : 0 ≤ X := by positivity
  have hC₀ : 0 ≤ C₀ := Nat.cast_nonneg _
  rw [w517617] at w313138
  have w137697 := w763366 hd (hμ.le.trans (w965036 l)) hC₀ hX (w313138.trans w728137)
  unfold w423620
  push_cast
  exact w137697

end w387988
