import P.M83655

noncomputable section
namespace w439130.w078010
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 v896959
open w439130.w906888 w439130.v274497
open w351061 (ht)

variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

private theorem w998942 {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) :
    a ≤ (⌈a / l⌉₊ : ℝ) * l ∧ (⌈a / l⌉₊ : ℝ) * l ≤ a + l := by
  have h1 := Nat.le_ceil (a / l)
  have h2 := Nat.ceil_lt_add_one (div_nonneg ha hl.le)
  constructor
  · calc a = a / l * l := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hl.le
  · calc (⌈a / l⌉₊ : ℝ) * l ≤ (a / l + 1) * l := mul_le_mul_of_nonneg_right h2.le hl.le
      _ = a + l := by field_simp

private theorem w938747 (d : w329416 F s r) (hx : 0 ≤ d.J / (10 * d.K * d.T)) :
    d.J / (10 * d.K * d.T) ≤ d.w220600 ∧ d.w220600 ≤ d.J / (10 * d.K * d.T) + 1 := by
  set x := d.J / (10 * d.K * d.T) with w099048
  have hc : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hc' : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have he1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have w441559 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have w974735 : Real.exp x + 1 ≤ Real.exp (x + 1) := by
    rw [Real.exp_add]; nlinarith
  have hpos : 0 < (⌈Real.exp x⌉₊ : ℝ) := lt_of_lt_of_le (Real.exp_pos x) hc
  unfold w329416.w220600 w329416.v563462
  rw [← w099048]
  constructor
  · calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos x) hc
  · calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (Real.exp (x + 1)) :=
          Real.log_le_log hpos (hc'.le.trans w974735)
      _ = x + 1 := Real.log_exp _

private def w060276 (d : w329416 F s r) (n : ℕ) : ℝ := if h : n < s then d.L ⟨n, h⟩ else 0

private theorem w575100 (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ i : Fin n with i.val < m, f i = ∑ i ∈ Finset.range m, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < m then f i else 0) n,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem w272408 (d : w329416 F s r) {j : ℕ} (hj : j ≤ s) :
    ∑ k : Fin s with k.val < j, d.L k = ∑ i ∈ Finset.range j, w060276 d i := by
  rw [← w575100 (w060276 d) hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [w060276, k.2]

private theorem w189328 (d : w329416 F s r) (hl : 0 < d.w220600) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (i : Fin (s + r)) (hij : i.val < j) (his : i.val < s) :
    d.L ⟨i, his⟩ + ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.w220600 ∧
      (d.size j i : ℝ) * d.w220600 ≤ d.L ⟨i, his⟩ +
          ((s + r) ^ 2 : ℕ) * Real.log 2 + d.w220600 := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold w329416.size
  rw [dite_eq_left ⟨hij, his⟩, max_eq_left (hL _).le]
  exact w998942 (add_nonneg (hL _).le hN) hl

private theorem w430475 (d : w329416 F s r) (hl : 0 < d.w220600) {j : ℕ} (i : Fin (s + r))
    (hij : ¬ i.val < j) :
    ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.w220600 ∧
      (d.size j i : ℝ) * d.w220600 ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 + d.w220600 := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold w329416.size
  rw [dite_eq_right (fun h => hij h.1)]
  exact w998942 hN hl

private theorem v022012 (d : w329416 F s r) (hl : 0 < d.w220600) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (hj : j ≤ s) (i : Fin (s + r)) :
    (d.size j i : ℝ) * d.w220600 ≤
      (if i.val < j then w060276 d i else 0) + (((s + r) ^ 2 : ℕ) * Real.log 2 + d.w220600) := by
  by_cases hij : i.val < j
  · have his : i.val < s := by omega
    have := (w189328 d hl hL    i hij his).2
    simp only [ite_eq_left hij, w060276, dite_eq_left his]
    linarith
  · have := (w430475 d hl i hij).2
    simp only [ite_eq_right hij]
    linarith

private theorem v178326 (d : w329416 F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : c ≤ d.L m) : (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ m := by
  calc (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ (Finset.Iio m).card := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_Iio]
        by_contra w815056
        exact absurd (h.trans (hmono (not_lt.mp w815056))) (not_le.mpr hk)
    _ = m := Fin.card_Iio m

private theorem w673379 (d : w329416 F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : d.L m < c) : m.val + 1 ≤ (Finset.univ.filter fun k : Fin s => d.L k < c).card := by
  calc m.val + 1 = (Finset.Iic m).card := (Fin.card_Iic m).symm
    _ ≤ _ := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_Iic] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_lt (hmono hk) h

private theorem w399866 (d : w329416 F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : d.first ≤ m) : 2 * d.K * d.J ≤ d.L m := by
  by_contra h
  have h1 := w673379 d hmono _ m (not_le.mp h)
  have h2 : (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card ≤ d.first :=
    le_max_right _ _
  omega

private theorem w969181 (d : w329416 F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : m.val < d.first) : d.L m < 2 * d.K * d.J ∨ m.val = 0 := by
  by_cases h : d.L m < 2 * d.K * d.J
  · exact Or.inl h
  · right
    have h1 := v178326 d hmono _ m (not_lt.mp h)
    have h2 : d.first ≤ max 1 m.val := max_le_max le_rfl h1
    have h3 : m.val < max 1 m.val := lt_of_lt_of_le hm h2
    rcases le_total 1 m.val with h4 | h4
    · rw [max_eq_right h4] at h3; omega
    · omega

private theorem w162540 (d : w329416 F s r) (j : ℕ) : d.w316019 (j + 1) ≤ d.w316019 j := by
  conv_rhs => rw [w329416.w316019]
  split_ifs with h
  · rw [w329416.w316019, ite_eq_left (by omega)]
  · omega

private theorem w554523 (d : w329416 F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    d.w316019 (j - 1) = d.w316019 j + (2 * d.w316019 j + 1) * (j + 1) + 1 + 11 * (d.K + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, w329416.w316019, ite_eq_right (by omega)]

private theorem w264579 (d : w329416 F s r) (m : ℕ) : ∀ j, j + m = s →
    (j + 2).factorial * (d.w316019 j + 6 * (d.K + 1)) ≤
      2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  induction m with
  | zero =>
    intro j hj
    subst hj
    have : d.w316019 (j + 0) = d.y := by rw [w329416.w316019, ite_eq_left le_rfl]
    simp only [add_zero] at this ⊢
    rw [this]; simp
  | succ m ih =>
    intro j hj
    have h1 := ih (j + 1) (by omega)
    have w799057 : d.w316019 j = d.w316019 (j + 1) + (2 * d.w316019 (j + 1) + 1) * (j + 2) + 1 +
        11 * (d.K + 1) := by
      rw [w329416.w316019, ite_eq_right (by omega)]
    have hz : d.w316019 j + 6 * (d.K + 1) ≤ 2 * (j + 3) * (d.w316019 (j + 1) + 6 * (d.K + 1)) := by
      rw [w799057]; nlinarith
    have hf : (j + 1 + 2).factorial = (j + 3) * (j + 2).factorial := by
      rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ]
    calc (j + 2).factorial * (d.w316019 j + 6 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.w316019 (j + 1) + 6 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ hz
      _ = 2 * ((j + 1 + 2).factorial * (d.w316019 (j + 1) + 6 * (d.K + 1))) := by rw [hf]; ring
      _ ≤ 2 * (2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1))) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (m + 1) * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by ring

private theorem w354937 (d : w329416 F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    6 * (d.w316019 j + 6 * (d.K + 1)) ≤ 2 ^ s * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  have h := w264579 d (s - j) j (by omega)
  have hf : 6 ≤ (j + 2).factorial := by
    calc 6 = (1 + 2).factorial := by decide
      _ ≤ _ := Nat.factorial_le (by omega)
  have hp : 2 ^ (s - j) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 6 * (d.w316019 j + 6 * (d.K + 1)) ≤ (j + 2).factorial * (d.w316019 j + 6 * (d.K + 1)) :=
        Nat.mul_le_mul_right _ hf
    _ ≤ _ := h
    _ ≤ _ := by gcongr

private theorem w722057 (F : Type) [Field F] [NumberField F] : 0 ≤ w697787 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ w836812 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold w697787
  positivity

private theorem w186525 {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ v319926 c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold v319926
  linarith

private theorem w921533 (hF : w575420) (g : ℕ) : 1000 * (g + 1) ^ 6 ≤ v538031 0 2 g := by
  have h := ((hF 0).2.2 (w522146 0) (hF 0).1).1 1 (9 ^ 2) g g (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  refine le_trans ?_ h
  have h1 : (g + 1) ^ 6 ≤ (g + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have h2 : 1000 ≤ (g + 2) ^ 94 :=
    calc 1000 ≤ 2 ^ 94 := by norm_num
      _ ≤ (g + 2) ^ 94 := Nat.pow_le_pow_left (by omega) 94
  calc 1000 * (g + 1) ^ 6 ≤ (g + 2) ^ 94 * (g + 2) ^ 6 := Nat.mul_le_mul h2 h1
    _ = w522146 0 g := by simp only [w522146]; ring

private theorem w256131 {T y K J l N2 w856897 n j w621253 G P E c : ℝ} (hc : c = N2 + l)
    (hE : E = N2 + 2 * (n + 1) ^ 2 * w621253) (hN2 : 0 ≤ N2) (w316418 : N2 ≤ w856897) (w308160 : 0 ≤ l)
    (hl : 10 * K * T * l ≤ J + 10 * K * T) (hj : j ≤ K) (w143865 : 0 ≤ n) (hn : n ≤ K)
    (hy : 2 * y + 1 ≤ T) (hT : 2 ≤ T) (hK : 1 ≤ K)
    (w387345 : 3 * K * T * w856897 + 3 * K * T + T * w856897 ≤ 7 * P) (w710136 : T * (n + 1) ^ 2 ≤ P)
    (hP : 1000 * P ≤ G) (w852667 : G ≤ J) (w050845 : G * w621253 ≤ J) (hfe : 0 ≤ w621253) :
    T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J := by
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hP0 : 0 ≤ P := le_trans (by positivity) w710136
  have a1 : T * j ≤ T * K := mul_le_mul_of_nonneg_left hj (by linarith)
  have a2 : (2 * y + 1) * n ≤ T * K := mul_le_mul hy hn w143865 (by linarith)
  have a3 : 0 ≤ K * (T - 2) := mul_nonneg (by linarith) (by linarith)
  have w190810 : T * j + (2 * y + 1) * n + (j + n) ≤ 3 * K * T := by nlinarith
  have e0 : (T * j + (2 * y + 1) * n + (j + n)) * c ≤ 3 * K * T * c :=
    mul_le_mul_of_nonneg_right w190810 hc0
  have e1 : K * T * N2 ≤ K * T * w856897 := mul_le_mul_of_nonneg_left w316418 (by positivity)
  have e2 : T * N2 ≤ T * w856897 := mul_le_mul_of_nonneg_left w316418 (by linarith)
  have w694113 : T * (n + 1) ^ 2 * w621253 ≤ P * w621253 := mul_le_mul_of_nonneg_right w710136 hfe
  have w033666 : 1000 * P * w621253 ≤ G * w621253 := mul_le_mul_of_nonneg_right hP hfe
  subst hc hE
  nlinarith

private theorem w201086 {T y D K J R Γ SL U Q w892880 E c n j w779333 w056814 : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (w221876 : 0 ≤ R) (hR : R ≤ 2 * K * J) (w169742 : 2 * K * J ≤ w779333)
    (w862524 : SL ≤ j * w779333) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (w006910 : w892880 ≤ Q + U)
    (w106705 : w779333 ≤ w056814) (w432260 : D + 1 ≤ T) (hy0 : 0 ≤ y) (hM : 2 * y + 1 ≤ T) (hE : 0 ≤ E)
    (hj0 : 0 ≤ j) (hj : j ≤ K) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (w513829 : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + w892880 + y * w056814 - (y + ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1))) * w056814) := by
  have w144534 : 0 ≤ w779333 := le_trans (by positivity) w169742
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by linarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have w042049 : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have w182631 : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have w682313 : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) w221876
  have w734003 : (2 * y + 1) * R ≤ (2 * y + 1) * w779333 :=
      mul_le_mul_of_nonneg_left (hR.trans w169742) (by linarith)
  have w868376 : (2 * y + 2) * SL ≤ (2 * y + 2) * (j * w779333) := mul_le_mul_of_nonneg_left w862524 (by linarith)
  have w849435 : ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * w779333 ≤
      ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * w056814 :=
          mul_le_mul_of_nonneg_left w106705 (by positivity)
  have w268965 : j * w779333 ≤ K * w779333 := mul_le_mul_of_nonneg_right hj w144534
  have w109661 : (K + 1) * (2 * K * J) ≤ (K + 1) * w779333 := mul_le_mul_of_nonneg_left w169742 (by linarith)
  have p11 : 0 ≤ (K ^ 2 - 4) * J := mul_nonneg (by nlinarith) w513829
  linarith

private theorem w410622 {y K Y : ℝ} (hy0 : 0 ≤ y) (hK : 2 ≤ K)
    (hY : 6 * (y + 6 * (K + 1)) ≤ Y) :
    y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2 ≤
      20 * (K + 1) ^ 2 * Y := by
  have h1 : (K + 1) ^ 2 * (6 * (y + 6 * (K + 1))) ≤ (K + 1) ^ 2 * Y :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have h2 : 0 ≤ y * K := mul_nonneg hy0 (by linarith)
  have h3 : 0 ≤ y * K ^ 2 := mul_nonneg hy0 (by positivity)
  have h4 : 0 ≤ K ^ 3 := by positivity
  nlinarith

private theorem w450386 {T y D K J R Γ SL U Q w892880 E c n j w763331 w160042 k Z : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (w221876 : 0 ≤ R) (hR : R ≤ 2 * K * J)
    (w862524 : SL ≤ K * (w763331 + 2 * K * J)) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (w006910 : w892880 ≤ Q + U)
    (w671926 : w763331 ≤ w160042) (w262360 : J ≤ k * w763331) (hk : 1 ≤ k) (w630199 : k * Z ≤ T)
    (w512847 : y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 *
             (K + 1) ^ 2 + 2 ≤ Z)
    (w432260 : D + 1 ≤ T) (hy0 : 0 ≤ y) (hE : 0 ≤ E) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (w513829 : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + w892880 + (y + 3) * w160042 - T * w160042) := by
  set w := y + 3 + (2 * y + 2) * K with hw
  have hw0 : 0 ≤ w := by positivity
  have w193155 : w ≤ Z := by nlinarith
  have w019127 : 0 ≤ Z := hw0.trans w193155
  have w658307 : Z ≤ T := le_trans (le_mul_of_one_le_left w019127 hk) w630199
  have w565345 : 0 ≤ w763331 := by nlinarith
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by nlinarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have w042049 : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have w182631 : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have w682313 : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) w221876
  have w734003 : (2 * y + 1) * R ≤ (2 * y + 1) * (2 * K * J) :=
      mul_le_mul_of_nonneg_left hR (by linarith)
  have w868376 : (2 * y + 2) * SL ≤ (2 * y + 2) * (K * (w763331 + 2 * K * J)) :=
    mul_le_mul_of_nonneg_left w862524 (by linarith)
  have w849435 : (T - y - 3) * w763331 ≤ (T - y - 3) * w160042 := mul_le_mul_of_nonneg_left w671926 (by nlinarith)
  have w268965 : 0 ≤ (T - w - k * (Z - w)) * w763331 := mul_nonneg (by nlinarith) w565345
  have w109661 : 0 ≤ (Z - w) * (k * w763331 - J) := mul_nonneg (by linarith) (by linarith)
  have p11 : 0 ≤ (Z - (w + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2)) * J :=
    mul_nonneg (by linarith) w513829
  nlinarith

theorem w206525 : w983436 := by
  intro hF F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC j hj R Γ w221876 hR hΓ
  obtain ⟨hk, hs, hr, w970228, w432260, w602375, hKW, -, w648977, w948687, -, -, w712378, -, -, -, -, hMin, w065034,
      -⟩ := hP
  have hmono : Monotone d.L := hMin.2.1
  have hK2 : 2 ≤ d.K := by omega
  have w287891 : d.K ≤ g := by
    have : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow (by omega) _
    omega
  have w137398 : d.T ≤ g := w602375.trans w948687
  have hjs : j.val ≤ s := Nat.lt_succ_iff.mp j.2
  have hj1 : 1 ≤ j.val := le_trans (le_max_left _ _) hj
  set Y := 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) with hY
  have w574596 : 6 * (d.w316019 j + 6 * (d.K + 1)) ≤ Y := by
    refine (w354937 d hj1 hjs).trans ?_
    rw [hY]; gcongr; omega
  have w759933 : k * (20 * (d.K + 1) ^ 2 * Y) ≤ d.T := by
    calc k * (20 * (d.K + 1) ^ 2 * Y) = 20 * k * (d.K + 1) ^ 2 * Y := by ring
      _ ≤ d.T := w648977
  have w655231 : Y ≤ 20 * (d.K + 1) ^ 2 * Y := Nat.le_mul_of_pos_left _ (by positivity)
  have w846255 : 20 * (d.K + 1) ^ 2 * Y ≤ d.T := le_trans (Nat.le_mul_of_pos_left _ hk) w759933
  have w463283 : 2 * d.w316019 j + 1 ≤ d.T := by omega
  have hG := w921533 hF g
  generalize v538031 0 2 g = w892023 at hG w712378
  have w793207 : 1000 * ((g : ℝ) + 1) ^ 6 ≤ (w892023 : ℝ) := by exact_mod_cast hG
  have w182587 : (0 : ℝ) ≤ w892023 := Nat.cast_nonneg _
  have hfe := w722057 F
  have hh := w186525 c
  have w852667 : (w892023 : ℝ) ≤ d.J := by nlinarith
  have w050845 : (w892023 : ℝ) * w697787 F ≤ d.J := by nlinarith
  have w281186 : 0 < d.J := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) w793207) w852667
  have w637641 : (0 : ℝ) < 10 * d.K * d.T := by
    have : 0 < d.T := by omega
    positivity
  have hx : 0 ≤ d.J / (10 * d.K * d.T) := (div_pos w281186 w637641).le
  obtain ⟨w239942, w667311⟩ := w938747 d hx
  have w377836 : 0 < d.w220600 := lt_of_lt_of_le (div_pos w281186 w637641) w239942
  have hl : 10 * (d.K : ℝ) * d.T * d.w220600 ≤ d.J + 10 * d.K * d.T := by
    have := mul_le_mul_of_nonneg_left w667311 w637641.le
    rwa [mul_add, mul_div_cancel₀ _ w637641.ne', mul_one] at this
  have w306636 : (0 : ℝ) < k := by exact_mod_cast hk
  have w506181 : ∀ a, d.J ≤ k * d.L a := fun a => by
    have := w065034 a
    rw [div_lt_iff₀ w306636] at this
    linarith
  have hL : ∀ a, 0 < d.L a := fun a => lt_trans (div_pos w281186 w306636) (w065034 a)
  set l := d.w220600 with w004168
  set N2 : ℝ := (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 with hN2
  set cc := N2 + l with hcc
  set SL := ∑ k : Fin s with k.val < j.val, d.L k with w053699
  set Q := ∑ i : Fin (s + r) with i.val < j.val, (d.size j i : ℝ) * l with w880091
  set U := ∑ i : Fin (s + r) with j.val ≤ i.val, (d.size j i : ℝ) * l with w119769
  have hsum : ∑ i, (d.size j i : ℝ) * l = Q + U := by
    rw [w880091, w119769, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (s + r) => i.val < j.val)]
    simp only [not_lt]
  have w117478 := w272408 d hjs
  have hQ : Q ≤ SL + j.val * cc := by
    calc Q ≤ ∑ i : Fin (s + r) with i.val < j.val,
          ((if i.val < j.val then w060276 d i else 0) + cc) :=
          Finset.sum_le_sum fun i _ => v022012 d w377836 hL hjs i
      _ = ∑ n ∈ Finset.range j.val, ((if n < j.val then w060276 d n else 0) + cc) :=
          w575100 (fun n => (if n < j.val then w060276 d n else 0) + cc) (by omega)
      _ = SL + j.val * cc := by
          rw [Finset.sum_add_distrib, w053699, w117478, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
          congr 1
          exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn)
  have hU : U ≤ ((s + r : ℕ) : ℝ) * cc := by
    calc U ≤ (Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card • cc :=
          Finset.sum_le_card_nsmul _ _ _ fun i hi =>
            (w430475 d w377836 i (not_lt.mpr (Finset.mem_filter.mp hi).2)).2
      _ ≤ ((s + r : ℕ) : ℝ) * cc := by
          rw [nsmul_eq_mul]
          have hc0 : 0 ≤ cc := by positivity
          have : ((Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card : ℝ) ≤
              (s + r : ℕ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          exact mul_le_mul_of_nonneg_right this hc0
  have w006910 : ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l ≤ Q + U := by
    rw [← hsum, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ w377836.le
    exact_mod_cast Finset.sup_le fun i _ =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have w219244 : ∀ i, d.size j i ≤ ∑ i, d.size j i := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hB : d.T * (j.val : ℝ) * cc + (2 * (d.w316019 j : ℝ) + 1) * ((s + r : ℕ) : ℝ) * cc +
      ((j.val : ℝ) + ((s + r : ℕ) : ℝ)) * cc +
      d.T * (N2 + 2 * (((s + r : ℕ) : ℝ) + 1) ^ 2 * w697787 F) ≤ d.J := by
    have w316418 : N2 ≤ (((s + r) ^ 2 : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (by
        have := Real.log_two_lt_d9; linarith)
    have w763547 : d.K ≤ g + 1 := by omega
    have w674759 : d.T ≤ g + 1 := by omega
    have w987199 : s + r ≤ g + 1 := by omega
    have w555019 : s + r + 1 ≤ g + 1 := by omega
    have w387345 : 3 * d.K * d.T * (s + r) ^ 2 + 3 * d.K * d.T + d.T * (s + r) ^ 2 ≤
        7 * (g + 1) ^ 6 := by
      have h1 : d.K * d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.K * d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul w763547 w674759) (Nat.pow_le_pow_left w987199 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two, ← pow_add]; exact Nat.pow_le_pow_right (by omega)
                                  (by norm_num)
      have h2 : d.K * d.T ≤ (g + 1) ^ 6 := by
        calc d.K * d.T ≤ (g + 1) * (g + 1) := Nat.mul_le_mul w763547 w674759
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul w674759 (Nat.pow_le_pow_left w987199 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega)
                                  (by norm_num)
      nlinarith
    have w710136 : d.T * (s + r + 1) ^ 2 ≤ (g + 1) ^ 6 := by
      calc d.T * (s + r + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 :=
            Nat.mul_le_mul w674759 (Nat.pow_le_pow_left w555019 2)
        _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    refine w256131 (T := d.T) (y := d.w316019 j) (K := d.K) (l := l)
        (w856897 := (((s + r) ^ 2 : ℕ) : ℝ))
      (P := ((g : ℝ) + 1) ^ 6) (G := (w892023 : ℝ)) rfl rfl (by positivity) w316418 w377836.le hl
      (by exact_mod_cast (le_trans hjs (by omega) : j.val ≤ d.K)) (by positivity)
      (by exact_mod_cast w970228) (by exact_mod_cast w463283) (by exact_mod_cast (by omega : 2 ≤ d.T))
      (by exact_mod_cast (by omega : 1 ≤ d.K)) ?_ ?_ w793207 w852667 w050845 hfe
    · exact_mod_cast w387345
    · exact_mod_cast w710136
  have w540948 : ((d.T - 2 * d.w316019 j - 1 : ℕ) : ℝ) = d.T - 2 * d.w316019 j - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub w463283]; push_cast; ring
  rw [w540948]
  have w388402 : (d.D : ℝ) + 1 ≤ d.T := by exact_mod_cast w432260
  have hy0 : (0 : ℝ) ≤ d.w316019 j := Nat.cast_nonneg _
  have w074679 : 2 * (d.w316019 j : ℝ) + 1 ≤ d.T := by exact_mod_cast w463283
  have hE : 0 ≤ N2 + 2 * ((s : ℝ) + r + 1) ^ 2 * w697787 F := by positivity
  have w662720 : (2 : ℝ) ≤ d.K := by exact_mod_cast hK2
  have w706711 : (j.val : ℝ) ≤ d.K := by exact_mod_cast (by omega : j.val ≤ d.K)
  have w815254 : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 := by positivity
  have hs0 : 0 < s + r := by omega
  push_cast at hU hB
  by_cases w410702 : j.val = d.first
  ·
    have hb : d.T * d.w250392 j ≤ d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) +
        (d.w316019 j + 3) * d.w250392 j := by
      have h1 : d.w250392 j ≤ ∑ i, d.size j i := by
        unfold w329416.w250392; rw [dite_eq_left hs0]; exact w219244 _
      exact (Nat.mul_le_mul_left d.T h1).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have w462571 : (d.v440608 j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        (d.w316019 j + 3) * ((d.w250392 j : ℝ) * l) - d.T * ((d.w250392 j : ℝ) * l) := by
      rw [w329416.v440608, ite_eq_left w410702, Nat.cast_sub hb]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have w671926 : d.L ⟨0, hs⟩ ≤ (d.w250392 j : ℝ) * l := by
      unfold w329416.w250392; rw [dite_eq_left hs0]
      have h0 : d.L ⟨0, hs⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (d.size j ⟨0, hs0⟩ : ℝ) * l :=
        (w189328 d w377836 hL (j := j.val) ⟨0, hs0⟩ (by show 0 < j.val; omega) hs).1
      linarith only [h0, w815254]
    have w862524 : SL ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
      have w262360 := hL ⟨0, hs⟩
      have w439717 : 0 ≤ 2 * (d.K : ℝ) * d.J := by positivity
      rw [w053699, w117478]
      calc ∑ n ∈ Finset.range j.val, w060276 d n
          ≤ ∑ n ∈ Finset.range j.val, (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold w060276; rw [dite_eq_left hns]
            rcases w969181 d hmono ⟨n, hns⟩ (by show n < d.first; omega) with h | h
            · linarith
            · have : (⟨n, hns⟩ : Fin s) = ⟨0, hs⟩ := Fin.ext h
              rw [this]; linarith
        _ = j.val * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := mul_le_mul_of_nonneg_right w706711 (by positivity)
    have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have w630199 : (k : ℝ) * (20 * ((d.K : ℝ) + 1) ^ 2 * (Y : ℝ)) ≤ d.T := by exact_mod_cast w759933
    have w939600 : 6 * ((d.w316019 j : ℝ) + 6 * ((d.K : ℝ) + 1)) ≤ (Y : ℝ) := by exact_mod_cast w574596
    have key := w450386 hΓ w221876 hR w862524 hQ hU w006910 w671926 (w506181 _) w578897 w630199
      (w410622 hy0 w662720 w939600) w388402 hy0 hE w662720 hB w281186.le
    rw [← w462571] at key
    exact key
  ·
    have hlt : d.first < j.val := lt_of_le_of_ne hj (Ne.symm w410702)
    have hf1 : 1 ≤ d.first := le_max_left _ _
    have w755714 : j.val - 1 < s + r := by omega
    have w140911 : j.val - 1 < s := by omega
    have hlast : d.w894474 j = d.size j ⟨j.val - 1, w755714⟩ := by
      unfold w329416.w894474; rw [dite_eq_left w755714]
    have w439650 : 6 * (d.w316019 (j.val - 1) + 6 * (d.K + 1)) ≤ Y := by
      refine (w354937 d (by omega) (by omega)).trans ?_
      rw [hY]; gcongr; omega
    have w350140 := w554523 d hj1 hjs
    have hb : d.w316019 (j.val - 1) * d.w894474 j ≤ d.T * ∑ i, d.size j i +
        Finset.univ.sup (d.size j) + d.w316019 j * d.w894474 j := by
      have h1 : d.w316019 (j.val - 1) ≤ d.T := by omega
      have h2 : d.w894474 j ≤ ∑ i, d.size j i := by rw [hlast]; exact w219244 _
      exact (Nat.mul_le_mul h1 h2).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have w462571 : (d.v440608 j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        d.w316019 j * ((d.w894474 j : ℝ) * l) - (d.w316019 j +
            ((2 * d.w316019 j + 1) * (j.val + 1) + 1 +
          11 * (d.K + 1))) * ((d.w894474 j : ℝ) * l) := by
      rw [w329416.v440608, ite_eq_right w410702, Nat.cast_sub hb, w350140]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have w169742 : 2 * d.K * d.J ≤ d.L ⟨j.val - 1, w140911⟩ :=
      w399866 d hmono _ (by show d.first ≤ j.val - 1; omega)
    have w106705 : d.L ⟨j.val - 1, w140911⟩ ≤ (d.w894474 j : ℝ) * l := by
      rw [hlast]
      have h0 : d.L ⟨j.val - 1, w140911⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤
          (d.size j ⟨j.val - 1, w755714⟩ : ℝ) * l :=
        (w189328 d w377836 hL (j := j.val) ⟨j.val - 1, w755714⟩ (by show j.val - 1 < j.val; omega)
          w140911).1
      linarith only [h0, w815254]
    have w862524 : SL ≤ j.val * d.L ⟨j.val - 1, w140911⟩ := by
      rw [w053699, w117478]
      calc ∑ n ∈ Finset.range j.val, w060276 d n
          ≤ ∑ n ∈ Finset.range j.val, d.L ⟨j.val - 1, w140911⟩ := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold w060276; rw [dite_eq_left hns]
            exact hmono (Fin.mk_le_mk.mpr (by omega))
        _ = j.val * d.L ⟨j.val - 1, w140911⟩ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have key := w201086 hΓ w221876 hR w169742 w862524 hQ hU w006910 w106705 w388402 hy0 w074679 hE
        (Nat.cast_nonneg _) w706711 w662720 hB
      w281186.le
    rw [← w462571] at key
    exact key

end w439130.w078010
