module

public import P.M03453
public import P.M97304
public import P.M70341
public import P.M45275
public import P.M58125

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w153456

open w883580 w357961 w357961.w080701 w903466 w920300.v477383
open w357961.w080701.w063112

private theorem w206424 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem w806817 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (w386953 : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : v052466)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, w889322 w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (w868476 : D ≤ S) (h : ∀ α, v542217 (F α) R D o) :
    v542217 (w889322.v361912 F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have w598021 : ∀ α, w369767 fun o => X o α := fun α =>
    ((w834876 (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (w598021 α)
  choose u hu hdu using h'
  obtain ⟨v, w573381, w672845, -⟩ := w529899 w.w727006 ω hS w386953 hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => w868476) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at w573381 w672845
  refine ⟨v, w573381, ?_⟩
  have hsum : dist (w381257 Finset.univ u) (w381257 Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (w206424 _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have w631905 := dist_triangle v (w381257 Finset.univ u) (w381257 Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (w381257 Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

theorem w001717 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ}
    {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 → Real.log Q ≤ US →
    Real.log Q' ≤ US → ∀ J : ∀ α, w.w514595 sc Q (st α), ∀ i : Fin 3,
    w790130 (w803705 (β := β) (some (w592841 i)) Q' (v640107 (β := β) (w889322.v361912 fun α => (J α).tow223076.tow889322)))
      (sc.G ^ 2) (w648824.v670591 sc 6) := by
  obtain ⟨C, w819175, hC⟩ := w711591
  refine ⟨3000 + ⌈C⌉₊, ?_⟩
  intro w sc Φ _ _ h η β r k₀ Θ z lo U w683295 US zc Q Q' _ _ st w821411 w907243 hQ hQ' J i
  have env := w907243.env
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w814361 := w821411.w751549
  have w054397 := w821411.w496059
  have w758833 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ w814361]; linarith
    linarith [w907243.w146718]
  have w671688 : Θ ≤ sc.T := by
    have h1 : Θ ≤ Θ ^ (3000 + ⌈C⌉₊) := le_self_pow₀ (by linarith) (by omega)
    linarith [env.w412723]
  have hPc : (10 : ℝ) ^ 18 * (C + 1) * sc.T ^ 5 ≤ sc.T ^ (3000 + ⌈C⌉₊) := by
    have hN1 : C + 1 ≤ (100 : ℝ) ^ ⌈C⌉₊ := by
      have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) ⌈C⌉₊
      norm_num at h2
      linarith
    have w715732 : (100 : ℝ) ^ (9 + ⌈C⌉₊) ≤ sc.T ^ (2995 + ⌈C⌉₊) :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans (pow_le_pow_left₀ (by norm_num) w879478 _)
    have w004267 : (100 : ℝ) ^ (9 + ⌈C⌉₊) = 10 ^ 18 * 100 ^ ⌈C⌉₊ := by rw [pow_add]; norm_num
    have hsplit : sc.T ^ (3000 + ⌈C⌉₊) = sc.T ^ 5 * sc.T ^ (2995 + ⌈C⌉₊) := by
      rw [← pow_add]; congr 1; omega
    have w798747 : (0 : ℝ) ≤ sc.T ^ 5 := by positivity
    rw [hsplit]
    have : (10 : ℝ) ^ 18 * (C + 1) ≤ sc.T ^ (2995 + ⌈C⌉₊) := by linarith only [w715732, w004267, hN1]
    have h' := mul_le_mul_of_nonneg_left this w798747
    linarith only [h']
  have hP1 : (1 : ℝ) ≤ sc.T ^ (3000 + ⌈C⌉₊) := one_le_pow₀ w857782
  have w420040 : 1 ≤ h := le_trans hP1 env.w935568
  have w282145 : sc.T ^ (3000 + ⌈C⌉₊) ≤ sc.G :=
    (pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w420040) _).trans env.w919198
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  have w736210 : (0 : ℝ) < sc.G := by linarith
  have w821773 : (0 : ℝ) ≤ C := w819175.le
  have w798747 : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ w857782
  have w473959 : (10 : ℝ) ^ 18 ≤ sc.G := by
    have : 1 ≤ (C + 1) * sc.T ^ 5 := one_le_mul_of_one_le_of_one_le (by linarith) w798747
    linarith only [this, hPc, w282145]
  have w910656 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w459353 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T := by
    have h1 : Fintype.card (Φ × Fin (r + 1)) ≤ Fintype.card (w386538 Φ β r) := by
      simp only [w386538, Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : ((Fintype.card (Φ × Fin (r + 1)) : ℕ) : ℝ) ≤ (Fintype.card (w386538 Φ β r) : ℝ) := by
      exact_mod_cast h1
    linarith [env.w219237]
  have hm0 : (0 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := Nat.cast_nonneg _
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast w821411.w879364
  have w492960 : 2 * (r : ℝ) ≤ w021946 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (w021946 β r : ℝ) := by unfold w021946; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ w814361]; nlinarith
    linarith
  have hρ : (w288658 β r : ℝ) = w021946 β r + 2 * r := by simp [w288658]
  have w653026 : (1 : ℝ) ≤ w288658 β r := by rw [hρ]; linarith
  have w313956 : (w288658 β r : ℝ) ≤ 2 * sc.T := by rw [hρ]; linarith [w907243.w776342]
  have w928179 : (w021946 β r : ℝ) + 1 ≤ 2 * sc.T := by linarith [w907243.w776342]
  have w043897 : (1 : ℝ) ≤ (w021946 β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ _)]
  have w922698 : (1 : ℝ) ≤ max US 1 := le_max_right _ _
  have hQz : Real.log Q ≤ max US 1 := hQ.trans (le_max_left _ _)
  have w650175 : max US 1 ≤ sc.T := max_le (w907243.w716809.trans w910656) w857782
  have w688451 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ w417284 (by norm_num)
  have w667348 : sc.G ≤ sc.G ^ 16 := le_self_pow₀ w417284 (by norm_num)
  have w646187 : sc.G ^ (3000 + ⌈C⌉₊) ≤ sc.ω.Λ := env.w694232
  have w181890 : w142918 (sc.G ^ 16) (sc.G ^ 2) (sc.G ^ 2)⁻¹ :=
    { w414919 := by linarith
      w890057 := by  linarith only [w473959, w688451]
      w163366 := pow_le_pow_right₀ w417284 (by norm_num)
      w252365 := le_of_eq (by rw [← pow_mul])
      w458423 := by rw [one_div]
      w922889 := inv_le_one_of_one_le₀ (one_le_pow₀ w417284)
      w644784 := ⟨sc.ω, by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ w417284 (by omega)).trans w646187⟩ }
  have w513829 : ∀ α, v542217 ((J α).tow223076.tow889322) sc.G sc.G sc.e := fun α X hX => (J α).approx X hX
  have hpi := w806817 (S := sc.G ^ 16) (δ := (sc.G ^ 2)⁻¹) (by linarith)
    (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w417284 (by norm_num)))
    w181890.w922889 sc.ω (by rw [← pow_mul]; exact (pow_le_pow_right₀ w417284 (by omega)).trans w646187)
    (by linarith) w667348 w667348 w513829
  have w831488 : Real.log (sc.G ^ 2) ≤ 2 * sc.G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos w736210]
  have w724209 : 0 ≤ Real.log (sc.G ^ 2) := Real.log_nonneg (one_le_pow₀ w417284)
  have w762896 : Real.log (sc.G ^ 16) ≤ 16 * sc.G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos w736210]
  have w382771 : 0 ≤ Real.log (sc.G ^ 16) := Real.log_nonneg (one_le_pow₀ w417284)
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) ≤ 2 * sc.T := by
    have h1 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * max US 1 ≤ sc.T ^ 2 := by
      rw [pow_two]; exact mul_le_mul w459353 w650175 (by linarith) w404670.le
    have h2 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * max US 1 + 1 ≤ (2 * sc.T) ^ 2 := by
      nlinarith only [h1, w857782]
    calc Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) ≤ Real.sqrt ((2 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt h2
      _ = 2 * sc.T := Real.sqrt_sq (by linarith)
  have w227713 : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) := Real.sqrt_nonneg _
  have hsr : Real.sqrt ((w021946 β r : ℝ) + 1) ≤ (w021946 β r : ℝ) + 1 := by
    have h1 : (w021946 β r : ℝ) + 1 ≤ ((w021946 β r : ℝ) + 1) ^ 2 := by nlinarith only [w043897]
    calc Real.sqrt ((w021946 β r : ℝ) + 1) ≤ Real.sqrt (((w021946 β r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (w021946 β r : ℝ) + 1 := Real.sqrt_sq (by linarith)
  have w971643 : 0 ≤ Real.sqrt ((w021946 β r : ℝ) + 1) := Real.sqrt_nonneg _
  have w522544 : (0 : ℝ) ≤ (sc.G ^ 2)⁻¹ := by positivity
  have hδ1 : (sc.G ^ 2)⁻¹ ≤ 1 := w181890.w922889
  set m : ℝ := (Fintype.card (Φ × Fin (r + 1)) : ℝ) with hm
  set δ : ℝ := (sc.G ^ 2)⁻¹ with hδ
  have w529805 : 2 ≤ sc.T * sc.G := by nlinarith only [w879478, w417284]
  have w660889 : sc.T * sc.G ≤ sc.T ^ 2 * sc.G ^ 2 := by nlinarith only [w529805]
  have w046531 : 0 ≤ C * sc.T ^ 5 := mul_nonneg w821773 (by positivity)
  have w660186 : m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) ≤ 6 * sc.T * sc.G := by
    have h1 : m * sc.G ≤ sc.T * sc.G := mul_le_mul_of_nonneg_right w459353 w736210.le
    have h2 : Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) ≤ (2 * sc.T) * (2 * sc.G) :=
      mul_le_mul hsq w831488 w724209 (by linarith)
    linarith only [h1, h2, hδ1, w529805]
  have w096747 : 0 ≤ m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) := by positivity
  have w306891 : 24 * C * sc.T ^ 3 ≤ sc.G := by
    have : sc.T ^ 3 ≤ sc.T ^ 5 := pow_le_pow_right₀ w857782 (by norm_num)
    linarith only [hPc, w282145, mul_le_mul_of_nonneg_left this w821773, w046531, w798747]
  have w753572 : C * w288658 β r * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) *
      (w021946 β r + 1) ≤ sc.G ^ 2 := by
    calc C * w288658 β r * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (w021946 β r + 1)
        ≤ C * (2 * sc.T) * (6 * sc.T * sc.G) * (2 * sc.T) := by gcongr
      _ = (24 * C * sc.T ^ 3) * sc.G := by ring
      _ ≤ sc.G * sc.G := by gcongr
      _ = sc.G ^ 2 := by ring
  have w788521 : (w288658 β r : ℝ) * (w021946 β r + 1) ^ 2 *
      (m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16)) ≤ sc.G ^ 16 / 10 ^ 10 := by
    have hD : m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) ≤
        65 * 10 ^ 5 * sc.T ^ 2 * sc.G ^ 2 := by
      have h1 : m * sc.G ≤ sc.T * sc.G := mul_le_mul_of_nonneg_right w459353 w736210.le
      have h2 : m * sc.G + 1 ≤ 2 * sc.T * sc.G := by linarith only [h1, w529805]
      have h3 : 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) ≤
          2 * 10 ^ 5 * sc.T * (2 * sc.T * sc.G) * (16 * sc.G) := by gcongr
      have h4 : 0 ≤ sc.T ^ 2 * sc.G ^ 2 := by positivity
      linarith only [h1, h3, w660889, h4]
    have hD0 : 0 ≤ m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) := by positivity
    have w560478 : sc.G ≤ sc.G ^ 14 := le_self_pow₀ w417284 (by norm_num)
    calc (w288658 β r : ℝ) * (w021946 β r + 1) ^ 2 * (m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16))
        ≤ (2 * sc.T) * (2 * sc.T) ^ 2 * (65 * 10 ^ 5 * sc.T ^ 2 * sc.G ^ 2) := by gcongr
      _ = (52 * 10 ^ 6 * sc.T ^ 5) * sc.G ^ 2 := by ring
      _ ≤ (sc.G ^ 14 / 10 ^ 10) * sc.G ^ 2 := by
          gcongr
          rw [le_div_iff₀ (by norm_num)]
          linarith only [hPc, w282145, w560478, w046531, w798747]
      _ = sc.G ^ 16 / 10 ^ 10 := by ring
  have w068746 := hC (q := Q) (q' := Q') (y := w889322.v361912 fun α => (J α).tow223076.tow889322) (S₁ := sc.G ^ 2)
    (z := max US 1) w821411 w181890 hpi hQz w922698 w753572 w788521 i
  have w686054 : C * (Real.sqrt ((w021946 β r : ℝ) + 1) * (m * sc.e + δ) + δ) ≤ w648824.v670591 sc 6 := by
    set P : ℝ := sc.T ^ (3000 + ⌈C⌉₊) with hP
    have hP0 : 0 < P := by linarith
    have he : sc.e ≤ P⁻¹ := env.w174030
    have he0 : 0 ≤ sc.e := sc.w126749.le
    have w623298 : 0 ≤ P⁻¹ := by positivity
    have w717890 : P * P⁻¹ = 1 := mul_inv_cancel₀ hP0.ne'
    have w481518 : δ ≤ P⁻¹ := inv_anti₀ hP0 (w282145.trans w688451)
    have h1 : m * sc.e ≤ sc.T * P⁻¹ := mul_le_mul w459353 he he0 w404670.le
    have h2 : Real.sqrt ((w021946 β r : ℝ) + 1) * (m * sc.e + δ) ≤ (2 * sc.T) * (2 * sc.T * P⁻¹) := by
      apply mul_le_mul (hsr.trans w928179)
        (by linarith only [h1, w481518, le_mul_of_one_le_left w623298 w857782]) (by positivity) (by linarith)
    have h3 : C * (Real.sqrt ((w021946 β r : ℝ) + 1) * (m * sc.e + δ) + δ) ≤ 5 * C * sc.T ^ 2 * P⁻¹ := by
      have w944431 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ w857782
      have : Real.sqrt ((w021946 β r : ℝ) + 1) * (m * sc.e + δ) + δ ≤ 5 * sc.T ^ 2 * P⁻¹ := by
        linarith only [h2, w481518, le_mul_of_one_le_left w623298 w944431]
      have h' := mul_le_mul_of_nonneg_left this w821773
      linarith only [h']
    have h4 : 5 * C * sc.T ^ 2 * P⁻¹ ≤ 1 / sc.T := by
      rw [le_div_iff₀ w404670]
      have h5 : 5 * C * sc.T ^ 3 ≤ P := by
        have : sc.T ^ 3 ≤ sc.T ^ 5 := pow_le_pow_right₀ w857782 (by norm_num)
        linarith only [hPc, mul_le_mul_of_nonneg_left this w821773, w046531, w798747]
      linarith only [mul_le_mul_of_nonneg_right h5 w623298, w717890]
    have w911673 : 1 / sc.T ≤ w648824.v670591 sc 6 := by
      unfold w648824.v670591
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    linarith
  have hR' : C * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (w021946 β r + 1) ≤
      sc.G ^ 2 := by
    refine le_trans ?_ w753572
    have : 0 ≤ C * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (w021946 β r + 1) := by
      positivity
    linarith only [mul_le_mul_of_nonneg_left w653026 this]
  exact w920300.w502244.w325189 (w975957 w068746 hR' le_rfl w686054)

end w920300.v468098.w153456
