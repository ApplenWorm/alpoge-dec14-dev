module
public import P.M87392
public import P.M01786
public import P.M48199
public import P.M35879
public import P.M84754
public import P.M67128
public import P.M07097
public import P.M09622

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w164049

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w132731 {w : w883580.w178017} {x : w.A.M.F} {R D e : ℝ} (h : w.v090508 x R D e) (c : ℝ≥0) :
    w.v090508 (c • x) (c * R) (c * D) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, IsRat.smul w.w727006 hy c, ?_⟩
  rw [w903466.v039638]
  exact mul_le_mul_of_nonneg_left hd c.2

theorem w467657 {w : w883580.w178017} {σ : Type} [Fintype σ] (x : σ → w.A.M.F) (c : σ → ℝ≥0)
    (K : ℝ≥0) (hK : 1 ≤ K) (hc : ∀ i, c i ≤ K) (ω : v052466) {G e₀ : ℝ} (hG : 1 ≤ G) (he₀ : 0 < e₀)
    (w430520 : (K : ℝ) * e₀ ≤ 1) (hx0 : ∀ i, (x i).v463997 = 0) (hx : ∀ i, w.v090508 (x i) G G e₀)
    (hΛ : 8 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) * ((Fintype.card σ + 1 : ℕ) : ℝ) ^ 3 *
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) / (K * e₀))) / 1 ^ 3 ≤ ω.Λ) :
    w.v090508 (w381257 Finset.univ fun i => c i • x i)
      (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)))
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * G + 2)) / (K * e₀)))
      (20 * ((Fintype.card σ + 1 : ℕ) : ℝ) * (K * e₀)) := by
  have hK0 : (0 : ℝ≥0) < K := lt_of_lt_of_le one_pos hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hcx : (fun i => c i • x i) = fun i => (c i / K) • (K • x i) := by
    funext i
    rw [smul_smul, div_mul_cancel₀ _ hK0.ne']
  rw [hcx]
  refine (w883580.w178017.w250156 w Finset.univ (N := Fintype.card σ + 1) (by simp) (by omega)
    (fun i => K • x i) (fun i => c i / K) ω (R₀ := K * G) (B₀ := K * G) (e₀ := K * e₀) (e₁ := 1)
    (fun i _ => by rw [w560912.w064075, hx0 i, mul_zero])
    (fun i _ => w132731 (hx i) K)
    (fun i _ => by rw [div_le_one hK0]; exact hc i)
    (by nlinarith) (by positivity) (by positivity) w430520 one_pos rfl hΛ).1

theorem w427459 {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) a) (c : σ → ℝ≥0) (K : ℝ≥0) (hK : 1 ≤ K)
    (hc : ∀ i, c i ≤ K) {e₀ : ℝ} (he₀ : 0 < e₀) (hee : sc.e ≤ e₀) (w430520 : (K : ℝ) * e₀ ≤ 1)
    (hΛ : 8 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) * ((Fintype.card σ + 1 : ℕ) : ℝ) ^ 3 *
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) / (K * e₀))) / 1 ^ 3 ≤ sc.ω.Λ) :
    v477383.v542217 (w889322.v361912 fun α => w889322.smul (c α) (J α).tow223076.tow889322)
      (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)))
      (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G) + 2000 * ((Fintype.card σ + 1 : ℕ) : ℝ) *
        (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) *
        Real.log (2 * (((Fintype.card σ + 1 : ℕ) : ℝ) * (K * sc.G + 2)) / (K * e₀)))
      (20 * ((Fintype.card σ + 1 : ℕ) : ℝ) * (K * e₀)) := by
  intro X hX
  have w093696 : ∀ α, w369767 (fun o => X o α) := w883580.w644756 (X := fun α o => X o α) hX
  have hG : (1 : ℝ) ≤ sc.G := by linarith [sc.w487912, sc.w935568]
  exact w467657 (fun α => (J α).Y fun o => X o α) c K hK hc sc.ω hG he₀ w430520
    (fun α => (J α).mean _ (w093696 α)) (fun α => w178017.v090508.mono w ((J α).approx _ (w093696 α)) le_rfl le_rfl hee) hΛ

open w357961.w904492 in
theorem w272351 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : w883580.w178017) (w882505 : Fin 3 → w.A.M.F) (R₀ : ℕ)
    (hz : ∀ v, w904492.w327685 (w882505 v) R₀), (∀ v, w.A.w152852 (w882505 v)) → 1 ≤ R₀ →
    w.d.D ((v477383.w480057 w999859 w882505 R₀ hz).v565840.v892529 ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) ≤
      ∑ v, w.d.D (w882505 v) + C * (R₀ : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := w920300.w403676.w978382.w613337
  refine ⟨45 * max C 0, by positivity, fun w w882505 R₀ hz hfin hR => ?_⟩
  let E : v746865.w494126 w.A 3 := w883580.w952030 (fun v => v477383.w004295 ((![0, 1, 2] : Fin 3 → ℤ) v))
    (fun v => v477383.w734484 _) (v477383.w318072 w999859) w882505 R₀ hz hfin
    (Finset.univ.sup fun v => v232916 (v477383.w004295 ((![0, 1, 2] : Fin 3 → ℤ) v)))
    (fun v => Finset.le_sup (f := fun v => v232916 (v477383.w004295 ((![0, 1, 2] : Fin 3 → ℤ) v)))
      (Finset.mem_univ v))
  have hoff : E.w932892 ((1 : ℚ), (0 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [w387493 E.tov999155 (fun v => E.cast v)]
    simp [w377981, E, w883580.w952030, v477383.w004295]
  have key := hC w.A w.d 3 E ![0, 1, 2] 2 R₀ (by norm_num) w999859 (by norm_num)
    (fun v => by fin_cases v <;> simp) (fun v => rfl) (fun v => rfl) hR
  have hE : v477383.w480057 w999859 w882505 R₀ hz = E.tov999155 := rfl
  simp only [Int.cast_one, Int.cast_zero]
  rw [hE, w904492.v999155.w775319 E.tov999155 hoff]
  have hn : ∀ v, w225675 (E.z v) ≤ R₀ := fun v =>
    w936444.w152656 w.A.mass (by positivity) (w883580.w165265 (hz v))
  have hS2 : ∑ v, w225675 (E.z v) ^ 2 ≤ 3 * (R₀ : ℝ) ^ 2 := by
    calc ∑ v, w225675 (E.z v) ^ 2 ≤ ∑ _v : Fin 3, (R₀ : ℝ) ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (w903466.w603083 _) (hn v) 2
      _ = 3 * (R₀ : ℝ) ^ 2 := by simp
  have hS0 : 0 ≤ ∑ v, w225675 (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => by positivity
  have hR1 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR
  have w040100 : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((2 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢
    linarith
  have w710389 : 0 ≤ Real.log (2 * ((2 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have w599581 : Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤ 6 * R₀ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((3 : ℕ) : ℝ) * R₀ by positivity)
    norm_num at this ⊢
    linarith
  have w917660 : 0 ≤ Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := Real.log_nonneg (by push_cast; nlinarith)
  have w819175 : 0 ≤ max C 0 := le_max_right _ _
  have t1 : C * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, w225675 (E.z v) ^ 2 ≤
      max C 0 * 3 * 3 * (3 * (R₀ : ℝ) ^ 2) := by
    calc C * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, w225675 (E.z v) ^ 2
        ≤ max C 0 * ((3 : ℕ) : ℝ) * Real.log (2 * ((2 : ℕ) : ℝ)) * ∑ v, w225675 (E.z v) ^ 2 := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * 3 * 3 * (3 * (R₀ : ℝ) ^ 2) := by
          push_cast
          gcongr
          have := w040100
          norm_num at this ⊢
          linarith
  have t2 : C * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀) ≤
      max C 0 * 3 * R₀ * (6 * R₀) := by
    calc C * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀)
        ≤ max C 0 * ((3 : ℕ) : ℝ) * R₀ * Real.log (2 * ((3 : ℕ) : ℝ) * R₀) := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 * 3 * R₀ * (6 * R₀) := by
          push_cast
          gcongr
          simpa using w599581
  have hsum : ∑ v, w.d.D (E.z v) = ∑ v, w.d.D (w882505 v) := rfl
  have w415429 := key
  rw [hsum] at w415429
  change w.d.D (E.v892529 (1, 0)) ≤ _
  nlinarith [w415429, t1, t2]

theorem w169921 {A T G N K : ℝ} (hA : 100 ≤ A) (w074880 : A ^ 40 ≤ T) (w743664 : T ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 3 * A ^ 2) (hK1 : 1 ≤ K) (hK : K ≤ A) :
    K * (T ^ 2)⁻¹ ≤ 1 ∧ N * (K * G + 2) ≤ G ^ 2 / 100 ∧
      N * (K * G) + 2000 * N * (N * (K * G + 2)) * Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤
        G ^ 8 ∧
      8 * (N * (K * G + 2)) * N ^ 3 * (N * (K * G) + 2000 * N * (N * (K * G + 2)) *
        Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹))) / 1 ^ 3 ≤ G ^ 14 ∧
      100 * A * N * (K * (T ^ 2)⁻¹) ≤ 1 / T ∧
      0 ≤ Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have w093010 : ∀ k : ℕ, k ≤ 40 → A ^ k ≤ T := fun k hk => (pow_le_pow_right₀ hA1 hk).trans w074880
  have w988088 := w093010 6 (by norm_num)
  have w133273 := w093010 5 (by norm_num)
  have w427030 := w093010 3 (by norm_num)
  have hA2 : A ^ 2 ≥ 10000 := by nlinarith
  have w879478 : 100 ≤ T := le_trans (by nlinarith [w093010 1 (by norm_num)]) (w093010 1 (by norm_num))
  have w404670 : 0 < T := by linarith
  have w005050 : 100 ≤ G := by linarith
  have w736210 : 0 < G := by linarith
  have hKG : K ≤ G := by nlinarith [w093010 1 (by norm_num)]
  have w762526 : N ≤ A ^ 3 := by nlinarith
  have w729139 : N ≤ G := by linarith
  have w595136 : 0 < N := by linarith
  have hK0 : 0 < K := by linarith
  have hS : N * (K * G + 2) ≤ G ^ 2 / 100 := by
    have h1 : K * G + 2 ≤ 2 * A * G := by nlinarith
    have h2 : N * (K * G + 2) ≤ 3 * A ^ 2 * (2 * A * G) :=
      mul_le_mul hN h1 (by positivity) (by positivity)
    have w083290 : 0 < A ^ 3 := pow_pos (by linarith) 3
    have h3 : 600 * A ^ 3 ≤ A ^ 5 := by
      have : A ^ 5 = A ^ 2 * A ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) w083290.le
    have h4 : A ^ 5 ≤ G := w133273.trans w743664
    have h5 : 600 * A ^ 3 * G ≤ G * G := mul_le_mul_of_nonneg_right (h3.trans h4) w736210.le
    have w911673 : 3 * A ^ 2 * (2 * A * G) = 6 * A ^ 3 * G := by ring
    rw [w911673] at h2
    have h7 : G ^ 2 / 100 = G * G / 100 := by ring
    rw [h7, le_div_iff₀ (by norm_num)]
    nlinarith
  have hS0 : 0 < N * (K * G + 2) := by positivity
  have w463900 : Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤ G ^ 4 := by
    have hx : 0 < 2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹) := by positivity
    refine (Real.log_le_sub_one_of_pos hx).trans ?_
    have he : 2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹) = 2 * (N * (K * G + 2)) * T ^ 2 / K := by
      field_simp
    rw [he, sub_le_iff_le_add, div_le_iff₀ hK0]
    have w944431 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ w404670.le w743664 2
    have : 2 * (N * (K * G + 2)) * T ^ 2 ≤ 2 * (G ^ 2 / 100) * G ^ 2 := by gcongr
    nlinarith [pow_pos w736210 4]
  have w823810 : 0 ≤ Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have : K * (T ^ 2)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    have w225111 : 0 ≤ K * G := by positivity
    have h2 : 1 * (K * G + 2) ≤ N * (K * G + 2) := mul_le_mul_of_nonneg_right hN1 (by linarith)
    linarith
  have hH : N * (K * G) + 2000 * N * (N * (K * G + 2)) *
      Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤ G ^ 8 := by
    have h1 : N * (K * G) ≤ G ^ 3 := by
      calc N * (K * G) ≤ G * (G * G) := by gcongr
        _ = G ^ 3 := by ring
    have h2 : 2000 * N * (N * (K * G + 2)) * Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) ≤
        2000 * G * (G ^ 2 / 100) * G ^ 4 := by gcongr
    have h3 : G ^ 3 + 2000 * G * (G ^ 2 / 100) * G ^ 4 ≤ G ^ 8 := by
      have e1 : 2000 * G * (G ^ 2 / 100) * G ^ 4 = 20 * G ^ 7 := by ring
      have e2 : G ^ 8 = G * G ^ 7 := by ring
      have w128852 : G ^ 3 ≤ G ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have w376869 : 100 * G ^ 7 ≤ G * G ^ 7 := mul_le_mul_of_nonneg_right w005050 (by positivity)
      have w004267 : 0 ≤ G ^ 7 := by positivity
      rw [e1, e2]
      linarith
    linarith
  refine ⟨?_, hS, hH, ?_, ?_, w823810⟩
  · rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith
  · have w360284 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ w595136.le w729139 3
    have w152520 : 0 ≤ N * (K * G) + 2000 * N * (N * (K * G + 2)) *
        Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)) := by positivity
    rw [one_pow, div_one]
    calc 8 * (N * (K * G + 2)) * N ^ 3 * (N * (K * G) + 2000 * N * (N * (K * G + 2)) *
          Real.log (2 * (N * (K * G + 2)) / (K * (T ^ 2)⁻¹)))
        ≤ 8 * (G ^ 2 / 100) * G ^ 3 * G ^ 8 := by gcongr
      _ ≤ G ^ 14 := by
          have e1 : 8 * (G ^ 2 / 100) * G ^ 3 * G ^ 8 = 8 / 100 * G ^ 13 := by ring
          have e2 : G ^ 14 = G * G ^ 13 := by ring
          have w376869 : 100 * G ^ 13 ≤ G * G ^ 13 := mul_le_mul_of_nonneg_right w005050 (by positivity)
          have : 0 ≤ G ^ 13 := by positivity
          rw [e1, e2]
          linarith
  · have h1 : 100 * A * N * K ≤ 300 * A ^ 4 := by
      have : 100 * A * N * K ≤ 100 * A * (3 * A ^ 2) * A := by gcongr
      have e : 100 * A * (3 * A ^ 2) * A = 300 * A ^ 4 := by ring
      linarith
    have h2 : 300 * A ^ 4 ≤ T := by
      have e : A ^ 6 = A ^ 2 * A ^ 4 := by ring
      have h : 300 * A ^ 4 ≤ A ^ 2 * A ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc 100 * A * N * (K * (T ^ 2)⁻¹) = (100 * A * N * K) * (T ^ 2)⁻¹ := by ring
      _ ≤ T * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = 1 / T := by
          rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ w404670.ne', one_mul, one_div]

end w920300.w164049
