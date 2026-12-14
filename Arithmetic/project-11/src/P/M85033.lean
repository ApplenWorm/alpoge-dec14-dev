import P.M39105

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

variable {K : Type} [Field K] [NumberField K]

private lemma w276879 {x : K} (hx : IsIntegral ℤ x) :
    w351061.ht x ≤ Real.log (max 1 (house x)) := by
  obtain ⟨a, rfl⟩ : ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = x := ⟨⟨x, hx⟩, rfl⟩
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [w351061.ht, div_le_iff₀ hd, NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v (algebraMap (𝓞 K) K a)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    have h1 : v (algebraMap (𝓞 K) K a) ≤ 1 := by
      rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
      exact FinitePlace.norm_le_one K (FinitePlace.maximalIdeal v) a
    rw [Real.posLog_def]
    exact max_eq_left (Real.log_nonpos (by positivity) h1)
  rw [hfin, add_zero]
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v (algebraMap (𝓞 K) K a))
      ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (house (algebraMap (𝓞 K) K a))) := by
        refine Finset.sum_le_sum fun v _ => ?_
        gcongr
        rw [← Real.posLog_eq_log_max_one (house_nonneg _)]
        rw [← InfinitePlace.norm_embedding_eq]
        refine Real.posLog_le_posLog ?_ ?_
        · linarith [norm_nonneg (v.embedding (algebraMap (𝓞 K) K a))]
        exact norm_embedding_le_house _ _
    _ = Real.log (max 1 (house (algebraMap (𝓞 K) K a))) * finrank ℚ K := by
        rw [← Finset.sum_mul, mul_comm, ← InfinitePlace.sum_mult_eq]
        push_cast
        ring

omit [NumberField K] in
private lemma w074360 (F G : K[X]) (m : ℕ) :
    (F * G).coeff m =
      ∑ b ∈ Finset.range (G.natDegree + 1), (if b ≤ m then F.coeff (m - b) else 0) * G.coeff b := by
  conv_lhs => rw [G.as_sum_range_C_mul_X_pow]
  rw [Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, coeff_mul_X_pow', coeff_mul_C]
  split_ifs <;> simp

private lemma w490409 (F G : K[X]) {A B : ℝ} (hF : ∀ j, house (F.coeff j) ≤ A)
    (hG : ∀ j, house (G.coeff j) ≤ B) (m : ℕ) :
    house ((F * G).coeff m) ≤ (G.natDegree + 1) * (A * B) := by
  have hA : 0 ≤ A := (house_nonneg _).trans (hF 0)
  rw [w074360]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ b ∈ Finset.range (G.natDegree + 1),
        house ((if b ≤ m then F.coeff (m - b) else 0) * G.coeff b)
      ≤ ∑ b ∈ Finset.range (G.natDegree + 1), A * B := by
        refine Finset.sum_le_sum fun b _ => (house_mul_le _ _).trans ?_
        refine mul_le_mul ?_ (hG b) (house_nonneg _) hA
        split_ifs
        · exact hF _
        · simpa [house] using hA
    _ = (G.natDegree + 1) * (A * B) := by simp

private lemma w552931 (G : K[X]) {B : ℝ} (hG : ∀ j, house (G.coeff j) ≤ B)
    (k m : ℕ) : house ((G ^ k).coeff m) ≤ ((G.natDegree + 1) * B) ^ k := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs
    · simpa using (house_intCast (K := K) 1).le
    · have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
      rw [h0]
      exact zero_le_one
  | succ k ih =>
    rw [pow_succ]
    refine (w490409 _ _ ih hG m).trans (le_of_eq ?_)
    ring

private lemma w114255 (x y : K) : house (x - y) ≤ house x + house y := by
  have hneg : house (-y) = house y := by simp [house]
  rw [sub_eq_add_neg, ← hneg]
  exact house_add_le _ _

private lemma w256429 (Q E : K[X]) {H M : ℝ} (hH : 0 ≤ H) (hM : 1 ≤ M)
    (hPi : ∀ j, IsIntegral ℤ ((Q * E).coeff j)) (w952469 : ∀ j, IsIntegral ℤ (E.coeff j))
    (w627885 : ∀ j, house ((Q * E).coeff j) ≤ H) (w515585 : ∀ j, house (E.coeff j) ≤ M) (r : ℕ)
    (hr : r ≤ Q.natDegree) :
    IsIntegral ℤ (E.leadingCoeff ^ (r + 1) * Q.coeff (Q.natDegree - r)) ∧
      house (E.leadingCoeff ^ (r + 1) * Q.coeff (Q.natDegree - r)) ≤
        H * ((E.natDegree + 1) * M) ^ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  set n := Q.natDegree with hn
  set e := E.natDegree with he
  set c := E.leadingCoeff with hc
  have hc' : c = E.coeff e := rfl
  have w646646 : 0 ≤ M := zero_le_one.trans hM
  have hcM : house c ≤ M := hc' ▸ w515585 e
  have key : c ^ (r + 1) * Q.coeff (n - r) = c ^ r * (Q * E).coeff (n - r + e) -
      ∑ b ∈ Finset.range e, c ^ r * Q.coeff (n - r + e - b) * E.coeff b := by
    rw [w074360, Finset.sum_congr rfl fun b hb => by
      rw [ite_eq_left (by simp only [Finset.mem_range] at hb; omega)], Finset.sum_range_succ,
      Nat.add_sub_cancel, ← hc', ← he, mul_add, Finset.mul_sum]
    simp only [← mul_assoc]
    ring
  set T : ℝ := if r = 0 then 0 else H * M ^ r * (e + 1) ^ (r - 1) with hT
  have w404670 : 0 ≤ T := by rw [hT]; split_ifs <;> positivity
  have w220495 : ∀ b ∈ Finset.range e, IsIntegral ℤ (c ^ r * Q.coeff (n - r + e - b) * E.coeff b) ∧
      house (c ^ r * Q.coeff (n - r + e - b) * E.coeff b) ≤ T := by
    intro b hb
    simp only [Finset.mem_range] at hb
    by_cases hs : r < e - b
    · have hz : Q.coeff (n - r + e - b) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
      rw [hz, mul_zero, zero_mul, h0]
      exact ⟨isIntegral_zero, w404670⟩
    · rw [not_lt] at hs
      obtain ⟨hu, w382363⟩ := ih (r - (e - b)) (by omega) (by omega)
      have hidx : n - r + e - b = n - (r - (e - b)) := by omega
      have hsplit : c ^ r * Q.coeff (n - r + e - b) * E.coeff b =
          c ^ (e - b - 1) * (c ^ (r - (e - b) + 1) * Q.coeff (n - (r - (e - b)))) * E.coeff b := by
        rw [hidx, ← mul_assoc, ← pow_add]
        congr 3
        omega
      rw [hsplit]
      refine ⟨((w952469 e).pow _ |>.mul hu).mul (w952469 b), ?_⟩
      have hr0 : r ≠ 0 := by omega
      rw [hT, ite_eq_right hr0]
      calc house (c ^ (e - b - 1) * (c ^ (r - (e - b) + 1) * Q.coeff (n - (r - (e - b)))) *
            E.coeff b)
          ≤ M ^ (e - b - 1) * (H * ((e + 1) * M) ^ (r - (e - b))) * M := by
            refine (house_mul_le _ _).trans (mul_le_mul ?_ (w515585 b) (house_nonneg _) (by positivity))
            refine (house_mul_le _ _).trans (mul_le_mul ?_ w382363 (house_nonneg _) (by positivity))
            exact (house_pow _ _).le.trans (pow_le_pow_left₀ (house_nonneg _) hcM _)
        _ = H * M ^ r * (e + 1) ^ (r - (e - b)) := by
            have : M ^ (e - b - 1) * M ^ (r - (e - b)) * M = M ^ r := by
              rw [← pow_add, ← pow_succ]
              congr 1
              omega
            rw [mul_pow, ← this]
            ring
        _ ≤ H * M ^ r * (e + 1) ^ (r - 1) := by
            gcongr
            · linarith
            · omega
  refine ⟨?_, ?_⟩
  · rw [key]
    exact ((w952469 e).pow _ |>.mul (hPi _)).sub (IsIntegral.sum _ fun b hb => (w220495 b hb).1)
  · rw [key]
    refine (w114255 _ _).trans ?_
    have h1 : house (c ^ r * (Q * E).coeff (n - r + e)) ≤ M ^ r * H :=
      (house_mul_le _ _).trans (mul_le_mul ((house_pow _ _).le.trans
        (pow_le_pow_left₀ (house_nonneg _) hcM _)) (w627885 _) (house_nonneg _) (by positivity))
    have h2 : house (∑ b ∈ Finset.range e, c ^ r * Q.coeff (n - r + e - b) * E.coeff b) ≤ e * T :=
      (house_sum_le_sum_house _ _).trans ((Finset.sum_le_sum fun b hb => (w220495 b hb).2).trans
        (by simp))
    refine (add_le_add h1 h2).trans ?_
    rw [hT]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp
    · rw [ite_eq_right h.ne']
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have h1 : (1 : ℝ) ≤ (e + 1) ^ r' :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
      have w534046 : 0 ≤ H * M ^ (r' + 1) := by positivity
      simp only [Nat.add_sub_cancel, mul_pow, pow_succ (_ + 1 : ℝ) r']
      nlinarith [mul_le_mul_of_nonneg_left h1 w534046, (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

theorem w558944 {P D : (𝓞 K)[X]} (k : ℕ) {ℓ : ℝ} (hD : D ≠ 0)
    (hdvd : D.map (algebraMap (𝓞 K) K) ^ k ∣ P.map (algebraMap (𝓞 K) K))
    (hP : ∀ j, Real.log (max 1 (house ((P.coeff j : 𝓞 K) : K))) ≤ ℓ)
    (hD' : ∀ j, Real.log (max 1 (house ((D.coeff j : 𝓞 K) : K))) ≤ ℓ) (j : ℕ) :
    w351061.ht ((P.map (algebraMap (𝓞 K) K) / D.map (algebraMap (𝓞 K) K) ^ k).coeff j) ≤
      (4 * P.natDegree + 4) * ((k + 1) * (ℓ + Real.log (D.natDegree + 2)) + Real.log
          (P.natDegree + 2) + 1) := by
  have hinj := RingOfIntegers.coe_injective (K := K)
  have hℓ : 0 ≤ ℓ := (Real.log_nonneg (le_max_left _ _)).trans (hP 0)
  have hp0 : (0 : ℝ) ≤ P.natDegree := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ D.natDegree := Nat.cast_nonneg _
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have w800614 : 0 ≤ Real.log (P.natDegree + 2) := Real.log_nonneg (by linarith)
  have w714531 : 0 ≤ Real.log (D.natDegree + 2) := Real.log_nonneg (by linarith)
  have w938013 : 0 ≤ Real.log (D.natDegree + 1) := Real.log_nonneg (by linarith)
  have w218084 : Real.log (D.natDegree + 1) ≤ Real.log (D.natDegree + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  set w313887 := P.map (algebraMap (𝓞 K) K) with w248363
  set w861256 := D.map (algebraMap (𝓞 K) K) with w732115
  set E := w861256 ^ k with hE
  set Q := w313887 / E with hQ
  have w076856 : E ≠ 0 := pow_ne_zero _ ((Polynomial.map_ne_zero_iff hinj).mpr hD)
  have w015511 : Q * E = w313887 := by rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' w076856 hdvd
  by_cases hj : Q = 0 ∨ Q.natDegree < j
  · have hz : Q.coeff j = 0 := by
      rcases hj with h | h
      · rw [h, coeff_zero]
      · exact coeff_eq_zero_of_natDegree_lt h
    rw [hz, w351061.ht, Height.logHeight₁_zero, zero_div]
    positivity
  rw [not_or, not_lt] at hj
  obtain ⟨w307765, hj⟩ := hj
  have w354342 : ∀ x : 𝓞 K, Real.log (max 1 (house (x : K))) ≤ ℓ →
      house (algebraMap (𝓞 K) K x) ≤ Real.exp ℓ :=
    fun x hx => (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).mp hx)
  have w627885 : ∀ i, house (w313887.coeff i) ≤ Real.exp ℓ := fun i => by rw [coeff_map]; exact w354342 _ (hP i)
  have w706330 : ∀ i, house (w861256.coeff i) ≤ Real.exp ℓ := fun i => by
    rw [coeff_map]; exact w354342 _ (hD' i)
  set M := ((D.natDegree + 1) * Real.exp ℓ) ^ k with w357003
  have w515585 : ∀ i, house (E.coeff i) ≤ M := fun i => by
    have := w552931 w861256 w706330 k i
    rwa [w732115, natDegree_map_eq_of_injective hinj] at this
  have w603626 : 1 ≤ Real.exp ℓ := Real.one_le_exp hℓ
  have hM : 1 ≤ M := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) w603626)
  have hPi : ∀ i, IsIntegral ℤ ((Q * E).coeff i) := fun i => by
    rw [w015511, coeff_map]; exact RingOfIntegers.isIntegral_coe _
  have w952469 : ∀ i, IsIntegral ℤ (E.coeff i) := fun i => by
    rw [hE, w732115, ← Polynomial.map_pow, coeff_map]; exact RingOfIntegers.isIntegral_coe _
  set n := Q.natDegree with hn
  set e := E.natDegree with he
  have w795580 : n + e = P.natDegree := by
    rw [hn, he, ← natDegree_mul w307765 w076856, w015511, w248363, natDegree_map_eq_of_injective hinj]
  set r := n - j with hr
  obtain ⟨hu, w382363⟩ := w256429 Q E (Real.exp_pos ℓ).le hM hPi w952469
    (by rw [w015511]; exact w627885) w515585 r (by omega)
  have hnr : n - r = j := by omega
  rw [← hn, hnr] at hu w382363
  set c := E.leadingCoeff with hc
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr w076856
  have hcM : house c ≤ M := w515585 e
  have hsplit : Q.coeff j = (c ^ (r + 1))⁻¹ * (c ^ (r + 1) * Q.coeff j) := by
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ hc0)]
  have w774704 : w351061.ht (Q.coeff j) ≤
      (r + 1) * w351061.ht c + w351061.ht (c ^ (r + 1) * Q.coeff j) := by
    conv_lhs => rw [hsplit]
    simp only [w351061.ht]
    rw [← mul_div_assoc, ← add_div]
    gcongr
    refine (Height.logHeight₁_mul_le _ _).trans (le_of_eq ?_)
    rw [Height.logHeight₁_inv, Height.logHeight₁_pow]
    push_cast
    ring
  have hc1 : w351061.ht c ≤ Real.log M :=
    (w276879 (w952469 e)).trans (Real.log_le_log (by positivity) (max_le hM hcM))
  have hu1 : w351061.ht (c ^ (r + 1) * Q.coeff j) ≤ Real.log (Real.exp ℓ * ((e + 1) * M) ^ r) := by
    refine (w276879 hu).trans (Real.log_le_log (by positivity) (max_le ?_ w382363))
    exact one_le_mul_of_one_le_of_one_le w603626 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]) hM))
  have w260099 : Real.log M = k * (Real.log (D.natDegree + 1) + ℓ) := by
    rw [w357003, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have w225177 : Real.log (Real.exp ℓ * ((e + 1) * M) ^ r) =
      ℓ + r * (Real.log (e + 1) + Real.log M) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
      Real.log_mul (by positivity) (by positivity)]
  have hrp : (r : ℝ) ≤ P.natDegree := by exact_mod_cast (show r ≤ P.natDegree by omega)
  have w480414 : Real.log (e + 1) ≤ Real.log (P.natDegree + 2) := by
    refine Real.log_le_log (by positivity) ?_
    have : (e : ℝ) ≤ P.natDegree := by exact_mod_cast (show e ≤ P.natDegree by omega)
    linarith
  have w998727 : 0 ≤ Real.log (e + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  refine w774704.trans ?_
  rw [w225177, w260099] at hu1
  rw [w260099] at hc1
  have hX : k * (Real.log (D.natDegree + 1) + ℓ) ≤ (k + 1) * (ℓ + Real.log (D.natDegree + 2)) := by
    nlinarith
  have w966046 : 0 ≤ k * (Real.log (D.natDegree + 1) + ℓ) := by positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  nlinarith [mul_le_mul hrp hX w966046 hp0, mul_le_mul hrp w480414 w998727 hp0,
    mul_le_mul_of_nonneg_left hc1 (by linarith : (0 : ℝ) ≤ r + 1)]

end w403962.w578840
