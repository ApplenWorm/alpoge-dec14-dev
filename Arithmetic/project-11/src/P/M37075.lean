import P.M84950
import P.M24398

section

noncomputable section
namespace w403962.w179356.v298554.w456938
open MvPolynomial Finset

theorem w262656 {k : ℕ} {P : MvPolynomial (Fin k) ℤ} (hP : P ≠ 0) (T : Finset ℚ)
    (hT : T.Nonempty) :
    #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} * #T ≤ P.totalDegree * #T ^ k := by
  classical
  set Q : MvPolynomial (Fin k) ℚ := map (algebraMap ℤ ℚ) P with hQ
  have w307765 : Q ≠ 0 := by
    intro h
    apply hP
    apply map_injective (algebraMap ℤ ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))
    rw [← hQ, h, map_zero]
  have w795580 : Q.totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset _ _)
  have w494584 : ({t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} : Finset (Fin k → ℚ)) =
      {t ∈ Fintype.piFinset fun _ : Fin k => T | eval t Q = 0} := by
    refine Finset.filter_congr fun t _ => ?_
    rw [hQ, eval_map, aeval_def]
  rw [w494584]
  have w240261 := schwartz_zippel_totalDegree w307765 T
  have w735590 : (0 : ℚ≥0) < #T := by exact_mod_cast hT.card_pos
  have w630199 : (0 : ℚ≥0) < (#T : ℚ≥0) ^ k := pow_pos w735590 k
  rw [div_le_div_iff₀ w630199 w735590] at w240261
  have : (#{t ∈ Fintype.piFinset fun _ : Fin k => T | eval t Q = 0} * #T : ℚ≥0) ≤
      (P.totalDegree * #T ^ k : ℚ≥0) :=
    w240261.trans (by gcongr)
  exact_mod_cast this

theorem w207407 {σ : Type} (P : MvPolynomial σ ℤ) (s : σ →₀ ℕ) :
    (P.coeff s).natAbs ≤ w526300 P := by
  unfold w526300
  by_cases h : P.coeff s = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun s => (P.coeff s).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h)

def w560409 (m E : ℕ) (J : ℝ) : ℤ := ⌊Real.exp (E * J / m)⌋

theorem w454195 {m E k : ℕ} {J : ℝ} (hm : 0 < m) {t : Fin k → ℚ}
    (h : w598595 m E J t) :
    ∃ P ∈ w290609.Choice.w383144 k E (w560409 m E J), P ≠ 0 ∧ P.totalDegree ≤ E ∧ aeval
        t P = 0 := by
  obtain ⟨X, hX, w463900, H, w152520, ⟨w795580, w239942⟩, w579418⟩ := h
  refine ⟨H, w290609.Choice.w384974 w795580 fun s => ?_, w152520, w795580, w579418⟩
  have w966046 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have w944736 : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : |H.coeff s| ≤ ((X ^ E : ℕ) : ℤ) := by
    have := (w207407 H s).trans w239942
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have hcR : ((|H.coeff s| : ℤ) : ℝ) ≤ (X : ℝ) ^ E := by exact_mod_cast hc
  have w345303 : Real.log X ≤ J / m := by
    rw [le_div_iff₀ w944736]
    linarith
  have hXE : (X : ℝ) ^ E ≤ Real.exp (E * J / m) := by
    calc (X : ℝ) ^ E = Real.exp (E * Real.log X) := by rw [Real.exp_nat_mul, Real.exp_log w966046]
      _ ≤ Real.exp (E * (J / m)) := Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left w345303 (Nat.cast_nonneg _))
      _ = Real.exp (E * J / m) := by rw [mul_div_assoc]
  unfold w560409
  rw [Int.le_floor]
  exact hcR.trans hXE

theorem w126781 {m E k : ℕ} {J : ℝ} (w513829 : 0 ≤ J) :
    (#(w290609.Choice.w383144 k E (w560409 m E J)) : ℝ) ≤
        3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by
  have hnn : 0 ≤ (E : ℝ) * J / m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) w513829)
      (Nat.cast_nonneg _)
  have hH : 1 ≤ Real.exp (E * J / m) := Real.one_le_exp hnn
  have w462571 : Real.exp (E * J / m) ^ ((E + 1) ^ k) = Real.exp ((E + 1) ^ k * E * J / m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hB0 : 0 ≤ w560409 m E J := Int.floor_nonneg.2 (by linarith)
  have w689696 : ((w560409 m E J : ℤ) : ℝ) ≤ Real.exp (E * J / m) := Int.floor_le _
  have w581741 : (#(Icc (-w560409 m E J) (w560409 m E J)) : ℝ) ≤ 3 * Real.exp (E * J / m) := by
    have h1 := Int.card_Icc_of_le (a := -w560409 m E J) (b := w560409 m E J) (by linarith)
    have h2 : (#(Icc (-w560409 m E J) (w560409 m E J)) : ℝ) =
        (((w560409 m E J + 1 - -w560409 m E J : ℤ)) : ℝ) := by
      rw [← h1]; norm_cast
    rw [h2]; push_cast; linarith
  calc (#(w290609.Choice.w383144 k E (w560409 m E J)) : ℝ)
      ≤ ((#(Icc (-w560409 m E J) (w560409 m E J)) ^ ((E + 1) ^ k) : ℕ) : ℝ) := by
        exact_mod_cast w290609.Choice.w826074 k E _
    _ = (#(Icc (-w560409 m E J) (w560409 m E J)) : ℝ) ^ ((E + 1) ^ k) := by push_cast; rfl
    _ ≤ (3 * Real.exp (E * J / m)) ^ ((E + 1) ^ k) := by gcongr
    _ = 3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by rw [mul_pow, w462571]

theorem w949326 {a k E m : ℕ} {J : ℝ} (ha : 0 < a)
    (w681542 : 4 * a * (E + 2) ^ (k + 1) = m)
    (w513829 : (m : ℝ) ≤ J) : (#(w290609.Choice.w383144 k E (w560409 m E J)) : ℝ) * E <
             Real.exp (J / a) := by
  have w350021 : (0 : ℝ) < a := by exact_mod_cast ha
  have w660781 : (m : ℝ) = 4 * a * ((E : ℝ) + 2) ^ (k + 1) := by rw [← w681542]; push_cast; ring
  have hN1 : (1 : ℝ) ≤ ((E : ℝ) + 2) ^ (k + 1) :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)])
  have w944736 : (0 : ℝ) < m := by rw [w660781]; positivity
  have w632629 : 0 ≤ J := by linarith
  have hL : ((E : ℝ) + 2) ^ (k + 1) ≤ J / (4 * a) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have w772245 : ((E : ℝ) + 1) ^ k * E ≤ ((E : ℝ) + 2) ^ (k + 1) := by
    rw [pow_succ]
    have h1 : ((E : ℝ) + 1) ^ k ≤ ((E : ℝ) + 2) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    exact mul_le_mul h1 (by linarith) (Nat.cast_nonneg _) (by positivity)
  have w354342 : ((E : ℝ) + 1) ^ k * E * J / m ≤ J / (4 * a) := by
    calc ((E : ℝ) + 1) ^ k * E * J / m ≤ ((E : ℝ) + 2) ^ (k + 1) * J / m := by
          rw [div_le_div_iff_of_pos_right w944736]
          exact mul_le_mul_of_nonneg_right w772245 w632629
      _ = J / (4 * a) := by
          rw [w660781]
          field_simp
  have w046396 := w126781 (m := m) (E := E) (k := k) w632629
  have hcast : ((((E + 1) ^ k : ℕ)) : ℝ) = ((E : ℝ) + 1) ^ k := by push_cast; ring
  have w303042 : (E : ℝ) ≤ 3 ^ E := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  have w083233 : E + (E + 1) ^ k ≤ (E + 2) ^ (k + 1) := by
    have h1 : (E + 1) ^ k ≤ (E + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : 1 ≤ (E + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have w091250 : (3 : ℝ) ^ (E + (E + 1) ^ k) ≤ Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) := by
    calc (3 : ℝ) ^ (E + (E + 1) ^ k) ≤ 3 ^ ((E + 2) ^ (k + 1)) :=
          pow_le_pow_right₀ (by norm_num) w083233
      _ ≤ Real.exp 2 ^ ((E + 2) ^ (k + 1)) := pow_le_pow_left₀ (by norm_num) h3 _
      _ = Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  have w098009 : 4 * (J / (4 * a)) = J / a := by field_simp
  calc (#(w290609.Choice.w383144 k E (w560409 m E J)) : ℝ) * E
      ≤ (3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m)) * 3 ^ E :=
        mul_le_mul w046396 w303042 (Nat.cast_nonneg _) (by positivity)
    _ = 3 ^ (E + (E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by rw [pow_add]; ring
    _ ≤ Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) * Real.exp (J / (4 * a)) := by
        refine mul_le_mul w091250 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
        exact_mod_cast w354342
    _ = Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1) + J / (4 * a)) := by rw [Real.exp_add]
    _ < Real.exp (J / a) := by
        rw [Real.exp_lt_exp, ← w098009]
        linarith

theorem v950857 {a k E m : ℕ} {J : ℝ} {T : Finset ℚ} (ha : 0 < a)
    (w681542 : 4 * a * (E + 2) ^ (k + 1) = m)
    (w513829 : (m : ℝ) ≤ J) (hT : Real.exp (J / a) ≤ #T) :
    ∃ t : Fin k → ℚ, (∀ j, t j ∈ T) ∧ ¬ w598595 m E J t := by
  classical
  have hm0 : 0 < m := by rw [← w681542]; positivity
  let Qs : Finset (MvPolynomial (Fin k) ℤ) :=
    (w290609.Choice.w383144 k E (w560409 m E J)).filter
        fun P => P ≠ 0 ∧ P.totalDegree ≤ E
  let w839332 : Finset (Fin k → ℚ) := Qs.biUnion fun P =>
      {t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0}
  have w735590 : 0 < #T := by
    have : (0 : ℝ) < #T := lt_of_lt_of_le (Real.exp_pos _) hT
    exact_mod_cast this
  have w172530 : T.Nonempty := card_pos.1 w735590
  have w137697 := (w949326 ha w681542 w513829).trans_le hT
  have w083233 : #(w290609.Choice.w383144 k E (w560409 m E J)) * E < #T :=
      by exact_mod_cast w137697
  have w967068 : #w839332 * #T ≤ #(w290609.Choice.w383144 k E (w560409 m E J)) * E * #T ^ k :=
      by
    calc #w839332 * #T ≤ (∑ P ∈ Qs, #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0}) * #T :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ P ∈ Qs, #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} * #T := sum_mul _ _ _
      _ ≤ ∑ P ∈ Qs, E * #T ^ k := sum_le_sum fun P hP => by
          obtain ⟨-, h0, hd⟩ := mem_filter.1 hP
          exact (w262656 h0 T w172530).trans (Nat.mul_le_mul_right _ hd)
      _ = #Qs * (E * #T ^ k) := by rw [sum_const, smul_eq_mul]
      _ ≤ #(w290609.Choice.w383144 k E (w560409 m E J)) * (E * #T ^ k) :=
          Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ = #(w290609.Choice.w383144 k E (w560409 m E J)) * E * #T ^ k := by ring
  have w630199 : 0 < #T ^ k := pow_pos w735590 k
  have hlt : #w839332 < #T ^ k := by
    by_contra hc
    rw [not_lt] at hc
    have h1 : #T ^ k * #T ≤ #w839332 * #T := Nat.mul_le_mul_right _ hc
    have h2 : #(w290609.Choice.w383144 k E (w560409 m E J)) * E * #T ^ k < #T * #T ^
        k :=
        Nat.mul_lt_mul_of_pos_right w083233 w630199
    nlinarith
  obtain ⟨t, ht, w371273⟩ := exists_mem_notMem_of_card_lt_card (s := w839332)
      (t := Fintype.piFinset fun _ : Fin k => T)
    (by rw [Fintype.card_piFinset_const]; exact hlt)
  refine ⟨t, fun j => Fintype.mem_piFinset.1 ht j, fun h => w371273 ?_⟩
  obtain ⟨P, w370995, hP0, w513159, hPz⟩ := w454195 hm0 h
  exact mem_biUnion.2 ⟨P, mem_filter.2 ⟨w370995, hP0, w513159⟩, mem_filter.2 ⟨ht, hPz⟩⟩

end w403962.w179356.v298554.w456938

namespace w403962.w179356.v298554

theorem w182171 : w456938 := by
  intro a k E J T ha w513829 hT
  exact w456938.v950857 ha rfl w513829 hT

end w403962.w179356.v298554
