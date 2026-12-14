module
public import P.M85189
public import P.M51218
public import P.M18810
public import P.M32778
public import P.M84783
public import P.M05955
public import P.M51629
public import P.M29024

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w742295

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem w102968 (r : ℕ) : ∑ i : Fin (r + 1), w687699 r i = 0 := by
  have h1 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)
  have h2 : (∑ i ∈ Finset.range (r + 1), (i : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' : ((∑ i ∈ Finset.range (r + 1), i : ℕ) : ℝ) * 2 = (((r + 1) * r : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  simp only [w047857.w687699, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]
  push_cast
  linarith

theorem w317819 (r : ℕ) : ∑ i : Fin (r + 1), w687699 r i ^ 2 ≤ (r + 1) * (r : ℝ) ^ 2 := by
  have h : ∀ i : Fin (r + 1), w687699 r i ^ 2 ≤ (r : ℝ) ^ 2 := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have w802658 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    unfold w047857.w687699
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ) / 2 + (i : ℕ))
      (by linarith : (0 : ℝ) ≤ 3 * (r : ℝ) / 2 - (i : ℕ))]
  calc ∑ i : Fin (r + 1), w687699 r i ^ 2 ≤ ∑ _i : Fin (r + 1), (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (r + 1) * (r : ℝ) ^ 2 := by simp

theorem w180850 (r : ℕ) (x A : ℝ) :
    ∑ i : Fin (r + 1), (x * w687699 r i + A) ^ 2 =
      x ^ 2 * ∑ i : Fin (r + 1), w687699 r i ^ 2 + (r + 1) * A ^ 2 := by
  have h : ∀ i : Fin (r + 1), (x * w687699 r i + A) ^ 2 = x ^ 2 * w687699 r i ^ 2 + 2 * x * A * w687699 r i + A ^ 2 :=
    fun i => by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, w102968, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem w189782 (r : ℕ) {A G : ℝ} (hG : 0 ≤ G) (w091380 : G * r ≤ 2 * A) :
    ∑ i : Fin (r + 1), (((A + G * w687699 r i).toNNReal : ℝ≥0) : ℝ) ^ 2 =
      G ^ 2 * ∑ i : Fin (r + 1), w687699 r i ^ 2 + (r + 1) * A ^ 2 := by
  have h : ∀ i : Fin (r + 1), (((A + G * w687699 r i).toNNReal : ℝ≥0) : ℝ) = G * w687699 r i + A := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have h0 : 0 ≤ A + G * w687699 r i := by
      unfold w047857.w687699
      nlinarith [mul_nonneg hG (sub_nonneg.2 hi)]
    rw [Real.coe_toNNReal _ h0]
    ring
  simp only [h]
  exact w180850 r G A

theorem w471598 {g G R A T E : ℝ} (hg0 : 0 ≤ g) (hG : 0 ≤ G) (w839725 : g ≤ max 1 G) (hR : 0 ≤ R)
    (hRE : R ≤ E) (hT : G ^ 2 * R + A ≤ T) : g ^ 2 * R + A ≤ T + E := by
  have hm : g ^ 2 ≤ 1 + G ^ 2 := by
    rcases le_total 1 G with h | h
    · rw [max_eq_right h] at w839725
      nlinarith
    · rw [max_eq_left h] at w839725
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hm hR]

omit [Fact p.Prime] in
theorem w329019 (L : w325693 p n) :
    L.a • w631223 r L.b L.c = w820791 r (L.a • L.b) (L.a • L.c) := by
  funext i j μ
  show L.a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * L.b j μ + L.c j μ) =
    (r - (i : ℕ)) • (L.a * L.b j μ) + L.a * L.c j μ
  rw [nsmul_eq_mul]
  ring

theorem w433869 (hW : w883580.w356041) (hp : 7 ≤ p) (L : w325693 p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) (j : ℕ) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    ∃ e : ℕ, Odd e ∧ (w883580.Cone.w975879 N (fun _ => L.a • L.b) j μ : ℝ) ≤
      max 1 (μ - 3 * |(L.a : ℝ) * L.b j μ - e * μ|) := by
  obtain ⟨h1, h2⟩ := w883580.Cone.w150995 hW hμ
  have hμ0 : 0 < μ := by linarith
  have w374607 : μ ≠ 0 := hμ0.ne'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha0 : (0 : ℝ) ≤ L.a := L.a.2
  have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.w478416 j μ
  set ω : ℝ≥0 := L.a * L.b j μ / μ.toNNReal with hω
  have w546538 : (ω : ℝ) = L.a * L.b j μ / μ := by
    rw [hω, NNReal.coe_div, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have h3 : 3 * (ω : ℝ) ≤ 2 * p := by
    rw [w546538, ← mul_div_assoc, div_le_iff₀ hμ0]
    by_cases hb : L.b j μ = 0
    · rw [hb, NNReal.coe_zero]
      nlinarith [mul_pos hp0 hμ0]
    · have hlo := (L.w059639 j μ hb).1
      have h3a := L.w500043
      nlinarith [mul_le_mul_of_nonneg_left hb1 ha0, mul_le_mul_of_nonneg_left hlo.le hp0.le, mul_pos hp0 hμ0]
  obtain ⟨e, he, hd⟩ := w920300.w651662.w046951 hp hN h3
  refine ⟨e, he, ?_⟩
  have hg : (w883580.Cone.w975879 N (fun _ => L.a • L.b) j μ : ℝ) = μ * (w964486 N ω : ℝ) := by
    show ((μ.toNNReal * w964486 N ω : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  rw [hg]
  refine (mul_le_mul_of_nonneg_left hd hμ0.le).trans ?_
  rw [mul_max_of_nonneg _ _ hμ0.le]
  refine max_le_max ?_ (le_of_eq ?_)
  · rw [mul_one_div, div_le_one hp0]
    exact h2.le
  · rw [w546538]
    have hq : (L.a : ℝ) * L.b j μ / μ - e = ((L.a : ℝ) * L.b j μ - e * μ) / μ := by
      field_simp
    rw [hq, abs_div, abs_of_pos hμ0]
    field_simp
    try ring

theorem w328425 (hW : w883580.w356041) (hp : 7 ≤ p) (L : w325693 p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) {B : Set ℝ} (hB : w129042 L B) (j : ℕ) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    ∑ i : Fin (r + 1), ((w883580.Cone.w975879 N (fun _ => L.a • L.b) j μ : ℝ) * w687699 r i +
        ∑ _v ∈ N, ((((L.a • L.c) j μ : ℝ≥0) : ℝ) + (r : ℝ) * (((L.a • L.b) j μ : ℝ≥0) : ℝ) / 2)) ^ 2 ≤
      ∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ w884317 L.a L.lo, ∑ i : Fin (r + 1), (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), (w552469 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2 := by
  classical
  obtain ⟨h1, h2⟩ := w883580.Cone.w150995 hW hμ
  have hμ0 : 0 < μ := by linarith
  have ha0 : (0 : ℝ) < L.a := L.a_pos
  have w055743 : (0 : ℝ) ≤ L.b j μ := (L.b j μ).2
  have hc0 : (0 : ℝ) ≤ L.c j μ := (L.c j μ).2
  have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.w478416 j μ
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w568139 : (0.76 : ℝ) = 19 / 25 := by norm_num
  have w401818 : ∑ _v ∈ N, ((((L.a • L.c) j μ : ℝ≥0) : ℝ) + (r : ℝ) * (((L.a • L.b) j μ : ℝ≥0) : ℝ) / 2) =
      3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    push_cast
    ring
  rw [w401818, w180850]
  have hg0 : (0 : ℝ) ≤ w883580.Cone.w975879 N (fun _ => L.a • L.b) j μ := NNReal.coe_nonneg _
  have w221876 : 0 ≤ ∑ i : Fin (r + 1), w687699 r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hRE := w317819 r
  have w112154 : 0 ≤ ∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have w294159 : 0 ≤ ∑ e ∈ w884317 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have w236722 : 0 ≤ ∑ i : Fin (r + 1), (w552469 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨e', w681963, w112245⟩ := w433869 hW hp L hN j hμ
  by_cases hhi : μ ∈ w118222 (L.a : ℝ)
  ·
    have w168975 : 19 / 25 * (L.a : ℝ) ≤ μ := by
      have h := (show 0.76 * (L.a : ℝ) ≤ μ from hhi)
      rwa [w568139] at h
    have w736210 : 0 ≤ w721260 L.a L.b j μ := by
      unfold w721260
      exact le_max_left _ _
    have w912953 : w721260 L.a L.b j μ ≤ 3 * L.a * L.b j μ := by
      unfold w721260
      refine max_le (by positivity) ?_
      have := min_le_left ((L.a : ℝ) * L.b j μ) μ
      nlinarith
    have w407437 : ∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 =
        w721260 L.a L.b j μ ^ 2 * ∑ i : Fin (r + 1), w687699 r i ^ 2 +
          (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2)) ^ 2 := by
      simp only [w186447, Set.indicator_of_mem hhi]
      exact w189782 r w736210 (by nlinarith [mul_le_mul_of_nonneg_right w912953 hr0, mul_nonneg ha0.le hc0])
    refine w471598 hg0 w736210 (w112245.trans (max_le_max le_rfl ?_)) w221876 hRE (by linarith)
    unfold w721260
    rcases w681963 with ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine le_max_of_le_right ?_
      have w860464 : (((2 * 0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [w860464, one_mul]
      rcases le_total ((L.a : ℝ) * L.b j μ) μ with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
    · refine le_trans ?_ (le_max_left _ _)
      have w578897 : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        linarith
      have hab : (L.a : ℝ) * L.b j μ ≤ L.a := by nlinarith
      nlinarith [neg_le_abs ((L.a : ℝ) * L.b j μ - ((2 * k + 1 : ℕ) : ℝ) * μ),
        mul_le_mul_of_nonneg_right w578897 hμ0.le]
  · have hlt : μ < 19 / 25 * (L.a : ℝ) := by
      have h := not_le.1 (show ¬ (0.76 * (L.a : ℝ) ≤ μ) from hhi)
      rwa [w568139] at h
    have w145543 := hB.2 j μ hhi
    have w579418 : (L.b j μ : ℝ) = 0 → ∀ e : ℕ, Odd e → μ - 3 * |(L.a : ℝ) * L.b j μ - e * μ| ≤ 0 := by
      intro hb e he
      rw [hb, mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have : (1 : ℝ) ≤ e := Nat.one_le_cast.2 he.pos
      nlinarith [mul_le_mul_of_nonneg_right this hμ0.le]
    by_cases w800715 : ∃ e ∈ w884317 (L.a : ℝ) L.lo, μ ∈ w861882 (L.a : ℝ) B e
    · obtain ⟨e, w944894, w842380⟩ := w800715
      have w894817 : μ ∈ B := w842380.1.1
      have w337904 : |(L.a : ℝ) - e * μ| < μ / 3 := w842380.2
      have w240005 : ∑ i : Fin (r + 1), (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 ≤
          ∑ e ∈ w884317 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun e => ∑ i : Fin (r + 1), (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2)
          (fun e _ => Finset.sum_nonneg fun i _ => sq_nonneg _) w944894
      by_cases hj : j < L.w675108
      · have hb : L.b j μ = 1 := by rw [w145543]; exact if_pos ⟨hj, w894817⟩
        have w751357 : (L.b j μ : ℝ) = 1 := by rw [hb, NNReal.coe_one]
        have w736210 : 0 ≤ w778375 L.a e μ := by
          unfold w778375
          exact le_max_left _ _
        have w912953 : w778375 L.a e μ ≤ μ := by
          unfold w778375
          exact max_le hμ0.le (by linarith [abs_nonneg ((L.a : ℝ) - e * μ)])
        have w794563 : ∑ i : Fin (r + 1), (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 =
            w778375 L.a e μ ^ 2 * ∑ i : Fin (r + 1), w687699 r i ^ 2 +
              (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2)) ^ 2 := by
          simp only [w130026, Set.indicator_of_mem w842380, if_pos hj]
          exact w189782 r w736210 (by nlinarith [mul_le_mul_of_nonneg_right w912953 hr0,
            mul_le_mul_of_nonneg_right (by linarith : μ ≤ 3 * (L.a : ℝ)) hr0, mul_nonneg ha0.le hc0])
        have hA : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) =
            3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) := by
          rw [w751357, mul_one]
        rw [hA]
        refine w471598 hg0 w736210 (w112245.trans (max_le_max le_rfl ?_)) w221876 hRE (by linarith)
        rw [w751357, mul_one]
        by_cases hee : e' = e
        · subst hee
          unfold w778375
          exact le_max_right _ _
        · refine le_trans ?_ w736210
          rcases abs_lt.1 w337904 with ⟨hc1, w009678⟩
          rcases Nat.lt_or_gt_of_ne hee with h | h
          · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h
            have := mul_le_mul_of_nonneg_right hc hμ0.le
            linarith [le_abs_self ((L.a : ℝ) - e' * μ)]
          · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h
            have := mul_le_mul_of_nonneg_right hc hμ0.le
            linarith [neg_le_abs ((L.a : ℝ) - e' * μ)]
      · have hbz : (L.b j μ : ℝ) = 0 := by
          rw [congrFun (L.w118035.2.2.2 j (not_lt.1 hj)) μ, Pi.zero_apply, NNReal.coe_zero]
        have hcz : (L.c j μ : ℝ) = 0 := by
          rw [congrFun (L.w510227.2.2.2 j (not_lt.1 hj)) μ, Pi.zero_apply, NNReal.coe_zero]
        have w671926 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) = 0 := by
          rw [hbz, hcz]
          ring
        refine w471598 hg0 le_rfl (w112245.trans (max_le_max le_rfl (w579418 hbz e' w681963))) w221876 hRE ?_
        rw [w671926]
        linarith
    ·
      have w220781 : μ ∈ w058728 (L.a : ℝ) L.lo B := by
        intro hmem
        rcases hmem with h | h
        · exact hhi h
        · obtain ⟨e, he, hm⟩ := Set.mem_iUnion₂.1 h
          exact w800715 ⟨e, he, hm⟩
      have w671926 : 0 ≤ 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by positivity
      have w860707 : ∑ i : Fin (r + 1), (w552469 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 =
          (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2)) ^ 2 := by
        simp only [w552469, Set.indicator_of_mem w220781, Real.coe_toNNReal _ w671926, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      have w328243 : μ - 3 * |(L.a : ℝ) * L.b j μ - e' * μ| ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        by_cases hbz : (L.b j μ : ℝ) = 0
        · exact absurd (w579418 hbz e' w681963) (not_le.2 hpos)
        · have w156631 : L.b j μ ≠ 0 := fun h => hbz (by rw [h, NNReal.coe_zero])
          have w500537 : j < L.w675108 ∧ μ ∈ B := by
            by_contra hc
            rw [if_neg hc] at w145543
            exact w156631 w145543
          have w489760 : (L.b j μ : ℝ) = 1 := by rw [w145543, if_pos w500537, NNReal.coe_one]
          have hlo := (L.w059639 j μ w156631).1
          rw [w489760, mul_one] at hpos
          have w005232 : |(L.a : ℝ) - e' * μ| < μ / 3 := by linarith
          have hmem : μ ∈ w861882 (L.a : ℝ) B e' := ⟨⟨w500537.2, hhi⟩, w005232⟩
          have w353203 : e' ∈ w884317 (L.a : ℝ) L.lo := by
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), w681963⟩
            have w384177 : (2 : ℝ) ≤ L.lo := L.w322709
            have he1 : (1 : ℝ) ≤ e' := Nat.one_le_cast.2 w681963.pos
            rcases abs_lt.1 w005232 with ⟨hc1, w009678⟩
            rw [le_div_iff₀ (by linarith)]
            linarith [mul_le_mul_of_nonneg_left hlo.le (by linarith : (0 : ℝ) ≤ e'),
              mul_le_mul_of_nonneg_right he1 hμ0.le]
          exact w800715 ⟨e', w353203, hmem⟩
      exact w471598 hg0 le_rfl (w112245.trans (max_le_max le_rfl w328243)) w221876 hRE (by linarith)

theorem v753082 {t : w228079 r} (ht : w192414 n t) (i : Fin (r + 1)) (j : ℕ) :
    Integrable (fun μ => (t i j μ : ℝ) ^ 2) ((w099946 p).restrict (v383305 p)) := by
  haveI : IsFiniteMeasure (w099946 p) := w883580.v589840.w548934
  obtain ⟨hm, ⟨C, hC⟩, -, -⟩ := ht i
  refine Integrable.of_bound (((hm j).coe_nnreal_real.pow_const 2).aestronglyMeasurable) ((C : ℝ) ^ 2)
    (Filter.Eventually.of_forall fun μ => ?_)
  have h0 : (0 : ℝ) ≤ t i j μ := NNReal.coe_nonneg _
  have h1 : (t i j μ : ℝ) ≤ C := by exact_mod_cast hC j μ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith

end w920300.w651662.w742295
