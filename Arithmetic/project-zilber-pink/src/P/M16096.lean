import P.M89658

noncomputable section
namespace w439130.w906888.w682013.v992012

private theorem w308589 {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have w146387 : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_right _ hB
  have w715732 : 0 < Q ^ 100 := by positivity
  have w320070 : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ w715732
  have w556976 : Q ^ 100 ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  have w951890 : Q ≤ Q ^ 100 := le_self_pow w146387 (by norm_num)
  have h2 : 100 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h2' : Q ^ 2 ≤ Q ^ 100 := Nat.pow_le_pow_right w146387 (by norm_num)
  have hr : r + 1 ≤ (r + 1) ^ n := le_self_pow (by omega) hn.ne'
  have w294697 : (r + 1) ^ n ≤ (p + 1) ^ n * (r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : (p + 1) ^ n * (r + 1) ^ n ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  norm_num at h2
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem w438107 {J u v x z : ℝ} (hu : 0 < u) (w573381 : v ≤ u ^ 4) (w513829 : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have w265392 : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ w265392).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ w265392, mul_comm J]
    exact mul_le_mul_of_nonneg_right w573381 w513829
  exact ⟨hx, by linarith, h1⟩

private theorem w850671 {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (w431371 : 8 * x * u ^ 4 ≤ z) (w925840 : z ≤ W)
    (hlo : z / 2 ^ p ≤ z') (hhi : z' ≤ z / 2 ^ p + 6 * x) :
    x ≤ z' ∧ z' * u ^ 4 ≤ W := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hap : z / 2 ^ p * 2 ^ p = z := div_mul_cancel₀ z h2p.ne'
  have w333658 : 0 ≤ z := le_trans (by positivity) w431371
  have ha0 : 0 ≤ z / 2 ^ p := div_nonneg w333658 h2p.le
  constructor
  · have h1 : x * 2 ^ p ≤ x * (8 * u ^ 4) := mul_le_mul_of_nonneg_left hp₂ hx
    have h2 : x * 2 ^ p ≤ z / 2 ^ p * 2 ^ p := by linarith
    have : x ≤ z / 2 ^ p := le_of_mul_le_mul_right h2 h2p
    linarith
  · have h1 : z / 2 ^ p * (4 * u ^ 4) ≤ z / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hp₁ ha0
    have h2 : z' * u ^ 4 ≤ (z / 2 ^ p + 6 * x) * u ^ 4 :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith

theorem w417016 : w441343 := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, w293824, hV, hUt⟩ := hP.w118401
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨w513829, -, -, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, w127002, w204459⟩ := w308589 hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, w302672⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have w406998 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have w134693 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have w247376 : (n : ℝ) ≤ U := by exact_mod_cast w293824.trans w127002
  have w640354 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast w204459
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have w038255 : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have w857782 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ w038255
  have hV4 : (V : ℝ) ≤ (U : ℝ) ^ 4 := w406998.trans (le_self_pow₀ hu1 (by norm_num))
  have hK : 4 ≤ E.w969710.v533259 n * 530 := by
    unfold E.w969710.v533259
    omega
  have w984489 : t ^ 4 ≤ J := (pow_le_pow_right₀ w038255 hK).trans hKW
  have w072795 : 100 * (U : ℝ) ^ 5 ≤ t :=
    calc 100 * (U : ℝ) ^ 5 ≤ U * (U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (U : ℝ) ^ 6 := by ring
      _ ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ t := hUt
  have w654578 : t ≤ t ^ 2 := le_self_pow₀ w038255 (by norm_num)
  have w918564 : 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ J :=
    calc 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ t ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (w072795.trans w654578) (sq_nonneg t)
      _ = t ^ 4 := by ring
      _ ≤ J := w984489
  have w632629 : 0 ≤ J := le_trans (by positivity) w918564
  have w295866 : J ≤ V * J := le_mul_of_one_le_left w632629 (by linarith)
  have w074339 : (U : ℝ) * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hu1 (by norm_num)) (sq_nonneg t)
  have w246865 : (U : ℝ) ^ 4 * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have w745159 : 0 ≤ (U : ℝ) ^ 4 * t ^ 2 := by positivity
  have hW : 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J := by linarith
  have hstart : ∀ i ∈ Finset.range (G.r + 1),
      8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J - (G.ℓ + 4 * t ^ 2) * i ∧
        V * J - (G.ℓ + 4 * t ^ 2) * i ≤ V * J := by
    intro i hi
    have hi' : (i : ℝ) ≤ G.r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc0 : 0 ≤ G.ℓ + 4 * t ^ 2 := by positivity
    have h1 : (G.ℓ + 4 * t ^ 2) * i ≤ (G.ℓ + 4 * t ^ 2) * G.r :=
      mul_le_mul_of_nonneg_left hi' hc0
    have h2 : t ^ 2 * G.r ≤ t ^ 2 * U := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := by positivity
    constructor <;> nlinarith
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [w505684, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | rfl | ⟨i, hi, hz'⟩
    · exact w438107 hu0 hV4 w632629 le_rfl (by linarith)
    · exact w438107 hu0 hV4 w632629 (by linarith) (by linarith)
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ w857782 (by linarith [hstart i hi])).2 z hz'
      obtain ⟨h1, h2⟩ := w850671 (sq_nonneg t) hP₁ hP₂ (hstart i hi).1
        (hstart i hi).2 hlo hhi
      exact w438107 hu0 hV4 w632629 h1 h2
  · have hcard : (w505684 p G.r (V * J) G.ℓ t).card ≤ 2 + U * (8 * U ^ 4) := by
      unfold w505684
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.range (G.r + 1))
        (fun i : ℕ => w140411.w926195 (t ^ 2) p (V * J - (G.ℓ + 4 * t ^ 2) * i)) (2 ^ p)
        fun i hi =>
        (hL (t ^ 2) p _ w857782 (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul w204459 hp₂
      omega
    have w439582 : ((w505684 p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have w728137 : 100 * (n : ℝ) * (w505684 p G.r (V * J) G.ℓ t).card ≤
        100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) w439582 (Nat.cast_nonneg _) (by positivity)
    have w911673 : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have w264636 : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have w000344 : t ≤ t ^ 3 := le_self_pow₀ w038255 (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith

end w439130.w906888.w682013.v992012
