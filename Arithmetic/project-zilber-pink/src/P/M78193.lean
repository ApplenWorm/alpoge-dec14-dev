module
public import P.M09715
public import P.M49943

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w549709 (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) :
    v872073 γ e 1 = w710744 fun μ => (max (max (γ μ) 0 / 2 - e) 0 / 2).toNNReal := by
  have hz : max (-e) 0 = 0 := max_eq_right (neg_nonpos.mpr he)
  funext i μ
  rcases i with _ | i
  · simp [v872073, w710744, w825613.v872073, w825613.v384309, w825613.w321511, w825613.w136937, w825613.w742702, hz]
  · simp [v872073, w710744, w825613.v872073, w825613.v384309, w825613.w321511, w825613.w136937, w825613.w742702, hz]

theorem w599167 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (w605702 : 0 < lam) (μ : ℝ) :
    w063852 k lam μ ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e1 : μ * k / lam = μ / lam * k := by ring
  have e2 : 2 * μ / lam = 2 * (μ / lam) := by ring
  unfold w063852
  rw [e1, e2]
  rcases le_or_gt 0 μ with hμ | hμ
  · have := min_le_left 1 (μ / lam * k)
    have : 0 ≤ μ / lam := div_nonneg hμ w605702.le
    linarith
  · have := min_le_right 1 (μ / lam * k)
    have ht : μ / lam < 0 := div_neg_of_neg_of_pos hμ w605702
    nlinarith

theorem w867183 {k : ℕ} (hk : (16 : ℝ) ≤ k) {l μ : ℝ} (hl : 0 < l)
    (hμ : μ ∈ Set.Icc (l / 2) (2 * l)) : 1 / 2 ≤ w063852 k (8 * l) μ := by
  obtain ⟨h1, h2⟩ := hμ
  have w159613 : min 1 (μ * k / (8 * l)) = 1 := by
    apply min_eq_left
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ μ)]
  unfold w063852
  rw [w159613]
  have : 2 * μ / (8 * l) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem w394413 {ω : v052466} {S : ℝ} {n : ℕ} {g : ℝ → ℝ≥0} (hg : Measurable g) {M : ℝ}
    (hM : 0 ≤ M) (w998494 : ∀ μ, (g μ : ℝ) ≤ M) (w247499 : M ≤ S) (hn : 1 ≤ n) (hS : 1 ≤ S)
    (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w263960 ω S n (fun (_ : Nat.Primes) (_ : Unit) => w710744 g) := by
  unfold w263960 w849085
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨⟨M, hM⟩, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun _ m μ => ?_⟩, by simpa using hS, hP⟩
  · simp only [w710744]
    split_ifs
    · exact hg
    · exact measurable_const
  · simp only [w710744]
    split_ifs
    · exact NNReal.coe_le_coe.mp (w998494 μ)
    · exact zero_le
  · simp [w710744]
  · have : m ≠ 0 := by omega
    simp [w710744, this]
  · simp only [w710744]
    split_ifs
    · exact (w998494 μ).trans w247499
    · simp only [Pi.zero_apply, NNReal.coe_zero]
      linarith

theorem w174905 {k : ℕ} (hk : (16 : ℝ) ≤ k) {l : ℝ} (hl : 0 < l) :
    Measurable (fun μ => (max (max (w063852 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) ∧
    (∀ μ, ((max (max (w063852 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) ≤ 1 / 4) ∧
    ∀ μ ∈ Set.Icc (l / 2) (2 * l),
      (1 : ℝ) / 16 ≤ ((max (max (w063852 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) := by
  have w578897 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
  have w418518 : Measurable (w063852 k (8 * l)) := by
    unfold w063852
    fun_prop
  have hgr : ∀ μ, ((max (max (w063852 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) =
      max (max (w063852 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2 := fun μ =>
    Real.coe_toNNReal _ (div_nonneg (le_max_right _ _) (by norm_num))
  refine ⟨by fun_prop, fun μ => ?_, fun μ hμ => ?_⟩
  · rw [hgr]
    have h1 := w599167 w578897 (by linarith : (0 : ℝ) < 8 * l) μ
    have h2 : max (w063852 k (8 * l) μ) 0 ≤ 1 := max_le h1 zero_le_one
    have h3 : max (max (w063852 k (8 * l) μ) 0 / 2 - 1 / 8) 0 ≤ 3 / 8 :=
      max_le (by linarith) (by norm_num)
    linarith
  · rw [hgr]
    have h1 := w867183 hk hl hμ
    have h2 : 1 / 2 ≤ max (w063852 k (8 * l) μ) 0 := le_max_of_le_left h1
    have h3 : 1 / 8 ≤ max (max (w063852 k (8 * l) μ) 0 / 2 - 1 / 8) 0 :=
      le_max_of_le_left (by linarith)
    linarith

theorem w611409 {S l : ℝ} (c : ℕ) (hS : 100 ≤ S) (hl : S ^ (c * c + 4 * c + 40) ≤ l) :
    ∃ k : ℕ, (16 : ℝ) ≤ k ∧ S ^ c ≤ k ∧ ((k : ℝ) * S) ^ c ≤ 8 * l / k := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have w462571 : ∀ m ≤ c * c + 4 * c + 40, S ^ m ≤ l := fun m hm => (pow_le_pow_right₀ hS1 hm).trans hl
  have w285604 : S ≤ l := by simpa using w462571 1 (by omega)
  refine ⟨⌈S ^ (c + 1)⌉₊, ?_⟩
  have w498784 : S ≤ S ^ (c + 1) := le_self_pow₀ hS1 (by omega)
  have w302204 : S ^ (c + 1) ≤ (⌈S ^ (c + 1)⌉₊ : ℝ) := Nat.le_ceil _
  have w053627 : (⌈S ^ (c + 1)⌉₊ : ℝ) ≤ S ^ (c + 2) := by
    have := Nat.ceil_lt_add_one (pow_nonneg hS0 (c + 1))
    have e : S ^ (c + 2) = S ^ (c + 1) * S := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hS (pow_nonneg hS0 (c + 1)), one_le_pow₀ (n := c + 1) hS1]
  have w532320 : (0 : ℝ) < ⌈S ^ (c + 1)⌉₊ := by linarith
  refine ⟨by linarith, (pow_le_pow_right₀ hS1 (by omega : c ≤ c + 1)).trans w302204, ?_⟩
  rw [le_div_iff₀ w532320]
  have h1 : (⌈S ^ (c + 1)⌉₊ : ℝ) * S ≤ S ^ (c + 3) := by
    have e : S ^ (c + 3) = S ^ (c + 2) * S := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right w053627 hS0
  have h2 : ((⌈S ^ (c + 1)⌉₊ : ℝ) * S) ^ c ≤ S ^ ((c + 3) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg w532320.le hS0) h1 c
  have h3 := mul_le_mul h2 w053627 w532320.le (pow_nonneg hS0 _)
  have h4 : S ^ ((c + 3) * c) * S ^ (c + 2) ≤ l := by
    rw [← pow_add]
    exact w462571 _ (by nlinarith)
  linarith

theorem w756527 {S G L l : ℝ} (c : ℕ) (hS : 40000 ≤ S) (hL2 : 2 ≤ L) (w147088 : 100 * L ≤ S)
    (hl : S ^ (c * c + 4 * c + 40) ≤ l) (w040100 : l ^ 4 ≤ G) :
    12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ G ∧
      12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ l * L ^ (c * c + 4 * c + 40) := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have w262360 : 0 ≤ L := by linarith
  have w462571 : ∀ m ≤ c * c + 4 * c + 40, S ^ m ≤ l := fun m hm => (pow_le_pow_right₀ hS1 hm).trans hl
  have w285604 : S ≤ l := by simpa using w462571 1 (by omega)
  have w308160 : 0 < l := by linarith
  have w831488 : 1 ≤ L ^ (c + 1) := one_le_pow₀ (by linarith)
  have w053812 : l ≤ l * L ^ (c + 1) := le_mul_of_one_le_right w308160.le w831488
  have w846967 : L ^ (c + 1) ≤ S ^ (c + 1) := pow_le_pow_left₀ w262360 (by linarith) _
  have hS2 : (12800 : ℝ) ≤ S ^ 2 := by nlinarith
  have w138681 : 12800 * L ^ (c + 1) ≤ l := by
    calc 12800 * L ^ (c + 1) ≤ S ^ 2 * S ^ (c + 1) := mul_le_mul hS2 w846967 (pow_nonneg w262360 _) (by positivity)
      _ = S ^ (c + 3) := by ring
      _ ≤ l := w462571 _ (by nlinarith)
  have w687945 : 4 * S ^ 30 ≤ l := by
    calc 4 * S ^ 30 ≤ S * S ^ 30 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hS0 30)
      _ = S ^ 31 := by ring
      _ ≤ l := w462571 _ (by nlinarith)
  constructor
  · have h1 : 12800 * (l * L ^ (c + 1)) ≤ l * l := by
      have := mul_le_mul_of_nonneg_left w138681 w308160.le
      linarith
    have h2 : l * l + l ≤ l ^ 4 := by
      have e : l ^ 4 = (l * l) * (l * l) := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ l * l by nlinarith) (by positivity : (0 : ℝ) ≤ l * l)]
    linarith
  · have w649543 : L ^ (c + 1) * 16384 ≤ L ^ (c * c + 4 * c + 40) := by
      have e : L ^ (c * c + 4 * c + 40) = L ^ (c + 1) * L ^ (c * c + 3 * c + 39) := by
        rw [← pow_add]
        congr 1
        ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg w262360 _)
      calc (16384 : ℝ) = 2 ^ 14 := by norm_num
        _ ≤ L ^ 14 := pow_le_pow_left₀ (by norm_num) hL2 14
        _ ≤ L ^ (c * c + 3 * c + 39) := pow_le_pow_right₀ (by linarith) (by nlinarith)
    have h1 : (l * L ^ (c + 1)) * 16384 ≤ l * L ^ (c * c + 4 * c + 40) := by
      calc (l * L ^ (c + 1)) * 16384 = l * (L ^ (c + 1) * 16384) := by ring
        _ ≤ l * L ^ (c * c + 4 * c + 40) := mul_le_mul_of_nonneg_left w649543 w308160.le
    linarith

theorem w458255 {ω : v052466} {S L : ℝ} {Y q : ℕ} [NeZero q] (hS : 40000 ≤ S) (hL2 : 2 ≤ L)
    (w862524 : Real.log S ≤ L) (w147088 : 100 * L ≤ S) (w722820 : (1 : ℝ) ≤ Y) (w146394 : Real.log Y ≤ L)
    (w833300 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y) (w017274 : Real.log q ≤ L) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (∀ m ≤ 13, w323743 ω S m (fun _ : Unit => Q)) ∧
      (∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q) ∧ (q : ℝ) * S ^ 20 ≤ Q ∧ Real.log Q ≤ 100 * L := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have w515559 : Y ≠ 0 := by rintro rfl; norm_num at w722820
  have hs0 : 0 < ⌈S⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hsS : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil S
  have w344415 : (⌈S⌉₊ : ℝ) ≤ 2 * S := by linarith [Nat.ceil_lt_add_one hS0]
  have hs1 : (1 : ℝ) ≤ ⌈S⌉₊ := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = q * (8 * (2 * Y) ^ 13 * ⌈S⌉₊ ^ 40) := ⟨_, rfl⟩
  have w669174 : (Q : ℝ) = q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40) := by rw [hQ]; push_cast; ring
  refine ⟨Q, by rw [hQ]; exact Nat.mul_ne_zero (NeZero.ne q) (Nat.mul_ne_zero
    (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ (by omega))) (pow_ne_zero _ (by omega))), ?_⟩
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w194575 : (1 : ℝ) ≤ 2 * Y := by linarith
  have hA : (0 : ℝ) < (2 * Y) ^ 13 := pow_pos (by linarith) 13
  have hB : (0 : ℝ) < (⌈S⌉₊ : ℝ) ^ 40 := pow_pos (by linarith) 40
  have w955076 := one_le_pow₀ (n := 13) w194575
  have w418250 := one_le_pow₀ (n := 40) hs1
  have hM1 : (1 : ℝ) ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40 := by nlinarith
  have w780477 := mul_le_mul_of_nonneg_right w094685 (by linarith : (0 : ℝ) ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40)
  have hAB := mul_pos hA hB
  have w264161 : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 40 :=
    (pow_le_pow_left₀ hS0 hsS 20).trans (pow_le_pow_right₀ hs1 (by norm_num))
  have w259586 : S ^ 40 ≤ (⌈S⌉₊ : ℝ) ^ 40 := pow_le_pow_left₀ hS0 hsS 40
  have w119461 : Real.log (q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40)) ≤ 100 * L := by
    have w376869 : Real.log 8 ≤ 7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have w107008 : Real.log (2 * Y) ≤ 1 + L := by
      rw [Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < Y).ne']
      linarith
    have w721173 : Real.log (⌈S⌉₊ : ℝ) ≤ 1 + L := by
      have := Real.log_le_log (by linarith) w344415
      rw [Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < S).ne'] at this
      linarith
    rw [Real.log_mul (by linarith : (0 : ℝ) < q).ne' (by linarith : (0 : ℝ) < 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40).ne',
      Real.log_mul (mul_pos (by norm_num) hA).ne' hB.ne', Real.log_mul (by norm_num) hA.ne', Real.log_pow,
      Real.log_pow]
    push_cast
    linarith
  refine ⟨fun m hm => ?_, fun P hP => ?_, ?_, by rw [w669174]; exact w119461⟩
  · unfold w323743
    intro α
    dsimp only
    rw [w669174]
    refine ⟨by linarith, fun P hP => ?_⟩
    have h1 : ((P : ℕ) : ℝ) ^ m ≤ (2 * Y) ^ 13 :=
      (pow_le_pow_left₀ (by positivity) (w833300 P hP) m).trans (pow_le_pow_right₀ w194575 hm)
    have h2 := mul_le_mul h1 w264161 (pow_nonneg hS0 20) hA.le
    linarith
  · have h1 : ((P : ℕ) : ℝ) ≤ (2 * Y) ^ 13 := (w833300 P hP).trans (le_self_pow₀ w194575 (by norm_num))
    have h2 := mul_le_mul h1 w259586 (pow_nonneg hS0 40) hA.le
    rw [w669174, pow_one]
    linarith
  · rw [w669174]
    have w376869 : (1 : ℝ) ≤ 8 * (2 * Y) ^ 13 := by linarith
    have hX : S ^ 20 ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40 := by
      nlinarith [mul_le_mul_of_nonneg_right w376869 hB.le]
    exact mul_le_mul_of_nonneg_left hX (by linarith)

end w883580

