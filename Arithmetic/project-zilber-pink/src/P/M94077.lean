module
public import P.M06398
public import P.M77931
public import P.M87695
public import P.M74114
public import P.M24022

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace w883580

open w883580.v088177 w883580.w613055

def w085832 {g : w566519} {L : ℕ} (m A k : ℕ) (wd r : ℝ) (w682067 : ℝ → ℝ) (t : v298554 g L) (α a : ℕ) :
    ℕ → ℝ → ℝ≥0 := fun d μ =>
  min 1 ((v117186 A a (w698318 m k wd r μ d / w039292 (w592532 m))).toNNReal +
    w710744 (fun ν => (v117186 A (A - 1 - α) (w682067 ν)).toNNReal) d μ + t.w114037 L d μ)

theorem w080415 (g : w566519) (L m : ℕ) (ℓ wd : ℝ) : Measurable (w794037 g L m ℓ wd) :=
  w641152 _ _ _ _ _ _

theorem w084532 {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : w163219 (1 / 20) (w139866 (200 * ℓ) (1 / 20)) :=
  w120115 (by norm_num) (by norm_num) (by linarith)

theorem w745026 {m : ℕ} (hm : 2 ≤ m) :
    0 < ((m : ℝ) ^ 40)⁻¹ ∧ ((m : ℝ) ^ 40)⁻¹ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have w462571 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
  refine ⟨by positivity, ?_⟩
  rw [show (1 / 20 : ℝ) ^ 2 / 100 = (40000 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) w462571

theorem w475529 {g : w566519} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (μ : ℝ) :
    0 ≤ w794037 g L m ℓ wd μ ∧ w794037 g L m ℓ wd μ ≤ 1 := by
  obtain ⟨hh, hh'⟩ := w745026 hm
  unfold w794037 w103172 w725566
  split_ifs
  · exact Set.mem_Icc.mp (w593828 (w084532 hℓ) (by norm_num) (by norm_num) hh hh' _ _ _)
  · exact ⟨le_rfl, zero_le_one⟩

theorem w485285 {g : w566519} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (w721472 : 0 < wd)
    {μ : ℝ} (hμ : 2 * ((m : ℝ) * wd) < μ) : w794037 g L m ℓ wd μ = 0 := by
  obtain ⟨hh, -⟩ := w745026 hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM : 0 < (m : ℝ) * wd := mul_pos hm0 w721472
  have hμ0 : 0 < μ := by linarith
  have hb : 0 < g.w274817 L / 2 := by
    unfold w566519.w274817 w566519.w400052
    have := g.w751549
    positivity
  have hP : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have w661522 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm : (2 : ℝ) ≤ m) 40)
  have w328243 : Real.log (μ / (g.w274817 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.w274817 L / 2)) / ((m : ℝ) ^ 40)⁻¹ =
      Real.log (μ / ((m : ℝ) * wd)) * (m : ℝ) ^ 40 := by
    rw [div_inv_eq_mul, div_inv_eq_mul, Real.log_div hμ0.ne' hb.ne', Real.log_div hM.ne' hb.ne',
      Real.log_div hμ0.ne' hM.ne']
    ring
  have w463900 : Real.log 2 < Real.log (μ / ((m : ℝ) * wd)) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hM]; linarith)
  have w667311 := Real.log_two_gt_d9
  have w728137 := mul_lt_mul_of_pos_right (lt_trans w667311 w463900) hP
  have hρ : (w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) < (m : ℝ) ^ 40 / 20 + 1 := by
    unfold w108474
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / 20 / ((m : ℝ) ^ 40)⁻¹ by positivity)
    rw [div_inv_eq_mul] at this ⊢
    linarith
  unfold w794037 w103172 w725566 w893857
  rw [if_pos hμ0]
  refine w712387 (w084532 hℓ) (by norm_num) (by norm_num) hh ?_
  intro ht
  have w342257 := (Set.mem_Ico.mp ht).2
  have hfl : ((w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℤ) ≤
      ⌊Real.log (μ / (g.w274817 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
        Real.log ((m : ℝ) * wd / (g.w274817 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋ := by
    rw [Int.le_floor, w328243]
    push_cast
    linarith
  have w081924 := Int.le_floor_add (Real.log ((m : ℝ) * wd / (g.w274817 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
    (Real.log (μ / (g.w274817 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.w274817 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
  rw [add_sub_cancel] at w081924
  omega

theorem w264242.w311640 {κ : ℕ} {ω : v052466} {g : w566519} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : w264242 κ ω g L m h k Y ℓ S G wd) : Real.log ((m : ℝ) * wd / g.w274817 L) ≤ (m : ℝ) / 24 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hℓ : 200 ≤ ℓ := hR.w378657
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm1) hR.w414919
  have w012822 : 1 ≤ g.w400052 L := by
    unfold w566519.w400052
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 w012822)) hR.w911430
  have hj : 1 ≤ g.w274817 L := one_le_mul_of_one_le_of_one_le hβ w012822
  have w721472 : 0 < wd := lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hR.w622578
  have hM : 0 < (m : ℝ) * wd := mul_pos (by linarith) w721472
  have w515705 : (m : ℝ) * wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * m by linarith) hM.le
    calc (m : ℝ) * wd = 1 * ((m : ℝ) * wd) := by ring
      _ ≤ 4 * m * ((m : ℝ) * wd) := this
      _ = 4 * ((m : ℝ) ^ 2 * wd) := by ring
  have h1 : Real.log ((m : ℝ) * wd / g.w274817 L) ≤ Real.log (4 * ((m : ℝ) ^ 2 * wd)) :=
    Real.log_le_log (div_pos hM (by linarith)) (le_trans (div_le_self hM.le hj) w515705)
  have h2 : 4 * Real.log (4 * ((m : ℝ) ^ 2 * wd)) ≤ ℓ := by
    have hp : Real.log ((4 * ((m : ℝ) ^ 2 * wd)) ^ 4) = 4 * Real.log (4 * ((m : ℝ) ^ 2 * wd)) := by
      simp [Real.log_pow]
    rw [← hp]
    exact le_trans (Real.log_le_log (by positivity) hR.w014980) hR.w911401
  have h3 : 200 * ℓ ≤ m :=
    le_trans (le_self_pow₀ (by linarith) (by have := hR.w451418; omega)) hR.w182705
  linarith

theorem w497706 {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hb : w849085 n b)
    (hc : w849085 n c) : w849085 n fun d μ => min 1 (a d μ + b d μ + c d μ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => min_le_left _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · exact measurable_const.min (((ha.1 d).add (hb.1 d)).add (hc.1 d))
  · exact min_le_min_left _ (add_le_add (add_le_add (ha.2.2.1 d μ) (hb.2.2.1 d μ)) (hc.2.2.1 d μ))
  · funext μ
    simp [ha.2.2.2 d hd, hb.2.2.2 d hd, hc.2.2.2 d hd]

section
variable {κ : ℕ} {ω : v052466} {g : w566519} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA w563421 : ℕ → ℕ}

theorem w025204 (m A k : ℕ) (wd r : ℝ) (w682067 : ℝ → ℝ) (t : v298554 g L) (α a d : ℕ) (μ : ℝ) :
    w085832 m A k wd r w682067 t α a d μ ≤ 1 :=
  min_le_left _ _

theorem w751088 (hT : w760944 g L m (2 ^ h) k wd r iA w563421) (α a : Fin (2 ^ h)) :
    w849085 (2 * m) (w085832 m (2 ^ h) k wd (r α) (w794037 g L m ℓ wd) (w347701 hT α a α.isLt) α a) := by
  have hr := hT.w058798 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have h1 := w964811 hT.m_ge hT.w529570 hr0 hT.k_pos (2 ^ h) a
  have h2' := w675189 (2 ^ h) (2 ^ h - 1 - α) (w080415 g L m ℓ wd)
  have h2 : w849085 (2 * m)
      (w710744 fun μ => (v117186 (2 ^ h) (2 ^ h - 1 - α) (w794037 g L m ℓ wd μ)).toNNReal) :=
    ⟨h2'.1, h2'.2.1, h2'.2.2.1, fun d hd => h2'.2.2.2 d (by have := hT.m_ge; omega)⟩
  have hn : (w347701 hT α a α.isLt).n ≤ 2 * m := by
    rw [w689377 hT α.isLt a]
    exact w058764 hT a a.isLt
  have h3 := v298554.w401036 (t := w347701 hT α a α.isLt) L hn
  exact w497706 h1 h2 h3

theorem w433605 (hR : w264242 κ ω g L m h k Y ℓ S G wd)
    (hT : w760944 g L m (2 ^ h) k wd r iA w563421) (hE : w878463 g L m h ℓ wd iA w563421)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ : μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) :
    w085832 m (2 ^ h) k wd (r α) (w794037 g L m ℓ wd) (w347701 hT α a α.isLt) α a d μ = 0 := by
  have hr := hT.w058798 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have w721472 := hT.w529570
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hT.k_pos
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have w304552 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hβ := g.w751549
  have w012822 := hR.w449399
  have hj : g.w274817 L = g.β * g.w400052 L := rfl
  have w569242 : 0 < g.w274817 L := by
    rw [hj]
    unfold w566519.w400052
    positivity
  have w061372 : g.w274817 L ≤ wd :=
    le_trans (le_mul_of_one_le_right w569242.le (one_le_pow₀ hm1)) hR.w622578
  have w027988 : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left w721472.le w304552
  have hmm : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    have := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (by linarith : (0 : ℝ) ≤ m) w721472.le)
    nlinarith
  have hX : w698318 m k wd (r α) μ d = 0 := by
    rcases hμ with hμ | hμ
    · apply w080567 w721472 hr0 hT.k_pos
      rw [le_div_iff₀ (by positivity)]
      have e1 : 8 * (k : ℝ) * g.β ≤ wd := by
        calc 8 * (k : ℝ) * g.β ≤ g.β * (8 * k * (m : ℝ) ^ 2) := by
              have := mul_le_mul_of_nonneg_left w304552 (by positivity : (0 : ℝ) ≤ 8 * k * g.β)
              nlinarith
          _ ≤ g.β * g.w400052 L := mul_le_mul_of_nonneg_left w012822 hβ.le
          _ ≤ wd := hj ▸ w061372
      have e2 := mul_le_mul_of_nonneg_right hμ (by positivity : (0 : ℝ) ≤ 2 * k)
      have w694113 := mul_le_mul_of_nonneg_right hr.1 w721472.le
      have w033666 : 0 ≤ (k : ℝ) * g.β := by positivity
      nlinarith
    · have h0 := w071445 m k w721472 hr0 μ d
      have hw : (w985889 (w592532 m) : ℝ) ≤ m := by
        exact_mod_cast w925939 (by have := hT.m_ge; omega)
      rw [w291950 ?_ d] at h0
      · exact le_antisymm h0 (w685803 _ _ _ _ _ _)
      · rw [le_div_iff₀ (mul_pos hr0 w721472)]
        have : (w985889 (w592532 m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hr.2 w721472.le) (by positivity) (by positivity)
        nlinarith
  have hY : w710744 (fun ν => (v117186 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (w794037 g L m ℓ wd ν)).toNNReal) d μ = 0 := by
    have hφ : w794037 g L m ℓ wd μ = 0 := by
      rcases hμ with hμ | hμ
      · apply hE.2.2.2.2 μ
        have h3 : (3 : ℝ) ≤ g.w400052 L := le_trans (by nlinarith) w012822
        rw [hj]
        nlinarith
      · exact w485285 (by have := hT.m_ge; omega) (by linarith [hR.w378657]) w721472 (by linarith)
    simp only [w710744]
    split_ifs <;> simp [hφ, w453870]
  have w512847 : (w347701 hT α a α.isLt).w114037 L d μ = 0 := by
    unfold v298554.w114037
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · apply Set.indicator_of_notMem
      intro hmem
      rcases hμ with hμ | hμ
      · exact absurd (g.w190785 hmem) (not_lt.mpr hμ)
      · have h1 := g.w773715 (Finset.mem_range.mp hi) hmem
        have h2 : g.β * Real.exp (L * g.η) = g.w274817 L := rfl
        linarith
    · rfl
  unfold w085832
  rw [hX, hY, w512847]
  simp [w453870]

end

end w883580
