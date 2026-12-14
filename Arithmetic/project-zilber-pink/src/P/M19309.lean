module
public import P.M17333
public import P.M09715
public import P.M81228
public import P.M89322

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w028708
open w357961 w357961.w080701 w903466

theorem w591395 {t lam : ℝ} (hl : 0 < lam) (μ : ℝ) : w610601 t lam μ ≤ 1 := by
  unfold w610601 w437900 w367875
  have h1 := min_le_left (1 : ℝ) (max μ 0 / t)
  have h2 : 0 ≤ max μ 0 / lam := div_nonneg (le_max_right _ _) hl.le
  linarith

theorem w314934 (t lam : ℝ) : Measurable (w610601 t lam) := by
  unfold w610601 w437900 w367875
  fun_prop

theorem w457645 {γ : ℝ → ℝ} (w418518 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (r : ℕ)
    {m : ℕ} (hm : B ≤ m) : w849085 m (v872073 γ (1 / (2 * (B : ℝ))) r) := by
  refine ⟨fun i => ?_, ⟨((r : ℝ) / 4).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · exact (w825613.w879959 w418518 _ r i).real_toNNReal
  · exact Real.toNNReal_le_toNNReal (w825613.w948347 (hγ μ) (by positivity) r i)
  · exact Real.toNNReal_le_toNNReal (w825613.w333601 (by positivity) r (Nat.le_succ i))
  · funext μ
    show (w825613.v872073 (γ μ) _ r i).toNNReal = 0
    rw [w825613.w088863 (hγ μ) hB r (hm.trans hi)]
    simp

theorem w419511 {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (v872073 γ e r i μ : ℝ) ≤ r / 4 := by
  show ((w825613.v872073 (γ μ) e r i).toNNReal : ℝ) ≤ _
  rw [Real.coe_toNNReal _ (w825613.w536109 _ _ _ _)]
  exact w825613.w948347 (hγ μ) he r i

theorem w739681 (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (v872073 γ e r i μ : ℝ) ≤ v872073 γ e r (i + 1) μ + max (γ μ) 0 := by
  show ((w825613.v872073 (γ μ) e r i).toNNReal : ℝ) ≤ ((w825613.v872073 (γ μ) e r (i + 1)).toNNReal : ℝ) + _
  rw [Real.coe_toNNReal _ (w825613.w536109 _ _ _ _), Real.coe_toNNReal _ (w825613.w536109 _ _ _ _)]
  exact w825613.w841860 he r i

theorem w497086 {t lam : ℝ} (ht : 0 < t) (w326185 : t ≤ lam) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') :
    |(v872073 (w610601 t lam) e r i μ : ℝ) - v872073 (w610601 t lam) e r i μ'| ≤ r / 2 * |Real.log μ - Real.log μ'| := by
  have hc : ∀ x, (v872073 (w610601 t lam) e r i x : ℝ) = w825613.v872073 (w610601 t lam x) e r i := fun x =>
    Real.coe_toNNReal _ (w825613.w536109 _ _ _ _)
  rw [hc, hc]
  have h1 := w825613.w156699 (γ := w610601 t lam μ) (γ' := w610601 t lam μ') he r i
  have hg : ∀ x, 0 < x → w610601 t lam x = w648824.w464261 t lam x := by
    intro x hx
    unfold w610601 w437900 w367875 w648824.w464261
    rw [max_eq_left hx.le]
    ring
  have h2 := w648824.w518175 ht w326185 hμ hμ'
  rw [← hg μ hμ, ← hg μ' hμ'] at h2
  calc _ ≤ (r : ℝ) / 4 * |max (w610601 t lam μ) 0 - max (w610601 t lam μ') 0| := h1
    _ ≤ (r : ℝ) / 4 * (2 * |Real.log μ - Real.log μ'|) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem w942079 {k : ℕ} {lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    v872073 (w063852 k lam) e N = v872073 (w610601 (lam / k) ((k : ℝ) * (lam / k))) e N := by
  funext i μ
  show (w825613.v872073 (w063852 k lam μ) e N i).toNNReal =
    (w825613.v872073 (w610601 (lam / k) ((k : ℝ) * (lam / k)) μ) e N i).toNNReal
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases le_or_gt 0 μ with hμ | hμ
  · have : w063852 k lam μ = w610601 (lam / k) ((k : ℝ) * (lam / k)) μ := by
      unfold w063852 w610601 w437900 w367875
      rw [max_eq_left hμ, mul_div_cancel₀ lam hk'.ne', div_div_eq_mul_div]
      ring
    rw [this]
  · have h1 : w063852 k lam μ ≤ 0 := by
      unfold w063852
      have hx : μ * k / lam ≤ μ / lam := div_le_div_of_nonneg_right (by nlinarith) hl.le
      have hm := min_le_right (1 : ℝ) (μ * k / lam)
      have w441559 : 2 * μ / lam = 2 * (μ / lam) := by ring
      rw [w441559]
      linarith
    have h2 : w610601 (lam / k) ((k : ℝ) * (lam / k)) μ ≤ 0 := by
      unfold w610601 w437900 w367875
      rw [max_eq_right hμ.le]
      simp
    rw [w825613.w394039 h1 he, w825613.w394039 h2 he]

theorem w659204 (γ : ℝ → ℝ) (e : ℝ) : v872073 γ e 0 = 0 := by
  funext i μ
  show (w825613.v872073 (γ μ) e 0 i).toNNReal = 0
  simp [w825613.v872073]

theorem w365011 (H N' : ℕ) : Loc (w258373 H N') := by
  refine ⟨{v558972 H 0, v558972 N' 1}, fun x y hxy => ?_⟩
  have h0 : x (v558972 H 0) = y (v558972 H 0) := hxy _ (by simp)
  have h1 : x (v558972 N' 1) = y (v558972 N' 1) := hxy _ (by simp)
  simp only [w258373, w136914, v724479]
  rw [h0, h1]

theorem w812264 (N' : ℕ) : Loc (w752671 N') := by
  refine ⟨{v558972 N' 2, v558972 N' 1}, fun x y hxy => ?_⟩
  have h0 : x (v558972 N' 2) = y (v558972 N' 2) := hxy _ (by simp)
  have h1 : x (v558972 N' 1) = y (v558972 N' 1) := hxy _ (by simp)
  simp only [w752671, w136914, v724479]
  rw [h0, h1]

theorem v050269 {S G L z lam Y Q N : ℝ} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ L)
    (w147088 : Real.log S ≤ L) (w406982 : Real.log G ≤ L) (w396579 : Real.log Y ≤ L) (hY : 1 ≤ Y) (w922698 : 1 ≤ z)
    (w055033 : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (w605702 : S ^ 40 ≤ lam) :
    N * ((S ^ 30 + 240 * lam * (40 * Real.sqrt (2 * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * (2 * Y))) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 4 * 10 ^ 8 * N * lam * z * L ^ 3 := by
  set σ := Real.sqrt (2 * Real.log Q + 2) with hσ
  have w497336 : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hσ2 : σ ^ 2 = 2 * Real.log Q + 2 := Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have w732630 : 0 < σ := by linarith
  have w401600 : σ ^ 2 ≤ 16 * z := by rw [hσ2]; linarith
  have hS0 : 0 < S := by linarith
  have w333658 : 0 < z := by linarith
  have w205120 : Real.log z ≤ L / 2 := by
    have h1 : Real.log z ≤ Real.log (Real.sqrt S) := Real.log_le_log w333658 w055033
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have w650891 : Real.log σ ≤ 2 * L := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (σ ^ 2) ≤ Real.log (16 * z) := Real.log_le_log (by positivity) w401600
    have h3 : Real.log (16 * z) = Real.log 16 + Real.log z := Real.log_mul (by norm_num) w333658.ne'
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [h1]; linarith
  have w203203 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have w870257 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul w732630.ne' (by positivity), Real.log_pow]; push_cast; ring
  set A := 1 + Real.log (σ * G ^ 2) with w948971
  have w671926 : 0 ≤ A := by rw [w948971, hA]; linarith
  have w133273 : A ≤ 5 * L := by rw [w948971, hA]; linarith
  set ρ := 40 * σ * A + 4 with hρ
  have w401770 : 0 ≤ ρ := by positivity
  have w519287 : 2 ≤ σ * L := by
    have := mul_le_mul hσ1 hL2 (by norm_num) w732630.le
    linarith
  have w123418 : ρ ≤ 202 * σ * L := by
    have : σ * A ≤ σ * (5 * L) := mul_le_mul_of_nonneg_left w133273 w732630.le
    rw [hρ]; linarith
  have w337119 : ρ ^ 2 ≤ 652864 * z * L ^ 2 := by
    have h1 : ρ ^ 2 ≤ (202 * σ * L) ^ 2 := pow_le_pow_left₀ w401770 w123418 2
    have h2 : (202 * σ * L) ^ 2 = 40804 * σ ^ 2 * L ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * L ^ 2 ≤ 40804 * (16 * z) * L ^ 2 := by
      have := sq_nonneg L
      gcongr
    linarith
  have w675721 : Real.log (2 * (2 * Y)) ≤ 2 * L := by
    rw [show (2 : ℝ) * (2 * Y) = 4 * Y by ring, Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    linarith
  have w070698 : 0 ≤ Real.log (2 * (2 * Y)) := Real.log_nonneg (by linarith)
  have w740422 : 0 ≤ lam := le_trans (by positivity) w605702
  have hT : 240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y)) ≤ 313374720 * (lam * z * L ^ 3) := by
    have h1 : lam * ρ ^ 2 ≤ lam * (652864 * z * L ^ 2) := mul_le_mul_of_nonneg_left w337119 w740422
    have h2 : lam * ρ ^ 2 * Real.log (2 * (2 * Y)) ≤ lam * (652864 * z * L ^ 2) * (2 * L) :=
      mul_le_mul h1 w675721 w070698 (by positivity)
    have h3 : lam * (652864 * z * L ^ 2) * (2 * L) = 1305728 * (lam * z * L ^ 3) := by ring
    linarith
  have w595136 : 0 ≤ N := by linarith
  have w938736 : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) w605702
  have w643367 : 8 ≤ L ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 3
    norm_num at this; linarith
  have w811480 : 8 ≤ z * L ^ 3 := by
    have := mul_le_mul w922698 w643367 (by norm_num) w333658.le
    linarith
  have w376869 : 8 * lam ≤ lam * z * L ^ 3 := by
    have := mul_le_mul_of_nonneg_left w811480 w740422
    linarith
  have w690640 := mul_le_mul_of_nonneg_left hT w595136
  have w790653 := mul_le_mul_of_nonneg_left w938736 w595136
  have w393059 := mul_le_mul_of_nonneg_left w376869 w595136
  have w578794 : S ^ 30 ≤ N * S ^ 30 := le_mul_of_one_le_left (by positivity) hN
  have hE : N * ((S ^ 30 + 240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y))) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y))) + 3 * S ^ 30 := by ring
  have hR : 4 * 10 ^ 8 * N * lam * z * L ^ 3 = 400000000 * (N * (lam * z * L ^ 3)) := by ring
  have w043364 : N * (313374720 * (lam * z * L ^ 3)) = 313374720 * (N * (lam * z * L ^ 3)) := by ring
  have w870891 : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [w043364] at w690640
  rw [w870891] at w393059
  have hX : 0 ≤ N * (lam * z * L ^ 3) := by positivity
  linarith

theorem w757718 {S z : ℝ} {Y q n : ℕ} (hS : 1 ≤ S) (hY : 1 ≤ Y) (hq : 1 ≤ q) (hn : 6 ≤ n)
    (hnz : (n : ℝ) ≤ z) (w981415 : n * Real.log Y ≤ z) (hqz : Real.log q ≤ z) (w712974 : 20 * Real.log S ≤ z) :
    Real.log ((Y * (max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊) : ℕ) : ℝ) ≤ 7 * z := by
  have w722820 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have w727210 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have w264161 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hc1 : (1 : ℝ) ≤ ((⌈S ^ 20⌉₊ : ℕ) : ℝ) := w264161.trans (Nat.le_ceil _)
  have hM1 : (1 : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := by
    exact_mod_cast hq.trans (le_max_left _ _)
  have w203211 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have w692140 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg w722820
  have hA : Real.log (Y : ℝ) ≤ z := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) w692140
    linarith
  have hB : Real.log ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) ≤ 4 * z := by
    rcases le_total q ((2 * Y) ^ (n + 6)) with h | h
    · rw [max_eq_right h]
      push_cast
      rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)]
      have h1 : ((n + 6 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
      have h2 : 0 ≤ Real.log 2 + Real.log (Y : ℝ) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      have h4 := mul_le_mul_of_nonneg_left w203211 (show (0 : ℝ) ≤ 2 * n by linarith)
      nlinarith
    · rw [max_eq_left h]
      linarith
  have hC : Real.log ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * z := by
    have h1 : ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      linarith
    have h2 : Real.log ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ Real.log (2 * S ^ 20) :=
      Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  push_cast at hB
  linarith

end w883580.w028708
