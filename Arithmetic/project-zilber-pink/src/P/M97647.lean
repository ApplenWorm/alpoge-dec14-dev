import P.M87292
import P.M48218

set_option autoImplicit false
noncomputable section
namespace v805736.w418758
open Filter Topology Matrix

theorem w410811 {n : Type} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ} (q : Q.PosDef) (T : Matrix n n ℤ)
    (h : (1 + (3 : ℝ) • T.map (Int.cast : ℤ → ℝ))ᵀ * (Q * (1 + (3 : ℝ) • T.map (Int.cast : ℤ → ℝ))) = Q) : T = 0 := by
  let c : (n → ℤ) → n → ℝ := fun v i => v i
  have w871141 : ∀ v, c (T *ᵥ v) = T.map (Int.cast : ℤ → ℝ) *ᵥ c v := fun v => funext fun i => by simp [c, mulVec, dotProduct]
  generalize T.map (Int.cast : ℤ → ℝ) = S at h w871141
  have b : ∀ v w, (S *ᵥ v) ⬝ᵥ Q *ᵥ w + v ⬝ᵥ Q *ᵥ S *ᵥ w + 3 * ((S *ᵥ v) ⬝ᵥ Q *ᵥ S *ᵥ w) = 0 := fun v w => by
    have := congrArg (fun M => v ⬝ᵥ M *ᵥ w) h
    simp only [← mulVec_mulVec] at this
    rw [dotProduct_mulVec v, vecMul_transpose] at this
    simp only [add_mulVec, one_mulVec, smul_mulVec, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    linarith
  obtain ⟨s, hs⟩ := Finite.exists_le fun k => Q⁻¹ k k + 1
  have lo : ∀ w : n → ℤ, w ≠ 0 → 1 ≤ s * s * (c w ⬝ᵥ Q *ᵥ c w) := fun w a => by
    obtain ⟨k, e⟩ := Function.ne_iff.1 a
    have e1 : (1 : ℝ) ≤ |c w k| := by simp only [c]; exact_mod_cast Int.one_le_abs e
    have e2 := w885205 q (s • c w) k
    have w694113 := q.inv.diag_pos (i := k)
    have w033666 := hs k
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by linarith), mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at e2
    nlinarith
  suffices ∀ v, T *ᵥ v = 0 from Matrix.ext fun i j => by simpa using congrFun (this (Pi.single j 1)) i
  intro v
  by_contra a
  have st : ∀ k : ℕ, ∃ w, T *ᵥ w ≠ 0 ∧ c (T *ᵥ w) ⬝ᵥ Q *ᵥ c (T *ᵥ w) ≤ (4 / 9) ^ k * (c (T *ᵥ v) ⬝ᵥ Q *ᵥ c (T *ᵥ v)) := by
    intro k
    induction k with
    | zero => exact ⟨v, a, by rw [pow_zero, one_mul]⟩
    | succ k ih =>
      obtain ⟨w, a1, a2⟩ := ih
      refine ⟨T *ᵥ w, fun z => ?_, ?_⟩
      · have e := b (c w) (c (T *ᵥ w))
        have l := lo _ a1
        rw [← w871141, ← w871141, z, show c 0 = 0 from funext fun _ => Int.cast_zero, mulVec_zero, dotProduct_zero, dotProduct_zero,
          mul_zero, add_zero, add_zero] at e
        rw [e, mul_zero] at l
        exact l.not_gt one_pos
      · have e := b (c (T *ᵥ w)) (c (T *ᵥ w))
        have p := q.posSemidef.dotProduct_mulVec_nonneg ((2 : ℝ) • c (T *ᵥ w) + (3 : ℝ) • S *ᵥ c (T *ᵥ w))
        simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul] at p
        rw [w871141 (T *ᵥ w), pow_succ', mul_assoc]
        linarith
  have l := lo _ a
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (one_pos.trans_le l)) (show (4 / 9 : ℝ) < 1 by norm_num)
  obtain ⟨w, a1, a2⟩ := st k
  have := (lo _ a1).trans (mul_le_mul_of_nonneg_left a2 (mul_self_nonneg s))
  rw [mul_left_comm] at this
  exact this.not_gt ((mul_lt_mul_of_pos_right hk (one_pos.trans_le l)).trans_eq (inv_mul_cancel₀ (one_pos.trans_le l).ne'))

variable {G A : Type} [Group G] {X : Set A} {a : G → A → A} {j : G → A → ℂ} {μ t : A → ℝ} (K : v037641 X a j μ t)
  {H : G → A → ℂ} {x : A}
include K
theorem v037641.w225675 (z : ℂ) (k : ℕ) (γ : G) (hx : x ∈ X) : ‖z / j γ x ^ k‖ * μ x ^ k = ‖z‖ * μ (a γ x) ^ k :=
  K.norm (h := fun _ => z) k γ hx
section
variable (hH : ∃ (D : ℝ) (p : ℕ), ∀ γ, ∀ y ∈ X, ‖H γ y‖ ≤ D * (t y * t (a γ y)) ^ p)
include hH
theorem v037641.w548113 : ∀ᶠ k in atTop, ∃ (u : G → ℝ) (q : ℕ), Summable u ∧ ∀ γ, 0 ≤ u γ ∧ ∀ y ∈ X,
    ‖H γ y‖ * μ (a γ y) ^ k ≤ u γ * t y ^ q := by
  obtain ⟨c, u, hu, h1⟩ := K.sum
  obtain ⟨D, p, hD⟩ := hH
  filter_upwards [K.small (h := fun _ => 1) ⟨1, 0, by simp⟩ (p + c)] with k ⟨D', w109557, h⟩
  refine ⟨_, p + c, hu.abs.mul_left (|D| * D'), fun γ => ⟨by positivity, fun y hy => ?_⟩⟩
  have w747348 := (K.pos y hy).2
  obtain ⟨w583709, w462446⟩ := K.pos _ (K.mem γ y hy)
  have w810668 := h _ (K.mem γ y hy)
  have w623347 := (hD γ y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity))
  have w355749 := (h1 γ y hy).trans (le_abs_self _)
  rw [norm_one, one_mul] at w810668
  calc _ ≤ |D| * (t y * t (a γ y)) ^ p * (D' * (t (a γ y))⁻¹ ^ (p + c)) := by gcongr
    _ = |D| * D' * (t y * t (a γ y))⁻¹ ^ c * t y ^ (p + c) := by simp only [inv_pow, mul_pow, pow_add]; field_simp
    _ ≤ _ := by gcongr
theorem v037641.v665726 (hx : x ∈ X) (h : ∀ γ, μ (a γ x) < 1) :
    Tendsto (fun k => ‖∑' γ, H γ x / j γ x ^ k‖ * μ x ^ k) atTop (𝓝 0) := by
  obtain ⟨k₀, u, q, hu, b⟩ := (K.w548113 hH).exists
  have p := fun γ => (K.pos _ (K.mem γ x hx)).1.le
  have e : ∀ (z : ℂ) (k : ℕ), ‖z * (μ x ^ k : ℝ)‖ = ‖z‖ * μ x ^ k := fun z k => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos (K.pos x hx).1 k).le]
  have l := tendsto_tsum_of_dominated_convergence (f := fun k γ => H γ x / j γ x ^ k * (μ x ^ k : ℝ)) (g := fun _ => 0)
    (hu.mul_right (t x ^ q)) (fun γ => tendsto_zero_iff_norm_tendsto_zero.2 (by
      simpa only [e, K.w225675 _ _ _ hx, mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (p γ) (h γ)).const_mul ‖H γ x‖))
    ((eventually_ge_atTop k₀).mono fun k hk γ => by
      simp only [e, K.w225675 _ _ _ hx]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (p γ) (h γ).le hk) (norm_nonneg _)).trans ((b γ).2 x hx))
  simpa only [tsum_mul_right, e, tsum_zero, norm_zero] using l.norm
theorem v037641.w405995 {O : Set A} {r R : ℝ} (w575353 : 0 < r) (r1 : r < 1)
    (h : ∀ y ∈ O, (y ∈ X ∧ t y ≤ R) ∧ 2⁻¹ ≤ μ y ∧ ∀ γ ≠ 1, μ (a γ y) ≤ r * μ y) :
    TendstoUniformlyOn (fun k y => ∑' γ, H γ y / j γ y ^ k) (H 1) atTop O := by
  classical
  obtain ⟨k₀, u, q, hu, b⟩ := (K.w548113 hH).exists
  refine Metric.tendstoUniformlyOn_iff.2 fun ε p => ?_
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one w575353.le r1).const_mul ((∑' γ, u γ) * (R ^ q * (2 / r) ^ k₀))
  filter_upwards [l.eventually_lt_const ((mul_zero _).trans_lt p), eventually_ge_atTop k₀, K.w548113 hH]
    with k h1 hk ⟨u', q', hu', b'⟩ y hy
  obtain ⟨⟨hy, h2⟩, h3, h4⟩ := h y hy
  obtain ⟨m, t1⟩ := K.pos y hy
  have w588463 := t1.trans h2
  have w630743 : j 1 y = 1 := mul_left_cancel₀ (K.w833129 1 hy) (by simpa [K.one y hy] using (K.mul 1 1 y hy).2.symm)
  have s : Summable fun γ => H γ y / j γ y ^ k := .of_norm_bounded ((hu'.mul_right (t y ^ q')).div_const (μ y ^ k))
    fun γ => (le_div_iff₀ (by positivity)).2 ((K.w225675 _ _ _ hy).trans_le ((b' γ).2 y hy))
  beta_reduce
  rw [s.tsum_eq_add_tsum_ite 1, w630743, one_pow, div_one, dist_self_add_right]
  refine (tsum_of_norm_bounded ((hu.hasSum.mul_right _).mul_right _) fun γ => ?_).trans_lt h1
  obtain ⟨u0, w747348⟩ := b γ
  split_ifs with e
  · rw [norm_zero]; positivity
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have w583709 := (K.pos _ (K.mem γ y hy)).1
  have w462446 := h4 γ e
  have w810668 := w747348 y hy
  have w623347 : 1 ≤ (2 * μ y) ^ k₀ := one_le_pow₀ (by linarith)
  refine le_of_mul_le_mul_right ((K.w225675 _ _ _ hy).trans_le ?_) (pow_pos m _)
  calc _ = ‖H γ y‖ * μ (a γ y) ^ k₀ * μ (a γ y) ^ n * 1 := by ring
    _ ≤ u γ * t y ^ q * (r * μ y) ^ n * (2 * μ y) ^ k₀ := by gcongr
    _ ≤ u γ * R ^ q * (r * μ y) ^ n * (2 * μ y) ^ k₀ := by gcongr
    _ = _ := by simp only [div_pow, mul_pow, pow_add]; field_simp
end
theorem v037641.w305471 {l : Filter A} {R : ℝ} (h : ∀ᶠ y in l, y ∈ X ∧ t y ≤ R) (c : Tendsto μ l (𝓝 1))
    (c' : ∀ γ, Tendsto (fun y => μ (a γ y)) l (𝓝 (μ (a γ x)))) (f : ∀ γ ≠ 1, μ (a γ x) < 1) : ∃ r, 0 < r ∧ r < 1 ∧
    ∀ᶠ y in l, (y ∈ X ∧ t y ≤ R) ∧ 2⁻¹ ≤ μ y ∧ ∀ γ ≠ 1, μ (a γ y) ≤ r * μ y := by
  obtain ⟨k, u, q, hu, b⟩ := (K.w548113 (H := fun _ _ => 1) ⟨1, 0, by simp⟩).exists
  have S : {γ | ¬ u γ * R ^ q < 4⁻¹ ^ k}.Finite :=
    (hu.mul_right (R ^ q)).tendsto_cofinite_zero.eventually_lt_const (by positivity)
  obtain ⟨r, ⟨w575353, r1⟩, hr⟩ := ((show ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo 2⁻¹ 1 from Ioo_mem_nhdsLT (by norm_num)).and
    ((eventually_all_finite (S.subset (Set.diff_subset (t := {1})))).2 fun γ e =>
      (eventually_gt_nhds (f γ e.2)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r, by linarith, r1, ?_⟩
  filter_upwards [h, c.eventually_const_le (show (2⁻¹ : ℝ) < 1 by norm_num),
    (eventually_all_finite (S.subset (Set.diff_subset (t := {1})))).2 fun γ e =>
      (c' γ).eventually_lt (c.const_mul r) ((hr γ e).trans_eq (mul_one r).symm)] with y h1 h2 h3
  refine ⟨h1, h2, fun γ e => ?_⟩
  by_cases z : u γ * R ^ q < 4⁻¹ ^ k
  · have w747348 := (b γ).2 y h1.1
    rw [norm_one, one_mul] at w747348
    have := lt_of_pow_lt_pow_left₀ k (by norm_num) ((w747348.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (K.pos y h1.1).2) h1.2 q) (b γ).1)).trans_lt z)
    nlinarith
  · exact (h3 γ ⟨z, e⟩).le

end v805736.w418758
