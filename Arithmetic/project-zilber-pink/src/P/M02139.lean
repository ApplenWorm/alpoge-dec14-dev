import Mathlib
import P.M35830

set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Complex Metric

def w685272 (N : ℕ) : ℂ := exp (2 * Real.pi * I / N)
def w736797 (N : ℕ) (m : ℕ) (s : ℂ) : ℂ := (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (s * ((w685272 N) ^ m)⁻¹) ^ k
def w494152 (N : ℕ) (g : ℂ → ℂ) (s : ℂ) : ℂ := ∑ m : Fin N, g (w685272 N ^ (m : ℕ)) * w736797 N m s
def w584142 (e N : ℕ) (Ψ : (Fin e → ℂ) → ℂ) (x : Fin e → ℂ) : ℂ :=
  ∑ m : Fin e → Fin N, Ψ (fun j => w685272 N ^ (m j : ℕ)) * ∏ j, w736797 N (m j) (x j)

theorem w199761 {N : ℕ} (hN : 0 < N) : IsPrimitiveRoot (w685272 N) N :=
  Complex.isPrimitiveRoot_exp N hN.ne'

theorem w478713 {N : ℕ} (hN : 0 < N) (m : ℕ) : ‖w685272 N ^ m‖ = 1 := by
  rw [norm_pow, (w199761 hN).norm'_eq_one hN.ne', one_pow]

theorem w870907 {N : ℕ} (hN : 0 < N) (m : ℕ) {s : ℂ} (hs : ‖s‖ ≤ 1) : ‖w736797 N m s‖ ≤ 1 := by
  unfold w736797
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∑ k ∈ Finset.range N, (s * ((w685272 N) ^ m)⁻¹) ^ k‖ ≤ N := by
    calc ‖∑ k ∈ Finset.range N, (s * ((w685272 N) ^ m)⁻¹) ^ k‖
        ≤ ∑ k ∈ Finset.range N, ‖(s * ((w685272 N) ^ m)⁻¹) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [norm_pow, norm_mul, norm_inv, w478713 hN, inv_one, mul_one]
          exact pow_le_one₀ (norm_nonneg _) hs
      _ = N := by simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, (s * ((w685272 N) ^ m)⁻¹) ^ k‖ ≤ (N : ℝ)⁻¹ * N :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := inv_mul_cancel₀ hN'.ne'

theorem w474927 {N : ℕ} (hN : 0 < N) (k : ℕ) : w685272 N ^ k = w685272 N ^ (k % N) := by
  conv_lhs => rw [← Nat.div_add_mod k N, pow_add, pow_mul, (w199761 hN).pow_eq_one, one_pow, one_mul]

theorem w710986 {N : ℕ} (hN : 0 < N) (a l : ℕ) (ha : a < N) (hl : l < N) :
    ∑ m : Fin N, (w685272 N ^ a * (w685272 N ^ l)⁻¹) ^ (m : ℕ) = if a = l then (N : ℂ) else 0 := by
  have hw0 : w685272 N ≠ 0 := by unfold w685272; exact Complex.exp_ne_zero _
  rw [Fin.sum_univ_eq_sum_range (fun m => (w685272 N ^ a * (w685272 N ^ l)⁻¹) ^ m)]
  split_ifs with h
  · subst h
    rw [mul_inv_cancel₀ (pow_ne_zero _ hw0)]
    simp
  · have w713276 : w685272 N ^ a * (w685272 N ^ l)⁻¹ ≠ 1 := by
      intro h1
      apply h
      have h2 : w685272 N ^ a = w685272 N ^ l := by
        have := congrArg (· * w685272 N ^ l) h1
        simpa [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hw0)] using this
      exact (w199761 hN).pow_inj ha hl h2
    rw [geom_sum_eq w713276]
    have w462571 : (w685272 N ^ a * (w685272 N ^ l)⁻¹) ^ N = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a N, mul_comm l N, pow_mul, pow_mul,
        (w199761 hN).pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    rw [w462571, sub_self, zero_div]

theorem w138174 {N : ℕ} (hN : 0 < N) (k : ℕ) (s : ℂ) :
    ∑ m : Fin N, (w685272 N ^ (m : ℕ)) ^ k * w736797 N m s = s ^ (k % N) := by
  have hw0 : w685272 N ≠ 0 := by unfold w685272; exact Complex.exp_ne_zero _
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have step : ∀ m : Fin N, (w685272 N ^ (m : ℕ)) ^ k * w736797 N m s =
      (N : ℂ)⁻¹ * ∑ l ∈ Finset.range N, s ^ l * (w685272 N ^ (k % N) * (w685272 N ^ l)⁻¹) ^ (m : ℕ) := by
    intro m
    unfold w736797
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← w474927 hN k]
    rw [mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (m : ℕ) k,
      mul_comm (m : ℕ) l]
    ring
  rw [Finset.sum_congr rfl (fun m _ => step m), ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun l hl => by rw [w710986 hN (k % N) l (Nat.mod_lt _ hN) (Finset.mem_range.1 hl)])]
  rw [Finset.sum_eq_single (k % N)]
  · simp
    field_simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.mod_lt _ hN)) h

theorem w349845 (e N : ℕ) (Ψ : (Fin e → ℂ) → ℂ) : Differentiable ℂ (w584142 e N Ψ) := by
  unfold w584142 w736797
  fun_prop

theorem w866888 {φ : ℂ → ℂ} {M : ℝ} (hφ : DifferentiableOn ℂ φ (ball 0 2))
    (hM : ∀ z ∈ ball (0 : ℂ) 2, ‖φ z‖ ≤ M) :
    ∃ a : ℕ → ℂ, (∀ k, ‖a k‖ ≤ M * (2 / 3) ^ k) ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun k => z ^ k * a k) (φ z) := by
  set R : NNReal := ⟨3 / 2, by norm_num⟩ with hR
  have w666257 : (R : ℝ) = 3 / 2 := rfl
  have w157310 : (0 : NNReal) < R := by
    rw [← NNReal.coe_lt_coe, w666257]; norm_num
  have hd : DifferentiableOn ℂ φ (closedBall 0 R) :=
    hφ.mono (closedBall_subset_ball (by rw [w666257]; norm_num))
  have hps := hd.hasFPowerSeriesOnBall w157310
  have w646646 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  refine ⟨fun k => cauchyPowerSeries φ 0 R k (fun _ => 1), fun k => ?_, fun z hz => ?_⟩
  · have hint : ∫ θ : ℝ in (0)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖ ≤ M * (2 * Real.pi) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := M)
        (f := fun θ => ‖φ (circleMap 0 R θ)‖) (fun θ _ => by
          rw [norm_norm]
          apply hM
          rw [mem_ball_zero_iff, norm_circleMap_zero, w666257]
          norm_num)
      calc _ ≤ ‖∫ θ : ℝ in (0)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖‖ := Real.le_norm_self _
        _ ≤ M * |2 * Real.pi - 0| := h1
        _ = M * (2 * Real.pi) := by rw [sub_zero, abs_of_pos (by positivity)]
    have w384496 : |(R : ℝ)|⁻¹ = 2 / 3 := by rw [w666257]; norm_num
    calc ‖cauchyPowerSeries φ 0 R k (fun _ => 1)‖
        ≤ ‖cauchyPowerSeries φ 0 R k‖ * ∏ _i : Fin k, ‖(1 : ℂ)‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖cauchyPowerSeries φ 0 R k‖ := by simp
      _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖) * |(R : ℝ)|⁻¹ ^ k :=
          norm_cauchyPowerSeries_le _ _ _ _
      _ ≤ ((2 * Real.pi)⁻¹ * (M * (2 * Real.pi))) * (2 / 3) ^ k := by
          rw [w384496]; gcongr
      _ = M * (2 / 3) ^ k := by field_simp
  · have hz' : z ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.eball_coe, mem_ball_zero_iff, w666257]
      linarith
    have h1 := hps.hasSum hz'
    simp only [zero_add] at h1
    convert h1 using 1
    funext k
    have h2 := (cauchyPowerSeries φ 0 R k).map_smul_univ (fun _ => z) (fun _ => (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    rw [h2]

theorem w430848 {N : ℕ} (hN : 0 < N) {φ : ℂ → ℂ} {M : ℝ} (hφ : DifferentiableOn ℂ φ (ball 0 2))
    (hM : ∀ z ∈ ball (0 : ℂ) 2, ‖φ z‖ ≤ M) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    ‖φ s - w494152 N φ s‖ ≤ 8 * M * (8 / 9) ^ N := by
  obtain ⟨a, ha, hsum⟩ := w866888 hφ hM
  have w646646 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  have hI : HasSum (fun k => a k * s ^ (k % N)) (w494152 N φ s) := by
    have h1 : ∀ m : Fin N, HasSum (fun k => (w685272 N ^ (m : ℕ)) ^ k * a k * w736797 N m s)
        (φ (w685272 N ^ (m : ℕ)) * w736797 N m s) :=
      fun m => (hsum _ (w478713 hN m).le).mul_right _
    have h2 := hasSum_sum (s := Finset.univ) (fun m _ => h1 m)
    unfold w494152
    convert h2 using 1
    funext k
    rw [← w138174 hN k s, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => by ring)
  have hD := (hsum s hs).sub hI
  have hg : HasSum (fun k : ℕ => 2 * M * (8 / 9) ^ N * (3 / 4) ^ k) (2 * M * (8 / 9) ^ N * 4) := by
    have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left
      (2 * M * (8 / 9) ^ N)
    convert h1 using 1
    norm_num
  have hb : ∀ k, ‖s ^ k * a k - a k * s ^ (k % N)‖ ≤ 2 * M * (8 / 9) ^ N * (3 / 4) ^ k := by
    intro k
    by_cases hk : k < N
    · rw [Nat.mod_eq_of_lt hk, mul_comm (s ^ k), sub_self, norm_zero]
      positivity
    · replace hk := not_lt.1 hk
      have e1 : ‖s ^ k * a k - a k * s ^ (k % N)‖ ≤ 2 * (M * (2 / 3) ^ k) := by
        calc _ ≤ ‖s ^ k * a k‖ + ‖a k * s ^ (k % N)‖ := norm_sub_le _ _
          _ ≤ M * (2 / 3) ^ k + M * (2 / 3) ^ k := by
            gcongr
            · rw [norm_mul, norm_pow]
              exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)).trans (ha k)
            · rw [norm_mul, norm_pow]
              exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)).trans (ha k)
          _ = _ := by ring
      have e2 : (2 / 3 : ℝ) ^ k ≤ (8 / 9) ^ N * (3 / 4) ^ k := by
        calc (2 / 3 : ℝ) ^ k = (8 / 9) ^ k * (3 / 4) ^ k := by rw [← mul_pow]; norm_num
          _ ≤ (8 / 9) ^ N * (3 / 4) ^ k :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 8 / 9) (by norm_num) hk)
              (by positivity)
      calc _ ≤ 2 * (M * (2 / 3) ^ k) := e1
        _ ≤ 2 * (M * ((8 / 9) ^ N * (3 / 4) ^ k)) := by gcongr
        _ = _ := by ring
  calc ‖φ s - w494152 N φ s‖ ≤ 2 * M * (8 / 9) ^ N * 4 := hD.norm_le_of_bounded hg hb
    _ = 8 * M * (8 / 9) ^ N := by ring

theorem w921623 {N : ℕ} (hN : 0 < N) {g φ : ℂ → ℂ} {δ : ℝ} (hg : ∀ z, ‖g z‖ ≤ 1)
    (hφ : DifferentiableOn ℂ φ (ball 0 2)) (w801912 : ∀ z ∈ ball (0 : ℂ) 2, ‖g z - φ z‖ ≤ δ) {s : ℂ} (hs : ‖s‖ < 1) :
    ‖g s - w494152 N g s‖ ≤ (N + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N := by
  have hM : ∀ z ∈ ball (0 : ℂ) 2, ‖φ z‖ ≤ 1 + δ := fun z hz => by
    calc ‖φ z‖ = ‖g z - (g z - φ z)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖g z‖ + ‖g z - φ z‖ := norm_sub_le _ _
      _ ≤ 1 + δ := add_le_add (hg z) (w801912 z hz)
  have w344415 : s ∈ ball (0 : ℂ) 2 := by rw [mem_ball_zero_iff]; linarith
  have h1 := w430848 hN hφ hM hs.le
  have h2 : ‖w494152 N g s - w494152 N φ s‖ ≤ N * δ := by
    unfold w494152
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ m : Fin N, ‖g (w685272 N ^ (m : ℕ)) * w736797 N m s - φ (w685272 N ^ (m : ℕ)) * w736797 N m s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m : Fin N, δ := Finset.sum_le_sum (fun m _ => by
          rw [← sub_mul, norm_mul]
          have hw : w685272 N ^ (m : ℕ) ∈ ball (0 : ℂ) 2 := by
            rw [mem_ball_zero_iff, w478713 hN]; norm_num
          exact (mul_le_of_le_one_right (norm_nonneg _) (w870907 hN m hs.le)).trans (w801912 _ hw))
      _ = N * δ := by simp
  have h3 := w801912 s w344415
  calc ‖g s - w494152 N g s‖ = ‖((g s - φ s) + (φ s - w494152 N φ s)) - (w494152 N g s - w494152 N φ s)‖ := by
        congr 1; ring
    _ ≤ ‖(g s - φ s) + (φ s - w494152 N φ s)‖ + ‖w494152 N g s - w494152 N φ s‖ := norm_sub_le _ _
    _ ≤ (‖g s - φ s‖ + ‖φ s - w494152 N φ s‖) + ‖w494152 N g s - w494152 N φ s‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (δ + 8 * (1 + δ) * (8 / 9) ^ N) + N * δ := by gcongr
    _ = _ := by ring

theorem w449165 {e N : ℕ} (Ψ : (Fin (e + 1) → ℂ) → ℂ) (x : Fin (e + 1) → ℂ) :
    w584142 (e + 1) N Ψ x = ∑ m0 : Fin N, w736797 N m0 (x 0) *
      w584142 e N (fun y => Ψ (Fin.cons (w685272 N ^ (m0 : ℕ)) y)) (Fin.tail x) := by
  unfold w584142
  rw [← (Fin.consEquiv (fun _ => Fin N)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun m0 _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m' _ => ?_)
  rw [Fin.prod_univ_succ]
  have h1 : (fun j => w685272 N ^ ((Fin.consEquiv (fun _ => Fin N) (m0, m') j : Fin N) : ℕ)) =
      Fin.cons (w685272 N ^ (m0 : ℕ)) (fun j => w685272 N ^ (m' j : ℕ)) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [Fin.consEquiv]
  rw [h1]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  ring

theorem w841220 {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 ≤ δ) : ∀ (e : ℕ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) →
    (∀ x ∈ ball (0 : Fin e → ℂ) 2, ∀ j, ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 2) ∧
      ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) →
    ∀ x : Fin e → ℂ, (∀ j, ‖x j‖ < 1) →
      ‖Ψ x - w584142 e N Ψ x‖ ≤ ((N : ℝ) + 1) ^ e * (((N : ℝ) + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N) := by
  intro e
  induction e with
  | zero =>
    intro Ψ _ _ x _
    have h1 : w584142 0 N Ψ x = Ψ x := by
      unfold w584142
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fintype.sum_unique]
      congr 1
      funext j
      exact j.elim0
    rw [h1, sub_self, norm_zero]
    positivity
  | succ e ih =>
    intro Ψ hΨ w706694 x hx
    set A : ℝ := ((N : ℝ) + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N with hA
    have w671926 : 0 ≤ A := by positivity
    have hx2 : x ∈ ball (0 : Fin (e + 1) → ℂ) 2 := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
      intro j
      linarith [hx j]
    obtain ⟨φ, hφ, w801912⟩ := w706694 x hx2 0
    set g : ℂ → ℂ := fun s => Ψ (Fin.cons s (Fin.tail x)) with hg
    have hgu : ∀ s, g s = Ψ (Function.update x 0 s) := by
      intro s
      rw [hg]
      congr 1
      conv_rhs => rw [← Fin.cons_self_tail x]
      rw [Fin.update_cons_zero]
    have h1 : ‖g (x 0) - w494152 N g (x 0)‖ ≤ A :=
      w921623 hN (fun z => by rw [hgu]; exact hΨ _) hφ (fun z hz => by rw [hgu]; exact w801912 z hz) (hx 0)
    have hgx : g (x 0) = Ψ x := by rw [hg]; simp only [Fin.cons_self_tail]
    set w306442 : Fin N → (Fin e → ℂ) → ℂ := fun m0 y => Ψ (Fin.cons (w685272 N ^ (m0 : ℕ)) y) with w795795
    have h2 : ∀ m0 : Fin N, ‖w306442 m0 (Fin.tail x) - w584142 e N (w306442 m0) (Fin.tail x)‖ ≤ ((N : ℝ) + 1) ^ e * A := by
      intro m0
      refine ih (w306442 m0) (fun y => hΨ _) (fun y hy j => ?_) (Fin.tail x) (fun j => hx j.succ)
      have hy2 : (Fin.cons (w685272 N ^ (m0 : ℕ)) y : Fin (e + 1) → ℂ) ∈ ball (0 : Fin (e + 1) → ℂ) 2 := by
        rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
        rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)] at hy
        intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · rw [Fin.cons_zero, w478713 hN]; norm_num
        · rw [Fin.cons_succ]; exact hy i'
      obtain ⟨φ', hφ', w732472⟩ := w706694 _ hy2 j.succ
      refine ⟨φ', hφ', fun s hs => ?_⟩
      have := w732472 s hs
      rwa [← Fin.cons_update] at this
    have hsplit := w449165 (N := N) Ψ x
    have hI : w494152 N g (x 0) = ∑ m0 : Fin N, w736797 N m0 (x 0) * w306442 m0 (Fin.tail x) := by
      unfold w494152
      refine Finset.sum_congr rfl (fun m0 _ => ?_)
      rw [hg, w795795]
      ring
    have hdiff : Ψ x - w584142 (e + 1) N Ψ x = (g (x 0) - w494152 N g (x 0)) +
        ∑ m0 : Fin N, w736797 N m0 (x 0) * (w306442 m0 (Fin.tail x) - w584142 e N (w306442 m0) (Fin.tail x)) := by
      rw [hsplit, hI, hgx]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    have h3 : ‖∑ m0 : Fin N, w736797 N m0 (x 0) * (w306442 m0 (Fin.tail x) - w584142 e N (w306442 m0) (Fin.tail x))‖ ≤
        N * (((N : ℝ) + 1) ^ e * A) := by
      calc _ ≤ ∑ m0 : Fin N, ‖w736797 N m0 (x 0) * (w306442 m0 (Fin.tail x) - w584142 e N (w306442 m0) (Fin.tail x))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m0 : Fin N, ((N : ℝ) + 1) ^ e * A := Finset.sum_le_sum (fun m0 _ => by
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (w870907 hN m0 (hx 0).le)).trans (h2 m0))
        _ = N * (((N : ℝ) + 1) ^ e * A) := by simp
    have h4 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ e := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    calc _ ≤ ‖g (x 0) - w494152 N g (x 0)‖ + ‖∑ m0 : Fin N, w736797 N m0 (x 0) *
            (w306442 m0 (Fin.tail x) - w584142 e N (w306442 m0) (Fin.tail x))‖ := norm_add_le _ _
      _ ≤ A + N * (((N : ℝ) + 1) ^ e * A) := add_le_add h1 h3
      _ ≤ ((N : ℝ) + 1) ^ e * A + N * (((N : ℝ) + 1) ^ e * A) := by nlinarith
      _ = ((N : ℝ) + 1) ^ (e + 1) * A := by ring

theorem w312531 : w394847 := by
  intro e ε hε
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one e (r := 8 / 9)
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  have w000881 : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ e * (8 / 9) ^ n < ε / (2 * 2 ^ e * 16) :=
    ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, w325738, hN1⟩ := (w000881.and (Filter.eventually_ge_atTop 1)).exists
  have w595136 : 0 < N := hN1
  have w061437 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set K : ℝ := ((N : ℝ) + 1) ^ e with hK
  have hK0 : 0 < K := by positivity
  set δ : ℝ := min 1 (ε / (2 * (K * ((N : ℝ) + 1)))) with hδ
  have w082940 : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  refine ⟨δ, w082940, fun Ψ hΨ w706694 => ⟨w584142 e N Ψ, (w349845 e N Ψ).differentiableOn, fun x hx => ?_⟩⟩
  have hxj : ∀ j, ‖x j‖ < 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos] at hx
    exact hx
  have h1 := w841220 w595136 w082940.le e Ψ hΨ w706694 x hxj
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (2 * (K * ((N : ℝ) + 1))) := min_le_right _ _
  have w182131 : K ≤ 2 ^ e * (N : ℝ) ^ e := by
    rw [hK, ← mul_pow]
    gcongr
    linarith
  have e1 : K * ((N : ℝ) + 1) * δ ≤ ε / 2 := by
    calc K * ((N : ℝ) + 1) * δ ≤ K * ((N : ℝ) + 1) * (ε / (2 * (K * ((N : ℝ) + 1)))) := by gcongr
      _ = ε / 2 := by field_simp
  have e2 : 16 * K * (8 / 9 : ℝ) ^ N ≤ ε / 2 := by
    have w002413 : (0 : ℝ) ≤ (8 / 9) ^ N := by positivity
    calc 16 * K * (8 / 9 : ℝ) ^ N ≤ 16 * (2 ^ e * (N : ℝ) ^ e) * (8 / 9) ^ N := by gcongr
      _ = 16 * 2 ^ e * ((N : ℝ) ^ e * (8 / 9) ^ N) := by ring
      _ ≤ 16 * 2 ^ e * (ε / (2 * 2 ^ e * 16)) := by gcongr
      _ = ε / 2 := by field_simp
  have w002413 : (0 : ℝ) ≤ (8 / 9) ^ N := by positivity
  calc ‖Ψ x - w584142 e N Ψ x‖ ≤ K * (((N : ℝ) + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N) := h1
    _ ≤ K * ((N : ℝ) + 1) * δ + 16 * K * (8 / 9 : ℝ) ^ N := by
        have hh := mul_le_mul_of_nonneg_left hδ1 (by positivity : (0 : ℝ) ≤ 8 * K * (8 / 9) ^ N)
        have w354342 : K * (((N : ℝ) + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N) =
            K * ((N : ℝ) + 1) * δ + 8 * K * (8 / 9) ^ N + 8 * K * (8 / 9) ^ N * δ := by ring
        rw [w354342]
        linarith
    _ ≤ ε := by linarith

end w581521.w926680
