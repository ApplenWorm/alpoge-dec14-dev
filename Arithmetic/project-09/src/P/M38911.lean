import P.M61363
import P.M80560
import P.M19857
import P.M08112

noncomputable section

open Metric Set Filter Topology

namespace w439130.w772194

open w438592.w829726.w394215 w438592.w829726.w868063
  w438592.w829726.w152171

variable {n : ℕ}

private def w770584 (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    if j < k then Polynomial.C (P.coeff k) * Polynomial.X ^ (k - 1 - j) else 0

private def w809976 (P : Polynomial (MvPolynomial (Fin n) ℂ)) (ξ : v506607 n) : Polynomial ℂ :=
  P.map (MvPolynomial.eval ξ)

private def w969759 (Z : v748001 n) (b : Polynomial (MvPolynomial (Fin n) ℂ)) (h : v506607 n × ℂ → ℂ) (j : ℕ)
    (ξ : v506607 n) : ℂ :=
  ∑ r ∈ (w809976 Z.eqn ξ).roots.toFinset, h (ξ, r) * w021680 b (ξ, r) * w021680 (w770584 Z.eqn j) (ξ, r)

private theorem w227537 (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) (ξ : v506607 n) (r : ℂ) :
    w021680 (w770584 P j) (ξ, r) = w622273 (w809976 P ξ) P.natDegree j r := by
  simp only [w021680, w770584, w622273, w809976, Polynomial.eval₂_finsetSum, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private theorem w303960 (Z : v748001 n) (ξ : v506607 n) :
    (w809976 Z.eqn ξ).natDegree = Z.eqn.natDegree :=
  Z.monic.natDegree_map _

private theorem w090239 (Z : v748001 n) (ξ : v506607 n) : w809976 Z.eqn ξ ≠ 0 :=
  (Z.monic.map _).ne_zero

private theorem w130218 (Z : v748001 n) {ξ : v506607 n} {r : ℂ} (hξ : MvPolynomial.eval ξ Z.w739387 ≠ 0)
    (hr : r ∈ (w809976 Z.eqn ξ).roots.toFinset) : (ξ, r) ∈ Z.w715738 := by
  refine ⟨?_, hξ⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (w090239 Z ξ), Polynomial.IsRoot.def] at hr
  simpa [w021680, w809976, Polynomial.eval_map] using hr

private theorem w969051 (Z : v748001 n) {p : v506607 n × ℂ} (hp : p ∈ Z.w715738) :
    p.2 ∈ (w809976 Z.eqn p.1).roots.toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (w090239 Z p.1), Polynomial.IsRoot.def]
  simpa [w021680, w809976, Polynomial.eval_map] using hp.1

private theorem w116579 (Z : v748001 n) (a b : Polynomial (MvPolynomial (Fin n) ℂ))
    (hab : a * Z.eqn + b * Z.eqn.derivative = Polynomial.C Z.w739387) (h : v506607 n × ℂ → ℂ) (p : v506607 n × ℂ)
    (hp : p ∈ Z.w715738) : ∑ j ∈ Finset.range Z.eqn.natDegree, w969759 Z b h j p.1 * p.2 ^ j =
      MvPolynomial.eval p.1 Z.w739387 * h p := by
  have w432456 : (w809976 Z.eqn p.1).IsRoot p.2 := by
    have := w969051 Z hp
    rwa [Multiset.mem_toFinset, Polynomial.mem_roots (w090239 Z p.1)] at this
  have hb : w021680 b p * (w809976 Z.eqn p.1).derivative.eval p.2 = MvPolynomial.eval p.1 Z.w739387 := by
    have := congrArg (fun q => (q.map (MvPolynomial.eval p.1)).eval p.2) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C, ← Polynomial.derivative_map] at this
    have h0 : (Z.eqn.map (MvPolynomial.eval p.1)).eval p.2 = 0 := w432456
    rw [h0, mul_zero, zero_add] at this
    simpa [w021680, w809976, Polynomial.eval_map] using this
  have key := w848569 (w303960 Z p.1).le (w090239 Z p.1)
    (fun r => h (p.1, r) * w021680 b (p.1, r)) w432456
  simp only [w969759, w227537]
  rw [key, mul_assoc, Prod.mk.eta, hb, mul_comm]


private theorem w584610 (ξ : v506607 n) : 0 ≤ w142498 ξ :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem w066528 (ξ : v506607 n) : w142498 ξ ≤ n * (1 + ‖ξ‖) ^ 2 := by
  have h1 : w142498 ξ ≤ n * ‖ξ‖ ^ 2 := by
    unfold w142498
    calc ∑ i, ‖ξ i‖ ^ 2 ≤ ∑ _i : Fin n, ‖ξ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ξ i) 2
      _ = n * ‖ξ‖ ^ 2 := by simp
  have h2 : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  calc w142498 ξ ≤ n * ‖ξ‖ ^ 2 := h1
    _ ≤ n * (1 + ‖ξ‖) ^ 2 := by gcongr

private theorem w318619 (hS : w823593) (Z : v748001 n) : ∃ a₀ : ℕ, ∀ p ∈ Z.w715738,
    ‖p.2‖ ≤ (2 + w142498 p.1) ^ a₀ ∧ ∃ t, Z.w166675 (ball p.1 (Z.w938749 a₀ p.1)) t ∧ t p.1 = p.2 := by
  obtain ⟨-, -, w000881⟩ := hS n 0 0 Z Fin.elim0
  obtain ⟨a₀, ha₀⟩ := w000881.exists
  refine ⟨a₀, fun p hp => ⟨(ha₀ p hp).2.1, ?_⟩⟩
  obtain ⟨t, ht, ht₀, -⟩ := (ha₀ p hp).2.2
  exact ⟨t, ht, ht₀⟩

private theorem w377027 (M : Polynomial (MvPolynomial (Fin n) ℂ)) (a₀ : ℕ) : ∃ (K : ℝ) (k : ℕ), 0 ≤ K ∧
    ∀ (ξ : v506607 n) (r : ℂ), ‖r‖ ≤ (2 + w142498 ξ) ^ a₀ → ‖w021680 M (ξ, r)‖ ≤ K * (1 + ‖ξ‖) ^ k := by
  obtain ⟨C, k, hC⟩ := w324537 M
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0 0)
  refine ⟨C * (2 * (n + 2) ^ a₀) ^ k, k + 2 * a₀ * k, by positivity, fun ξ r hr => ?_⟩
  have hu : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have h2 : 2 + w142498 ξ ≤ (n + 2) * (1 + ‖ξ‖) ^ 2 := by
    have := w066528 ξ
    nlinarith [one_le_pow₀ (n := 2) hu]
  have h3 : (2 + w142498 ξ) ^ a₀ ≤ ((n + 2) * (1 + ‖ξ‖) ^ 2) ^ a₀ :=
    pow_le_pow_left₀ (by linarith [w584610 ξ]) h2 a₀
  have h4 : 1 ≤ ((n + 2 : ℝ) * (1 + ‖ξ‖) ^ 2) ^ a₀ :=
    one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 2) hu])
  have h5 : 1 + ‖r‖ ≤ 2 * (n + 2) ^ a₀ * (1 + ‖ξ‖) ^ (2 * a₀) := by
    rw [mul_pow, ← pow_mul] at h3 h4
    linarith
  calc ‖w021680 M (ξ, r)‖ ≤ C * (1 + ‖ξ‖) ^ k * (1 + ‖r‖) ^ k := hC ξ r
    _ ≤ C * (1 + ‖ξ‖) ^ k * (2 * (n + 2) ^ a₀ * (1 + ‖ξ‖) ^ (2 * a₀)) ^ k := by gcongr
    _ = C * (2 * (n + 2) ^ a₀) ^ k * (1 + ‖ξ‖) ^ (k + 2 * a₀ * k) := by
      rw [mul_pow, ← pow_mul, pow_add]; ring

private theorem w622951 (hS : w823593) (Z : v748001 n) (b : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : v506607 n × ℂ → ℂ) (hg : ∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.w715738, ‖h p‖ ≤ B * (1 + w142498 p.1) ^ a) (j : ℕ) :
    ∃ (K : ℝ) (k : ℕ), ∀ ξ, MvPolynomial.eval ξ Z.w739387 ≠ 0 → ‖w969759 Z b h j ξ‖ ≤ K * (1 + ‖ξ‖) ^ k := by
  obtain ⟨B, a, hB⟩ := hg
  obtain ⟨a₀, ha₀⟩ := w318619 hS Z
  obtain ⟨w702044, w091031, w443169, w594884⟩ := w377027 b a₀
  obtain ⟨w432737, w433707, w205876, w841292⟩ := w377027 (w770584 Z.eqn j) a₀
  set L : ℝ := |B| * (n + 1) ^ a * w702044 * w432737
  refine ⟨Z.eqn.natDegree * L, 2 * a + w091031 + w433707, fun ξ hξ => ?_⟩
  have hu : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have w220495 : ∀ r ∈ (w809976 Z.eqn ξ).roots.toFinset,
      ‖h (ξ, r) * w021680 b (ξ, r) * w021680 (w770584 Z.eqn j) (ξ, r)‖ ≤ L * (1 + ‖ξ‖) ^ (2 * a + w091031 + w433707) := by
    intro r hr
    have hp := w130218 Z hξ hr
    have hr₀ : ‖r‖ ≤ (2 + w142498 ξ) ^ a₀ := (ha₀ _ hp).1
    have hh : ‖h (ξ, r)‖ ≤ |B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a) := by
      have h1 : 1 + w142498 ξ ≤ (n + 1) * (1 + ‖ξ‖) ^ 2 := by
        have := w066528 ξ
        nlinarith [one_le_pow₀ (n := 2) hu]
      calc ‖h (ξ, r)‖ ≤ B * (1 + w142498 ξ) ^ a := hB _ hp
        _ ≤ |B| * (1 + w142498 ξ) ^ a := by
          gcongr
          · exact pow_nonneg (by linarith [w584610 ξ]) a
          · exact le_abs_self B
        _ ≤ |B| * ((n + 1) * (1 + ‖ξ‖) ^ 2) ^ a := by
          gcongr
          linarith [w584610 ξ]
        _ = |B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a) := by rw [mul_pow, ← pow_mul]; ring
    rw [norm_mul, norm_mul]
    calc ‖h (ξ, r)‖ * ‖w021680 b (ξ, r)‖ * ‖w021680 (w770584 Z.eqn j) (ξ, r)‖
        ≤ (|B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a)) * (w702044 * (1 + ‖ξ‖) ^ w091031) * (w432737 * (1 + ‖ξ‖) ^ w433707) := by
          gcongr
          · exact w594884 ξ r hr₀
          · exact w841292 ξ r hr₀
      _ = L * (1 + ‖ξ‖) ^ (2 * a + w091031 + w433707) := by simp only [L, pow_add]; ring
  have hcard : ((w809976 Z.eqn ξ).roots.toFinset.card : ℝ) ≤ Z.eqn.natDegree := by
    have := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (w809976 Z.eqn ξ))
    rw [w303960] at this
    exact_mod_cast this
  have hL : 0 ≤ L := by positivity
  calc ‖w969759 Z b h j ξ‖ ≤ ∑ r ∈ (w809976 Z.eqn ξ).roots.toFinset,
        ‖h (ξ, r) * w021680 b (ξ, r) * w021680 (w770584 Z.eqn j) (ξ, r)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ (w809976 Z.eqn ξ).roots.toFinset, L * (1 + ‖ξ‖) ^ (2 * a + w091031 + w433707) := Finset.sum_le_sum w220495
    _ = (w809976 Z.eqn ξ).roots.toFinset.card * (L * (1 + ‖ξ‖) ^ (2 * a + w091031 + w433707)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Z.eqn.natDegree * (L * (1 + ‖ξ‖) ^ (2 * a + w091031 + w433707)) := by gcongr
    _ = Z.eqn.natDegree * L * (1 + ‖ξ‖) ^ (2 * a + w091031 + w433707) := by ring

private theorem w061520 (Z : v748001 n) {ξ : v506607 n} (hξ : MvPolynomial.eval ξ Z.w739387 ≠ 0) :
    (w809976 Z.eqn ξ).Separable := by
  obtain ⟨a, b, hab⟩ := Z.w096180
  have w428092 := congrArg (Polynomial.map (MvPolynomial.eval ξ)) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map] at w428092
  unfold Polynomial.Separable IsCoprime
  refine ⟨Polynomial.C (MvPolynomial.eval ξ Z.w739387)⁻¹ * a.map (MvPolynomial.eval ξ),
    Polynomial.C (MvPolynomial.eval ξ Z.w739387)⁻¹ * b.map (MvPolynomial.eval ξ), ?_⟩
  calc Polynomial.C (MvPolynomial.eval ξ Z.w739387)⁻¹ * a.map (MvPolynomial.eval ξ) * w809976 Z.eqn ξ +
        Polynomial.C (MvPolynomial.eval ξ Z.w739387)⁻¹ * b.map (MvPolynomial.eval ξ) *
          Polynomial.derivative (w809976 Z.eqn ξ)
      = Polynomial.C (MvPolynomial.eval ξ Z.w739387)⁻¹ * (a.map (MvPolynomial.eval ξ) * w809976 Z.eqn ξ +
          b.map (MvPolynomial.eval ξ) * Polynomial.derivative (w809976 Z.eqn ξ)) := by ring
    _ = Polynomial.C (MvPolynomial.eval ξ Z.w739387)⁻¹ * Polynomial.C (MvPolynomial.eval ξ Z.w739387) := by
      rw [w809976, w428092]
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hξ, Polynomial.C_1]

private theorem w792269 (hS : w823593) (Z : v748001 n) (b : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : v506607 n × ℂ → ℂ) (hh : Z.w149247 h) (j : ℕ) (w545084 : v506607 n) (hξ : MvPolynomial.eval w545084 Z.w739387 ≠ 0) :
    DifferentiableAt ℂ (w969759 Z b h j) w545084 := by
  obtain ⟨a₀, ha₀⟩ := w318619 hS Z
  obtain ⟨R, hR⟩ : ∃ R, R = (w809976 Z.eqn w545084).roots.toFinset := ⟨_, rfl⟩
  obtain ⟨ρ, w782590⟩ : ∃ ρ, ρ = Z.w938749 a₀ w545084 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    have h1 : 0 < ‖MvPolynomial.eval w545084 Z.w739387‖ := norm_pos_iff.2 hξ
    have h2 : 0 < 2 + w142498 w545084 := by linarith [w584610 w545084]
    rw [w782590, v748001.w938749]
    positivity
  have hcard : R.card = Z.eqn.natDegree := by
    rw [hR, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (w061520 Z hξ)),
      IsAlgClosed.card_roots_eq_natDegree, w303960]
  have hex : ∀ r : R, ∃ t, Z.w166675 (ball w545084 ρ) t ∧ t w545084 = r := fun r => by
    obtain ⟨t, h1, h2⟩ := (ha₀ (w545084, r.1) (w130218 Z hξ (hR ▸ r.2))).2
    exact ⟨t, w782590 ▸ h1, h2⟩
  choose t ht ht₀ using hex
  have hcont : ∀ r, ContinuousAt (t r) w545084 := fun r =>
    ((ht r).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).continuousAt
  have w713276 : ∀ᶠ ξ in 𝓝 w545084, ∀ r r' : R, r ≠ r' → t r ξ ≠ t r' ξ := by
    refine Filter.eventually_all.2 fun r => Filter.eventually_all.2 fun r' => ?_
    by_cases w227885 : r = r'
    · exact Filter.Eventually.of_forall fun _ h' => absurd w227885 h'
    · have : t r w545084 ≠ t r' w545084 := by
        rw [ht₀, ht₀]; exact fun e => w227885 (Subtype.ext e)
      exact ((hcont r).sub (hcont r')).eventually_ne (sub_ne_zero.2 this) |>.mono
        fun _ h' _ e => h' (sub_eq_zero.2 e)
  have hball : ∀ᶠ ξ in 𝓝 w545084, ξ ∈ ball w545084 ρ := isOpen_ball.mem_nhds (mem_ball_self hρ)
  have heq : w969759 Z b h j =ᶠ[𝓝 w545084] fun ξ => ∑ r : R,
      h (ξ, t r ξ) * w021680 b (ξ, t r ξ) * w021680 (w770584 Z.eqn j) (ξ, t r ξ) := by
    filter_upwards [w713276, hball] with ξ w713555 w529691
    have hinj : Function.Injective fun r : R => t r ξ := fun r r' e => by
      by_contra w227885; exact w713555 r r' w227885 e
    have hsub : Finset.univ.image (fun r : R => t r ξ) ⊆ (w809976 Z.eqn ξ).roots.toFinset := by
      intro s hs
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hs
      have hp : (ξ, t r ξ) ∈ Z.w715738 := (ht r).2.2 ξ w529691
      show t r ξ ∈ (w809976 Z.eqn ξ).roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (w090239 Z ξ), Polynomial.IsRoot.def]
      simpa [w021680, w809976, Polynomial.eval_map] using hp.1
    have w181343 : Finset.univ.image (fun r : R => t r ξ) = (w809976 Z.eqn ξ).roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hcard]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (w303960 Z ξ).le)
    unfold w969759
    rw [← w181343, Finset.sum_image fun r _ r' _ e => hinj e]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  refine DifferentiableAt.fun_sum fun r _ => ?_
  have htd : DifferentiableAt ℂ (t r) w545084 := (ht r).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have w061861 : DifferentiableAt ℂ (fun ξ => h (ξ, t r ξ)) w545084 :=
    (hh _ _ (ht r)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  exact (w061861.mul (w896297 b htd)).mul (w896297 _ htd)

private theorem w022400 (f : v506607 n → ℂ) (D : MvPolynomial (Fin n) ℂ)
    (hd : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → DifferentiableAt ℂ f ξ) (K : ℝ) (k : ℕ)
    (hK : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    Differentiable ℂ fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ := by
  intro w545084
  have hu := w247572 D
  by_cases h₀ : MvPolynomial.eval w545084 D = 0
  · have hball : ∀ᶠ ξ in 𝓝 w545084, ‖MvPolynomial.eval ξ D * f ξ‖ ≤
        (|K| * (2 + ‖w545084‖) ^ k) * ‖MvPolynomial.eval ξ D‖ := by
      filter_upwards [Metric.ball_mem_nhds w545084 one_pos] with ξ hξ
      by_cases w315680 : MvPolynomial.eval ξ D = 0
      · simp [w315680]
      · rw [norm_mul, mul_comm]
        gcongr
        have hle : ‖ξ‖ ≤ ‖w545084‖ + 1 := by
          have := norm_le_norm_add_norm_sub' ξ w545084
          rw [mem_ball, dist_eq_norm] at hξ
          linarith
        calc ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k := hK ξ w315680
          _ ≤ |K| * (1 + ‖ξ‖) ^ k := by gcongr; exact le_abs_self K
          _ ≤ |K| * (2 + ‖w545084‖) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) (abs_nonneg K)
    have w465270 : (fun ξ => MvPolynomial.eval ξ D * f ξ) =O[𝓝 w545084] fun ξ => MvPolynomial.eval ξ D :=
      Asymptotics.IsBigO.of_bound _ hball
    have ht : Tendsto (fun ξ => MvPolynomial.eval ξ D) (𝓝 w545084) (𝓝 0) := by
      simpa [h₀] using (hu w545084).continuousAt.tendsto
    have ho₁ : (fun ξ => MvPolynomial.eval ξ D) =o[𝓝 w545084] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 ht
    have w267754 : (fun ξ => MvPolynomial.eval ξ D) =O[𝓝 w545084] fun ξ => ‖ξ - w545084‖ := by
      simpa [h₀] using (hu w545084).hasFDerivAt.isBigO_sub.norm_right
    have w137697 : (fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ) =o[𝓝 w545084] fun ξ => ‖ξ - w545084‖ * 1 :=
      (w267754.mul_isLittleO (w465270.trans_isLittleO ho₁)).congr_left fun ξ => by ring
    have hfd : HasFDerivAt (fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ) (0 : v506607 n →L[ℂ] ℂ) w545084 := by
      rw [hasFDerivAt_iff_isLittleO]
      simp only [h₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
        zero_apply]
      have h₂ : (fun ξ : v506607 n => ‖ξ - w545084‖ * 1) =O[𝓝 w545084] fun ξ => ξ - w545084 := by
        simpa using (Asymptotics.isBigO_refl (fun ξ : v506607 n => ξ - w545084) (𝓝 w545084)).norm_left
      simpa using w137697.trans_isBigO h₂
    exact hfd.differentiableAt
  · exact ((hu w545084).pow 2).mul (hd w545084 h₀)

private theorem w626766 (f : v506607 n → ℂ) (D : MvPolynomial (Fin n) ℂ) (K : ℝ) (k : ℕ)
    (hK : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    ∃ (K' : ℝ) (k' : ℕ), ∀ ξ, ‖MvPolynomial.eval ξ D ^ 2 * f ξ‖ ≤ K' * (1 + ‖ξ‖) ^ k' := by
  obtain ⟨C, m, hC⟩ := w644810 D
  refine ⟨C ^ 2 * |K|, 2 * m + k, fun ξ => ?_⟩
  have h1 : 0 ≤ 1 + ‖ξ‖ := by positivity
  by_cases hξ : MvPolynomial.eval ξ D = 0
  · simp only [hξ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, norm_zero]
    positivity
  · rw [norm_mul, norm_pow]
    have hf : ‖f ξ‖ ≤ |K| * (1 + ‖ξ‖) ^ k := (hK ξ hξ).trans (by gcongr; exact le_abs_self K)
    have hD : ‖MvPolynomial.eval ξ D‖ ^ 2 ≤ (C * (1 + ‖ξ‖) ^ m) ^ 2 := by
      gcongr
      exact hC ξ
    calc ‖MvPolynomial.eval ξ D‖ ^ 2 * ‖f ξ‖ ≤ (C * (1 + ‖ξ‖) ^ m) ^ 2 * (|K| * (1 + ‖ξ‖) ^ k) := by
          gcongr
      _ = C ^ 2 * |K| * (1 + ‖ξ‖) ^ (2 * m + k) := by ring

theorem w939862 : w829726 := by
  intro _ hS n Z
  obtain ⟨a, b, hab⟩ := Z.w096180
  refine ⟨3, fun h hh hg => ?_⟩
  have key : ∀ j, ∃ M : MvPolynomial (Fin n) ℂ, ∀ ξ,
      MvPolynomial.eval ξ M = MvPolynomial.eval ξ Z.w739387 ^ 2 * w969759 Z b h j ξ := by
    intro j
    obtain ⟨K, k, hK⟩ := w622951 hS Z b h hg j
    obtain ⟨K', k', hK'⟩ := w626766 _ Z.w739387 K k hK
    exact w060870 _
      (w022400 _ Z.w739387 (w792269 hS Z b h hh j) K k hK) K' k' hK'
  choose M hM using key
  refine ⟨∑ j ∈ Finset.range Z.eqn.natDegree, Polynomial.C (M j) * Polynomial.X ^ j, ?_, ?_⟩
  · have hd := Z.degree_pos
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := Z.eqn.natDegree - 1) ?_) (by omega)
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by simp at hj; omega)
  · intro p hp
    have := w116579 Z a b hab h p hp
    simp only [w021680, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, hM]
    calc ∑ j ∈ Finset.range Z.eqn.natDegree, MvPolynomial.eval p.1 Z.w739387 ^ 2 * w969759 Z b h j p.1 * p.2 ^ j
        = MvPolynomial.eval p.1 Z.w739387 ^ 2 *
            ∑ j ∈ Finset.range Z.eqn.natDegree, w969759 Z b h j p.1 * p.2 ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [this]; ring

end w439130.w772194
