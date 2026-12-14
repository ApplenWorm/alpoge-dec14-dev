module
public import P.M62941

@[expose] public section

noncomputable section

namespace w387988.w206840

open Metric w439130.V.w618655

section Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem w068105 {e : E} (he : ‖e‖ = 1) (x : E)
    {ρ : ℝ} (hρ : 0 < ρ) {T : Set E} {N : ℕ} (hT : T.encard ≤ N) :
    ∃ y, ball y (ρ / (N + 1)) ⊆ ball x ρ \ T := by
  set r := ρ / (N + 1) with hr
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hr0 : 0 < r := by positivity
  let c : Fin (N + 1) → E := fun k => x + ((2 * (k : ℝ) - N) * r) • e
  have hcx (k : Fin (N + 1)) : dist (c k) x ≤ N * r := by
    have hk : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have w532320 : (0 : ℝ) ≤ k := by positivity
    simp only [c, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos hr0]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  have hsub (k : Fin (N + 1)) : ball (c k) r ⊆ ball x ρ := by
    intro z hz
    rw [mem_ball] at hz ⊢
    calc dist z x ≤ dist z (c k) + dist (c k) x := dist_triangle _ _ _
      _ < r + N * r := by linarith [hcx k]
      _ = ρ := by rw [hr]; field_simp; ring
  by_contra w713276
  push Not at w713276
  have w562577 (k : Fin (N + 1)) : ∃ z ∈ ball (c k) r, z ∈ T := by
    obtain ⟨z, hz, w650175⟩ := Set.not_subset.mp (w713276 (c k))
    refine ⟨z, hz, ?_⟩
    by_contra h
    exact w650175 ⟨hsub k hz, h⟩
  choose t htc htT using w562577
  have hinj : Function.Injective t := by
    intro k l w794563
    by_contra hne'
    have w171090 : (1 : ℝ) ≤ |(k : ℝ) - l| := by
      rcases lt_or_gt_of_ne hne' with h | h
      · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (by exact_mod_cast h : (k : ℝ) < l))]
        have : (k : ℕ) + 1 ≤ l := h
        have : (k : ℝ) + 1 ≤ l := by exact_mod_cast this
        linarith
      · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast h : (l : ℝ) < k))]
        have : (l : ℕ) + 1 ≤ k := h
        have : (l : ℝ) + 1 ≤ k := by exact_mod_cast this
        linarith
    have hd : dist (c k) (c l) = 2 * r * |(k : ℝ) - l| := by
      simp only [c, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he, mul_one,
        Real.norm_eq_abs]
      rw [show (2 * (k : ℝ) - N) * r - (2 * l - N) * r = 2 * r * (k - l) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * r)]
    have h1 := mem_ball.mp (htc k)
    have h2 := mem_ball.mp (htc l)
    have : dist (c k) (c l) < 2 * r := by
      calc dist (c k) (c l) ≤ dist (c k) (t k) + dist (t l) (c l) := by
            rw [w794563]; exact dist_triangle _ _ _
        _ < r + r := by rw [dist_comm] at h1; linarith
        _ = 2 * r := by ring
    rw [hd] at this
    nlinarith
  have hle : ((N + 1 : ℕ) : ℕ∞) ≤ N := by
    calc ((N + 1 : ℕ) : ℕ∞) = (Set.range t).encard := by
          rw [hinj.encard_range]; simp
      _ ≤ T.encard := Set.encard_le_encard (Set.range_subset_iff.mpr htT)
      _ ≤ N := hT
  exact absurd (by exact_mod_cast hle : N + 1 ≤ N) (by omega)

private theorem w761588 {φ : E → ℝ}
    (hφ : ∀ u v, |φ u - φ v| ≤ dist u v) {x e : E} (he : ‖e‖ = 1)
    (w063781 : ∀ s : ℝ, 0 ≤ s → φ (x + s • e) = φ x + s) (r : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ y, ball y (ρ / 4) ⊆ ball x ρ ∧ ∀ z ∈ ball y (ρ / 4), φ z ≠ r := by
  have hdist (s : ℝ) (hs : 0 ≤ s) : dist (x + s • e) x = s := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hs]
  have w660186 (s : ℝ) (hs : 0 ≤ s) (w054901 : s ≤ 3 * ρ / 4) : ball (x + s • e) (ρ / 4) ⊆ ball x ρ := by
    intro z hz
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z (x + s • e) x, hdist s hs]
  by_cases h : r ≤ φ x + ρ / 2
  · refine ⟨x + (3 * ρ / 4) • e, w660186 _ (by positivity) le_rfl, fun z hz => ?_⟩
    have h1 := (abs_le.mp (hφ z (x + (3 * ρ / 4) • e))).1
    rw [w063781 _ (by positivity)] at h1
    linarith [mem_ball.mp hz]
  · refine ⟨x + (ρ / 4) • e, w660186 _ (by positivity) (by linarith), fun z hz => ?_⟩
    have h1 := (abs_le.mp (hφ z (x + (ρ / 4) • e))).2
    rw [w063781 _ (by positivity)] at h1
    linarith [mem_ball.mp hz]

end Normed

private theorem w396234 {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : w330820 Γ) (x : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ y, ball y (ρ / 4) ⊆ ball x ρ ∧ ∀ z ∈ ball y (ρ / 4), z ∉ Γ := by
  rcases hΓ with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, -, rfl⟩
  · set v : EuclideanSpace ℝ (Fin 2) := !₂[a, b]
    have w573381 : v ≠ 0 := by
      intro h
      rcases hab with ha | hb
      · exact ha (by simpa [v] using congrArg (· 0) h)
      · exact hb (by simpa [v] using congrArg (· 1) h)
    set n : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
    have hn : ‖n‖ = 1 := norm_smul_inv_norm w573381
    have hφ (u w : EuclideanSpace ℝ (Fin 2)) : |inner ℝ n u - inner ℝ n w| ≤ dist u w := by
      rw [← inner_sub_right, dist_eq_norm]
      simpa [hn] using abs_real_inner_le_norm n (u - w)
    have w063781 (s : ℝ) (_ : 0 ≤ s) : inner ℝ n (x + s • n) = inner ℝ n x + s := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
      ring
    obtain ⟨y, hy, w713276⟩ := w761588 hφ hn w063781 (‖v‖⁻¹ * c) hρ
    refine ⟨y, hy, fun z hz w242274 => w713276 z hz ?_⟩
    have hz : a * z 0 + b * z 1 = c := w242274
    have w483633 : inner ℝ v z = a * z 0 + b * z 1 := by
      simp [v, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rw [real_inner_smul_left, w483633, hz]
  · obtain ⟨e, he, hxe⟩ : ∃ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 ∧ x - c = ‖x - c‖ • e := by
      by_cases hxc : x = c
      · obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) zero_le_one
        exact ⟨e, he, by simp [hxc]⟩
      · have w996984 : x - c ≠ 0 := sub_ne_zero.mpr hxc
        refine ⟨‖x - c‖⁻¹ • (x - c), norm_smul_inv_norm w996984, ?_⟩
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr w996984), one_smul]
    have w063781 (s : ℝ) (hs : 0 ≤ s) : dist (x + s • e) c = dist x c + s := by
      rw [dist_eq_norm, dist_eq_norm, show x + s • e - c = (‖x - c‖ + s) • e by
        rw [add_smul, ← hxe]; abel, norm_smul, he, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    obtain ⟨y, hy, w713276⟩ :=
      w761588 (fun u w => abs_dist_sub_le u w c) he w063781 r hρ
    exact ⟨y, hy, fun z hz w242274 => w713276 z hz (mem_sphere.mp w242274)⟩

theorem w084241 : w981022 := by
  intro G G' hL hC g S p hp x ρ hρ
  have hG : G g ≤ G' g := hL.le (i := 1) (by simp) (by norm_num)
  have w164070 : 19 ≤ G' g := hL.le ((hL.1.w397981 g).trans' (by norm_num)) (by norm_num)
  have w351495 {N : ℕ} (hN : N ≤ G' g) : ρ / (G' g + 1) ≤ ρ / (N + 1) := by
    gcongr
  obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) zero_le_one
  rcases hC g S p hp with ⟨Γ, hΓ, hT⟩ | hS
  · obtain ⟨y₀, hy₀, w059567⟩ := w396234 hΓ x hρ
    obtain ⟨y, hy⟩ := w068105 he y₀ (by positivity : 0 < ρ / 4)
      (N := 4) (by exact_mod_cast hT)
    refine ⟨y, fun z hz => ?_⟩
    have hr : ρ / (G' g + 1) ≤ ρ / 4 / ((4 : ℕ) + 1) := by
      calc ρ / (G' g + 1) ≤ ρ / ((19 : ℕ) + 1) := w351495 w164070
        _ = ρ / 4 / ((4 : ℕ) + 1) := by norm_num; ring
    obtain ⟨h1, h2⟩ := hy (ball_subset_ball hr hz)
    exact ⟨hy₀ h1, fun w055033 => h2 ⟨w055033, w059567 z h1⟩⟩
  · obtain ⟨y, hy⟩ := w068105 he x hρ hS
    exact ⟨y, (ball_subset_ball (w351495 hG)).trans hy⟩

end w387988.w206840
