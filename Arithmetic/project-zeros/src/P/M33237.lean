module

public import P.M95052

@[expose] public section

noncomputable section
namespace w883580.v602443
open w357961 w357961.v746865 w903466

variable {A : v746865} (d : v622112 A)

theorem w444474 (k : ℕ) : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ this
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ k)
    nlinarith

theorem w628857 (a b : ℕ) : 0 ≤ Real.log (2 * ((a : ℝ) * b)) := by
  have h : (2 * ((a : ℝ) * b)) = ((2 * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem w886949 (H a b : ℕ) : 0 ≤ Real.log (2 * (H : ℝ) * ((a : ℝ) * b)) := by
  have h : (2 * (H : ℝ) * ((a : ℝ) * b)) = ((2 * H * a * b : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem w924390 {C : ℝ} (hC : 920 ≤ C) : d.w801447 C := by
  intro k E R p ν hR hc hp hν
  obtain ⟨𝔓, hd, w999793⟩ := w811495 E hc hp
  have hdisj : ∀ v, Disjoint (𝔓 v) ν.supp := fun v =>
    Finset.disjoint_left.mpr fun ℓ h1 h2 => hν ℓ h2 v ((w999793 v).1 ℓ h1)
  have hL : 0 ≤ Real.log (2 * (E.H : ℝ)) := w598265 E.H
  have w680391 : E.w492462 = k * R := w343390 E hR
  have w181890 : (E.w492462 : ℝ) = k * R := by exact_mod_cast w680391
  have hpe := w744163 d (le_refl 200) E p ν 𝔓 hc hp hd hdisj
  have hg := w326827 d E ν
  rw [Finset.sum_neg_distrib] at hg
  have hfc : w225675 (E.v892529 (v385319 p)).w219048 ≤ E.w492462 := w668174.w257955 (w668174.w093978 E hp)
  have w100591 : ∀ v, w225675 (E.z v).w219048 ≤ R := fun v => by
    have := w668174.w257955 (E.int v); rwa [hR v] at this
  have hnn : ∀ v, w225675 (E.z v).w219048 * w225675 (E.v892529 (v385319 p)).w219048 ≤ R * (k * R) := fun v => by
    rw [← w181890]; exact mul_le_mul (w100591 v) hfc dist_nonneg (Nat.cast_nonneg _)
  have w169087 : ∑ v, ∑ ℓ ∈ 𝔓 v, A.w087282 ℓ (E.u v p) (E.v892529 (v385319 p)) (E.z v) ≤
      ∑ v, A.w464261 (E.u v p) (E.v892529 (v385319 p)) (E.z v) +
        k * (k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := by
    have : ∀ v, ∑ ℓ ∈ 𝔓 v, A.w087282 ℓ (E.u v p) (E.v892529 (v385319 p)) (E.z v) ≤
        A.w464261 (E.u v p) (E.v892529 (v385319 p)) (E.z v) + k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R)) := by
      intro v
      have h1 := (w999793 v).2.2 (E.v892529 (v385319 p)) (E.z v)
      have h3 : 0 ≤ (k : ℝ) * (2 * Real.log (2 * (E.H : ℝ))) := by positivity
      have := mul_le_mul_of_nonneg_left (hnn v) h3
      linarith
    calc _ ≤ ∑ v, (A.w464261 (E.u v p) (E.v892529 (v385319 p)) (E.z v) +
          k * (2 * Real.log (2 * (E.H : ℝ))) * (R * (k * R))) := Finset.sum_le_sum fun v _ => this v
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm := w937378 hC k R E.H (fun h => by rw [← w680391] at h; exact w982506.w587268 E h)
  have w857782 := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (w628857 k R)
  have w944431 := mul_nonneg (sq_nonneg ((k : ℝ) * R)) (w886949 E.H k R)
  rw [w181890] at hpe hg
  refine ⟨?_, fun v => ?_, fun v₀ hv₀ hlt => ?_⟩
  · have mid := w889944 E hp hR (ht p) (ln := fun v => w945367 (𝔓 v) (E.u v p))
      (δ := fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (le_max_right _ _) (by positivity))
      (fun v => by
        have h1 := (w999793 v).2.1
        have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        linarith)
    beta_reduce at mid
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w181890] at mid
    linarith [hpe.1]
  · have hu := w668174.w746958 E hp v
    have h1 := v746865.w884901 hu (E.v892529 (v385319 p)) (E.z v)
    have h2 := w539078 E hc hp v
    have w143865 : 0 ≤ w225675 (E.z v).w219048 * w225675 (E.v892529 (v385319 p)).w219048 := mul_nonneg dist_nonneg dist_nonneg
    have h3 := mul_le_mul_of_nonneg_right h2 w143865
    have h5 := mul_le_mul_of_nonneg_left (hnn v) hL
    have w911673 : (k : ℝ) * (R ^ 2 * Real.log (2 * (E.H : ℝ))) ≤ (k : ℝ) ^ 3 * (R ^ 2 * Real.log (2 * (E.H : ℝ))) :=
      mul_le_mul_of_nonneg_right (w444474 k) (by positivity)
    have h7 := le_abs_self (A.w464261 (E.u v p) (E.v892529 (v385319 p)) (E.z v))
    have w828013 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * (E.H : ℝ)) := by positivity
    nlinarith
  · have hu0 : E.u v₀ p = p.1 := by simp [w494126.u, hv₀]
    have hp1 : p.1 ≠ 0 := hu0 ▸ w668174.w746958 E hp v₀
    have hp2 : p.2 ≠ 0 := by
      intro h; rw [h] at hlt; simp at hlt
    have w774704 : ht p = Real.log |(p.2 : ℝ)| := w668174.w965530 hlt
    have w328808 : Real.log |((p.2 / p.1 : ℚ) : ℝ)| = Real.log |(p.2 : ℝ)| - Real.log |(p.1 : ℝ)| := by
      push_cast
      rw [abs_div, Real.log_div (abs_ne_zero.mpr (by exact_mod_cast hp2)) (abs_ne_zero.mpr (by exact_mod_cast hp1))]
    have mid := w889944 E hp hR (ht  p)
      (ln := fun v => w945367 (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (δ := fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * (E.H : ℝ))))
      (fun v => add_nonneg (by split_ifs <;> simp) (by positivity))
      (fun v => by
        have h1 := (w999793 v).2.1
        by_cases w573381 : v = v₀
        · subst w573381
          simp only [ne_eq, eq_self_iff_true, not_true_eq_false, ite_true, ite_false]
          have w860464 : Real.log |(E.u v p : ℝ)| = Real.log |(p.1 : ℝ)| := by rw [hu0]
          linarith
        · have h2 := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
          simp only [ne_eq, w573381, not_false_eq_true, if_true, if_false]
          linarith)
    beta_reduce at mid
    have hsum : ∑ v, ((E.R v : ℝ) - (E.z v).v463997) *
        (w945367 (𝔓 v) (E.u v p) + if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0) =
        ∑ v, ((E.R v : ℝ) - (E.z v).v463997) * w945367 (𝔓 v) (E.u v p) +
          ((E.R v₀ : ℝ) - (E.z v₀).v463997) * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      simp [mul_add, Finset.sum_add_distrib, mul_ite]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      w181890] at mid
    have w745413 := hpe.2 v₀ hv₀ hlt
    have hb : d.w731718 (E.v892529 (v385319 p)) (E.z v₀) E.w492462 (E.R v₀) (p.2 / p.1) =
        d.w731718 (E.v892529 (v385319 p)) (E.z v₀) (k * R) R (p.2 / p.1) := by rw [w680391, hR v₀]
    rw [hb] at w745413
    rw [Finset.sum_filter]
    linarith

end w883580.v602443
