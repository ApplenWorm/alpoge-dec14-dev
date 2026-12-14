import P.M70313
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w371954 : w165055 := by
  intro hF hO hL hG hC hS hE hB' L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hc hs
  have := hx.closed
  obtain ⟨-, -, w279730, -, -⟩ := hF L Ω K t x ht hx B hB
  rcases Nat.eq_zero_or_pos (finrank K W) with h | h
  · have : (⊤ : Submodule K W) = ⊥ := Submodule.finrank_eq_zero.1 (by rwa [finrank_top])
    simp [h, this, hc.bot.1]
  by_contra hn
  generalize hρ : finrank K W = ρ at h hs hn
  have w873201 : (0 : ℝ) < ρ := by exact_mod_cast h
  have w288486 : (ρ : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  set H := v510590 K ({1, x} : Finset K)
  have HH : 0 ≤ B H H := w613959 hB (w556082 x) (w583926 (w556082 x))
  have w024994 : 0 < ch ⊤ - B (c ⊤) (c ⊤) / ρ := by
    rw [sub_pos, div_lt_iff₀' w873201]
    exact not_le.1 hn
  obtain ⟨R, hR⟩ := hE L Ω K t x ht hx W G
  obtain ⟨T, hT⟩ := exists_rat_gt (max 0 (B H H - (B H D + B H (c ⊤) / ρ) + B H R))
  rw [max_lt_iff] at hT
  have w744651 := hT.1
  obtain ⟨δ, δ0, hδ⟩ := exists_rat_btwn (lt_min zero_lt_one (div_pos w024994 (by positivity : 0 < 2 * ρ * (ρ + 1) * (T : ℝ))))
  rw [lt_min_iff, lt_div_iff₀ (by positivity)] at hδ
  obtain ⟨e, he⟩ := hG K W (fun A w => w ∉ A ∧ B (v892529 K t) (c ⊤) / ρ < B (v892529 K t) (c (A ⊔ K ∙ w) - c A) + δ)
    (fun A hA => by
      obtain ⟨w, hw, h1⟩ := (hS L Ω K t x ht hx B hB W G D c ch hc).2 A hA (δ / 2) (by positivity)
      have h2 := hs A
      have h3 : (finrank K A : ℝ) < ρ := by exact_mod_cast hρ ▸ Submodule.finrank_lt hA
      rw [v857391, finrank_top, hρ, map_sub] at h1
      refine ⟨w, hw, hw, lt_of_le_of_lt ((div_le_iff₀ w873201).2 (le_of_mul_le_mul_left ?_ (sub_pos.2 h3)))
        (add_lt_add_right (half_lt_self δ0) _)⟩
      nlinarith [mul_le_mul_of_nonneg_left h1 w873201.le]) ρ hρ
  obtain ⟨⟨o, ho⟩, -⟩ := hO ρ
  choose M hM using fun i => (hL L Ω K t x ht hx W G _ (e i)).1 hc.span (he i).1
  have hch : v887503 L Ω o G e M := fun i => by simpa only [ho] using hM i
  obtain ⟨l1, w079641⟩ := hC L Ω K t x ht hx B hB W G D c ch hc ρ o e M ho hch
  set Q := ∑ i, (M i - D) with hQ
  have ev : ∀ N N', B N (N' - (D + (ρ : ℚ)⁻¹ • Q)) = B N (N' - D) - B N Q / ρ := fun N N' => by
    simp only [map_sub, map_add, map_smul, Rat.smul_def]
    push_cast
    ring
  obtain ⟨m, m0, φ, w425015, hφ⟩ := hB' L Ω K t x ht hx B hB W _ o G e M hch (D + (ρ : ℚ)⁻¹ • Q) δ T
    (by simp [smul_smul, w288486, hQ, ← Nat.cast_smul_eq_nsmul ℚ]) (fun i => by
      have := (he i).2
      rw [(hc.step _ _ _ (hM i)).1.right hB, l1.right hB] at this
      rw [ev]
      linarith) (by exact_mod_cast δ0.le) (by exact_mod_cast w744651.le) (by
      have : ∀ i, B (M i - (D + (ρ : ℚ)⁻¹ • Q)) (M i - (D + (ρ : ℚ)⁻¹ • Q)) =
          B (M i - D) (M i - D) - 2 / ρ * B Q (M i - D) + B Q Q / ρ ^ 2 := fun i => by
        rw [ev, hB.symm _ (M i - D), hB.symm _ Q, ev, ev, hB.symm _ Q]
        ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← map_sum, ← hQ, ← w079641, ← l1.both hB l1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine lt_of_eq_of_lt (by ring) (hδ.2.trans_eq ?_)
      field_simp
      ring)
  have := w613959 hB (w556082 x) (hR _ e m _ φ w425015 hφ)
  rw [← smul_add, map_smul, Rat.smul_def, mul_nonneg_iff_of_pos_left (by exact_mod_cast m0), map_add, ev, map_sub,
    map_sub, map_smul, map_smul, hB.symm _ (v892529 K t), w279730, ← l1.right hB, Rat.smul_def, Rat.smul_def] at this
  nlinarith [hT.2, mul_le_mul_of_nonneg_right hδ.1.le HH]

end w439130.w893729.w657597
