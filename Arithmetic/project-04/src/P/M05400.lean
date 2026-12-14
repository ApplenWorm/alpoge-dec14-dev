module
public import P.M91452
public import P.M54572

@[expose] public section

noncomputable section
namespace w439130.v875870
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328

open w439130.w056610.w637777 in
private theorem w841588 (hPL : w110534) {G G' : ℕ → ℕ} (hL : Lift G G') (hS : v074912.v602443 G)
    (hC : w242247 G) (hF : v879065.w363823 G) : w805800 G' := by
  intro g P T hP hD F _ _ z hz
  have hG := hL.1
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨hcard, hg1, w484462, h7, w865866, hfin⟩ := w293026.w418859 hL g (finrank ℚ F) hd
  obtain ⟨hfinite, w622310⟩ := w293026.w578783 hG hC hP
  let : Fintype (w293026.frames g P T) := hfinite.fintype
  have hgg : g ≤ G^[2] (g + finrank ℚ F) := by have := hG.v269580 (g + 1); omega
  have w382820 : Fintype.card (w293026.frames g P T) ≤ G^[2] (g + finrank ℚ F) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact w622310.trans hcard
  obtain ⟨𝒢, h𝒢, w137697⟩ := hF (G^[2] (g + finrank ℚ F)) P T (w293026.frames g P T) (fun β => β.1)
    (w864752 hgg hP) hD w382820
    (fun β i => w326829 hg1 (w293026.w170854 hS hP (β.2.1 i))) (fun β => β.2.2)
  have w319278 : w845992 (G' (g + finrank ℚ F)) (P.x ∘ T) z := hz
  rcases w137697 F z w484462 (fun f hf => w319278 f (w968506 w865866 (h𝒢.2 f hf))) with hE | hR
  · exact Or.inl (w211533 w865866 hE)
  · refine Or.inr fun ℓ hℓ h => ?_
    have w766554 : w845992 (G^[7] (g + 1)) (P.x ∘ T) z := fun f hf => w319278 f (w968506 h7 hf)
    have key := w293026.w223199 hPL hG hS hC hP hD z w766554 _ (fun a b => hR a b) ℓ hℓ h
    have hH := logHeight_nonneg (fun i => z.val (P.x i))
    have w157548 : 1 / ((G^[2] (g + finrank ℚ F) : ℕ) + 1 : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
    have hmul := mul_le_mul_of_nonneg_right w157548 hH
    change ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (fun i => z.val (P.x i)) + (Real.log |(discr F : ℝ)| + G' (g + finrank ℚ F))
    linarith

open w439130.w056610.w637777 in
private theorem w920408 (hPL : w110534) {G G' : ℕ → ℕ} (hL : Lift G G') (hS : v074912.v602443 G)
    (hC : w242247 G) (hF : w798481.w998252 G) : w854806 G' := by
  intro g P T hP hD F _ _ z hz
  have hG := hL.1
  obtain ⟨hcard, hg1, h7, w865866, hfin⟩ := w293026.w098487 hL g (finrank ℚ F)
  obtain ⟨hfinite, w622310⟩ := w293026.w578783 hG hC hP
  let : Fintype (w293026.frames g P T) := hfinite.fintype
  have hgg : g ≤ G^[2] (g + 1) := by have := hG.v269580 (g + 1); omega
  have w382820 : Fintype.card (w293026.frames g P T) ≤ G^[2] (g + 1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact w622310.trans hcard
  obtain ⟨𝒢, h𝒢, w137697⟩ := hF (G^[2] (g + 1)) P T (w293026.frames g P T) (fun β => β.1)
    (w864752 hgg hP) hD w382820
    (fun β i => w326829 hg1 (w293026.w170854 hS hP (β.2.1 i))) (fun β => β.2.2)
  have w319278 : w845992 (G' g) (P.x ∘ T) z := hz
  rcases w137697 F z (fun f hf => w319278 f (w968506 w865866 (h𝒢.2 f hf))) with hE | hR
  · exact Or.inl (w211533 w865866 hE)
  · refine Or.inr fun ℓ hℓ h => ?_
    have w766554 : w845992 (G^[7] (g + 1)) (P.x ∘ T) z := fun f hf => w319278 f (w968506 h7 hf)
    have key := w293026.w223199 hPL hG hS hC hP hD z w766554 _ (fun a b => hR a b) ℓ hℓ h
    have hH := logHeight_nonneg (fun i => z.val (P.x i))
    have w157548 : 1 / ((G^[2] (g + 1) : ℕ) + 1 : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
    have hmul := mul_le_mul_of_nonneg_right w157548 hH
    have w262360 := w441119 F
    have w463900 : 0 ≤ Real.log (g.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero g))
    have h1 := mul_le_mul_of_nonneg_right hfin (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h2 : 0 ≤ 2 * (finrank ℚ F : ℝ) * Real.log (g.factorial : ℝ) * Real.log |(discr F : ℝ)| := by positivity
    change ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (fun i => z.val (P.x i)) +
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
    nlinarith

theorem w956547 : w293026 := fun hPL _ _ hL hS hC =>
  ⟨w841588 hPL hL hS hC, w920408 hPL hL hS hC⟩

end w439130.v875870
