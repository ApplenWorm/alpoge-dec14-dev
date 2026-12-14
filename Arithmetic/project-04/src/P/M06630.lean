module
public import P.M28577
public import P.M38879
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w329409
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328
open w439130.w056610 w439130.w056610.w659653

namespace w798481

variable {G L G' : ℕ → ℕ}

theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F} (ht : w536890 e t) :
    w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, w586498 h hb, hz⟩

theorem v986156 (hG : Lift G G') (g : ℕ) : g ≤ G g := (hG.1.v269580 g).le

theorem w171183 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (g : ℕ) : L (G g) ≤ G' g :=
  hG.le (i := 2) ((hL _).trans le_rfl) (by norm_num)

theorem w821128 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (g d : ℕ) : L (G g + d) ≤ G' (g + d) := by
  have h₁ : G g ≤ G^[1] (g + d) := hG.1.1 (Nat.le_add_right g d)
  have h₂ : d ≤ G^[1] (g + d) := (Nat.le_add_left d g).trans (hG.1.w016201 1 _)
  exact hG.le (i := 3) ((hL _).trans (hG.1.v073861 (hG.1.v707039 h₁ h₂))) (by norm_num)

theorem w337037 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.w372658 y := by
  unfold Pair.w372658
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem w564298 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem w940624 (k : ℕ) {g g' : ℕ} (h : g ≤ g') {x : ℝ} (hx : 0 ≤ x) :
    ((k : ℝ) + 1 / (g' + 1)) * x ≤ (k + 1 / (g + 1)) * x := by
  have : (1 : ℝ) / (g' + 1) ≤ 1 / (g + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  exact mul_le_mul_of_nonneg_right (by linarith) hx

theorem w981818 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : w684600 G) (hV : w386600 L) :
    w196772 G' := by
  intro g P T m k N f p q hfb w463900 hp hq F _ _ y hy
  have hg := v986156 hG g
  rcases hV (G g) P T m k N f p q (w795045 hg hfb) (hF g P T m k N f hfb.1 w463900)
    (fun i => w586498 hg (hp i)) hq F y hy with hE | hI
  · exact Or.inl (w211533 (w171183 hG hL g) hE)
  · refine Or.inr (hI.trans ?_)
    have hc := w940624 k hg (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg (finrank ℚ F)))
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast w821128 hG hL g _
    have hΛ := w564298 F
    have hm := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    simp only at hm ⊢
    linarith

theorem w299636 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : w684600 G) (hV : w622430 L) :
    w891731 G' := by
  intro g P T m k N f p q hfb w463900 hp hq F _ _ y hy
  have hg := v986156 hG g
  rcases hV (G g) P T m k N f p q (w795045 hg hfb) (hF g P T m k N f hfb.1 w463900)
    (fun i => w586498 hg (hp i)) hq F y hy with hE | hI
  · exact Or.inl (w211533 (w821128 hG hL g _) hE)
  · refine Or.inr (hI.trans ?_)
    have hc := w940624 k hg (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg (finrank ℚ F)))
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast w821128 hG hL g _
    simp only at hI ⊢
    linarith

theorem w426454 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : w684600 G) (hV : w910345 L) :
    w771771 G' := by
  intro g P T m f hfb w463900 hind F _ _ y hy
  have hg := v986156 hG g
  rcases hV (G g) P T m f (w795045 hg hfb) (hF g P T m 0 _ f hfb.1 w463900) hind F y hy with hE | hI
  · exact Or.inl (w211533 (w171183 hG hL g) hE)
  · refine Or.inr (hI.trans ?_)
    have hA : (L (G g) : ℝ) ≤ G' g := by exact_mod_cast w171183 hG hL g
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast w821128 hG hL g _
    have hΛ := w564298 F
    have ht := mul_le_mul_of_nonneg_right hA (w337037 P y)
    have hm := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    simp only at hm ⊢
    linarith

theorem w300009 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : w684600 G) (hV : w625251 L) :
    w278115 G' := by
  intro g P T m f hfb w463900 hind F _ _ y hy
  have hg := v986156 hG g
  rcases hV (G g) P T m f (w795045 hg hfb) (hF g P T m 0 _ f hfb.1 w463900) hind F y hy with hE | hI
  · exact Or.inl (w211533 (w821128 hG hL g _) hE)
  · refine Or.inr (hI.trans ?_)
    have hA : (L (G g) : ℝ) ≤ G' g := by exact_mod_cast w171183 hG hL g
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast w821128 hG hL g _
    have hd : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := div_nonneg (w564298 F) (Nat.cast_nonneg _)
    have ht := mul_le_mul_of_nonneg_right hA (w337037 P y)
    have hm := mul_le_mul_of_nonneg_right hA hd
    simp only at hI ⊢
    linarith

end w798481

theorem w628048 : w434137 := fun _ _ _ hG hL hF =>
  ⟨w798481.w981818 hG hL hF, w798481.w299636 hG hL hF, w798481.w426454 hG hL hF,
    w798481.w300009 hG hL hF⟩

end w439130.w329409
