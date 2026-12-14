import P.M62577

noncomputable section
namespace w439130.v262029.v819083.w623282
open MvPolynomial NumberField Module w439130.V w439130.V.w618655 w439130.V.v817492
open w439130.v274497 (w588642 v319926 w984033)
open w351061 (ht)
open Fintype (card)
open w439130.v262029.w988133.v645707.w842788 (w188650 w854861 w946986)

private theorem w083531 (F : Type) [Field F] [NumberField F] : 0 ≤ w439130.w906888.w697787 F := by
  unfold w439130.w906888.w697787 w439130.w906888.w836812
  have hd : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hn : (1 : ℝ) ≤ (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  linarith [Real.log_nonneg hn, div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))]

private theorem w552000 {F : Type} [Field F] [NumberField F] (u : F) : 0 ≤ ht u :=
  div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)

private theorem w652693 {ι F : Type} [Field F] [NumberField F] {e e' : ℕ} {R R' : ℝ} {t : ι → F}
    (he : e ≤ e') (hR : R ≤ R') (h : w739731 e R t) : w739731 e' R' t := by
  obtain ⟨P, hP, hd, hc, hz⟩ := h
  exact ⟨P, hP, hd.trans he, fun α => (hc α).trans hR, hz⟩

private theorem w186525 {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤ v319926 c := by
  unfold w439130.v274497.v319926
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => w552000 (c k)]

theorem v975481 : w710782 := by
  intro w184031 hSE w226031 w493937 _ hT w962639 w602375 a G G' w424931 w703184 w325820 w328628 w361248 F _ _ σ _ _ r 𝓛 c₀ g x V A ha hρ hsize w552858
  choose ρ hρ using hρ
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have w119855 : 1 ≤ v319926 c₀ := w186525 c₀
  have he₀ : 0 ≤ w439130.w906888.w697787 F := w083531 F
  have hgg : G g ≤ G' g := w854861 w424931 g
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have w340351 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  rcases w703184 F σ r 𝓛 c₀ g x V A ρ ha' hρ hsize w552858 with hrel | ⟨γ, _, 𝒮, c, ϑ, w712974, hc, w107972, hreg, w721131,
    hq, w786872, hlast⟩
  · refine Or.inr (Or.inl (w652693 hgg ?_ hrel))
    exact (w493937 a G G' w424931 g (card σ) r 𝓛.s (v319926 c₀) _ 0 hs ha w119855 he₀ le_rfl
      (mul_nonneg w340351 (mul_nonneg w340351 (by linarith)))).2.2
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  have h1 : G g ≤ G (G g) := by have := w188650 w424931.1 (G g); omega
  obtain ⟨ι, κ, _, _, Y, hι, w099323, hY⟩ := w328628 γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl
    (w946986 𝒮 ρ h1 w712974)
  rcases hSE hT a G G' w424931 w325820 w361248 F γ σ ι κ 𝓛.s r g 𝓛.e 𝒮 ρ c ϑ x Y ha' w712974 w107972 hreg w721131 hι w099323
      (fun S _ _ c z q t₀ w741417 hw => (hY S c).1 z q t₀ w741417 hw) with w647923 | w050337
  · exact Or.inl w647923
  obtain ⟨E, _, _, _, w393202, z, q, t₀, w741417, hw, w795580, hcard, w162114, hzy, w566506⟩ :=
    w226031 w962639 F γ σ ι κ 𝓛.s r (G (G g)) (G (G (G g))) 𝒮 ρ c Y hι w099323 (fun S _ _ c y hy => (hY S c).2 y hy) w050337
  set S : ℝ := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => w552000 (c j)
  have w886785 : S ≤ G g * (G g * v319926 c₀) := by
    calc S ≤ ∑ _j : γ, (G g * v319926 c₀) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * v319926 c₀) := by simp
      _ ≤ G g * (G g * v319926 c₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast w712974.1) (mul_nonneg w340351 (by linarith))
  obtain ⟨w750632, w491091, w481434⟩ := w493937 a G G' w424931 g (card σ) r 𝓛.s (v319926 c₀) _ S hs ha w119855 he₀ hS0 w886785
  have w944894 : 1 ≤ v734797.w429958 (G (G (G g))) (G (G (G g))) := by
    unfold v734797.w429958
    exact Nat.one_le_pow _ _ (by omega)
  have hh : (1 : ℝ) ≤ (v734797.w429958 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) := by
    have : (1 : ℝ) ≤ (v734797.w429958 (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast w944894)
    nlinarith
  obtain ⟨z', w094776, w882262, w095383⟩ := w602375 F γ σ E 𝓛.s r (G (G g)) (w067994 G g (card σ) r 𝓛.s) 𝒮 ρ c _ w393202
    z q t₀ w741417 hw (w795580.trans (by unfold w067994; omega)) (hcard.trans (by unfold w067994; omega))
    (by unfold w067994; omega) hh w162114 hzy w566506
  have w833291 : 0 ≤ w057446 G g (card σ) r 𝓛.s S (w439130.w906888.w697787 F) := by
    unfold w057446
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (by linarith)) he₀)
  rcases hlast E z' t₀ w741417 (w057446 G g (card σ) r 𝓛.s S (w439130.w906888.w697787 F)) w094776 hw.2.1
      w882262 with hrel | w477261
  · exact Or.inr (Or.inl (w652693 hgg w491091 hrel))
  refine Or.inr (Or.inr ?_)
  exact w184031 a G G' w424931 F γ σ r g 𝓛 c₀ x V A ha w552858 ρ hρ 𝒮 c t ϑ _ _ rfl w712974 w833291 w750632
    (fun k => (hc k).trans w481434) hreg w721131 hq w786872 z' w094776 w477261 (w095383 t ϑ hreg)

end w439130.v262029.v819083.w623282
