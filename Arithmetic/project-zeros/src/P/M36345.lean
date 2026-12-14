module

public import P.M09698
public import P.M38689
public import P.M42746
public import P.M83804

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w222558 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, w223642 * sc.T ^ c ≤ Q' i) →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      w518834 ((g.β * sc.T) ^ c) Q' →
    ∀ J' : ∀ α : w536022 κ m, w.w514595 sc (Q' α.2) (w437361 g i₀ kl w202795 α),
    ∀ (ξ : w889322 w (w231710 (κ := κ) Q')) (y : w889322 w (w799124 𝓔 N)) (δ : ℝ), Le (w345773 1) ξ y δ →
    ∀ (X : w131897 → w799124 𝓔 N) (B : w131897 → w231710 (κ := κ) Q'), w369767 X → w369767 B →
      w530770 (ξ.Y B) ((w889322.v361912 fun α => (J' α).tow223076.tow889322).Y B) - δ * Θ ^ C -
               w648824.v670591 sc 5 * (1 + v477383.w117493 ξ + v477383.w117493 y) ≤
        w530770 (y.Y X) ((w518276 𝓔 fun α => (J α).tow223076.tow889322).Y X) := by
  classical
  obtain ⟨C₁, c₁, hBs⟩ := w482768.w691204 hH
  obtain ⟨C₂, c₂, w588167⟩ := w482768.w210588 hH
  refine ⟨max (max C₁ C₂) 4, max c₁ c₂, ?_⟩
  intro w sc g w556666 ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w594416 Q _ hQ w869645 J Q' _ hQ' w895695 w755771 J'
    ξ y δ w649543 X B w815779 w955620
  have hC₁ : C₁ ≤ max (max C₁ C₂) 4 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : C₂ ≤ max (max C₁ C₂) 4 := le_trans (le_max_right _ _) (le_max_left _ _)
  have w726338 : 4 ≤ max (max C₁ C₂) 4 := le_max_right _ _
  have w064636 := hBs _ _ hC₁ (le_max_left c₁ c₂) w sc g w556666 ε Θ r κ m N ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w594416
    Q' hQ' w895695 J'
  have hMod := w588167 _ _ hC₂ (le_max_right c₁ c₂) w sc g w556666 ε Θ r κ m N ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w594416
    Q hQ w869645 J Q' hQ' w895695 J'
  have w017283 := w556666.w350050.1
  set G' : w889322 w (w231710 (κ := κ) Q') := w889322.v361912 fun α => (J' α).tow223076.tow889322 with hG'
  set W' := w518276 (N := N) 𝓔 fun α => (J' α).tow223076.tow889322 with hW'
  set W := w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322 with hW
  obtain ⟨B₀, w861448, w840933⟩ := w080701.w264918 (w231710 (κ := κ) Q') w815779.1
  have w103848 : w369767 (v908891 B₀ X) := w250976.2 ⟨w861448, w815779, w840933⟩
  set w809348 : w131897 → w231710 (κ := κ) Q' := fun o => w345773 1 (B₀ o) (X o) with hBt
  have w078685 : w369767 (v908891 w809348 X) := by
    let e : w231710 (κ := κ) Q' × w799124 𝓔 N ≃ w231710 (κ := κ) Q' × w799124 𝓔 N :=
      { toFun := fun p => (w345773 1 p.1 p.2, p.2)
        invFun := fun p => (w345773 (-1) p.1 p.2, p.2)
        left_inv := fun p => by ext α <;> simp [w345773]
        right_inv := fun p => by ext α <;> simp [w345773] }
    exact w369767.comp w103848 (w080701.w546029 e)
  have w202103 : w369767 w809348 := (w250976.1 w078685).1
  have w573098 : Indep w809348 X := (w250976.1 w078685).2.2
  have w083952 : dist (ξ.Y B₀ ⊞₂ y.Y X) (ξ.Y w809348 ⊞₂ y.Y X) ≤ δ := w649543.2 B₀ X w103848
  have hδ : 0 ≤ δ := le_trans dist_nonneg w083952
  set F : w.A.M.F := w851296 w.A.tow058570 B₀ with hF
  have w837062 : dist (G'.Y w809348 ⊞₂ F) (W'.Y X ⊞₂ F) ≤ w648824.v670591 sc 4 := w064636 B₀ X w103848
  have w993545 : dist (W.Y X) (W'.Y X) ≤ w648824.v670591 sc 4 := hMod X w815779
  have w804405 : w521195 F := w386961 w861448.1
  have w190356 : v050344 B₀ F := w866599 w861448.1
  have w974712 : w521195 (ξ.Y B₀) := w518011 (A := w.A) (ξ.mean B₀ w861448)
  have w348338 : w521195 (ξ.Y B₀ ⊞₂ F) := by
    refine w518011 (A := w.A) ?_
    rw [w560912.w115079, ξ.mean B₀ w861448, w804405.v463997, add_zero]
  have w047994 := (w986775 w840933 w974712 w804405 w348338 (ξ.fix B₀ w861448) w190356 (y.fix X w815779) (W'.fix X w815779)).2.1
  have w260135 := (w986775 w840933 w974712 w804405 w348338 (ξ.fix B₀ w861448) w190356 (y.fix X w815779) (w648824.w662499.w918122 X)).2.1
  rw [w360789, w087532, add_zero] at w260135
  have w010044 : w521195 (ξ.Y w809348) := w518011 (A := w.A) (ξ.mean w809348 w202103)
  have w436790 : w521195 (G'.Y w809348) := w518011 (A := w.A) (G'.mean w809348 w202103)
  have w004862 : w521195 (ξ.Y w809348 ⊞₂ G'.Y w809348) := by
    refine w518011 (A := w.A) ?_
    rw [w560912.w115079, ξ.mean w809348 w202103, G'.mean w809348 w202103, add_zero]
  have w645496 := (w986775 w573098 w010044 w436790 w004862 (ξ.fix w809348 w202103) (G'.fix w809348 w202103) (y.fix X w815779)
    (w648824.w662499.w918122 X)).2.1
  rw [w360789, w087532, add_zero] at w645496
  set Y := ξ.Y B₀ ⊞₂ y.Y X with hY
  have P1' : w530770 Y (W'.Y X ⊞₂ F) = w530770 (ξ.Y B₀) F + w530770 (y.Y X) (W'.Y X) := by
    rw [w661912 (W'.Y X) F]
    exact w047994
  have w674330 := w366186 Y (G'.Y w809348 ⊞₂ F) (W'.Y X ⊞₂ F)
  rw [P1'] at w674330
  have w399631 := w828581 Y (G'.Y w809348) F
  have w514551 := w366186 (G'.Y w809348) Y (ξ.Y w809348 ⊞₂ y.Y X)
  rw [w044525 (G'.Y w809348) Y, w044525 (G'.Y w809348) (ξ.Y w809348 ⊞₂ y.Y X), w645496] at w514551
  have w532452 := w366186 (y.Y X) (W.Y X) (W'.Y X)
  have w559697 : w530770 (ξ.Y w809348) (G'.Y w809348) = w530770 (ξ.Y B) (G'.Y B) := w482768.w627940 ξ G' w809348 B w202103 w955620
  have w303335 : v477383.w117493 ξ = w225675 (ξ.Y B₀) := v477383.w865476 ξ B₀ w861448
  have hny : v477383.w117493 y = w225675 (y.Y X) := v477383.w865476 y X w815779
  have w981415 : w225675 Y ≤ v477383.w117493 ξ + v477383.w117493 y := by
    rw [w303335, hny]
    exact w648824.w662499.w342624 (ξ.Y B₀) (y.Y X)
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [hS.w076532]
  have w396298 : w225675 (G'.Y w809348) ≤ Θ ^ (max (max C₁ C₂) 4) :=
    (w482768.w062719 w556666.w350050 hS J' w809348 w202103).trans (pow_le_pow_right₀ w650868 w726338)
  have hs0 : 0 ≤ v477383.w117493 ξ + v477383.w117493 y := by
    rw [w303335, hny]
    exact add_nonneg (w603083 _) (w603083 _)
  have w404670 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) w017283
  have w908112 : 0 ≤ w648824.v670591 sc 4 := Real.rpow_nonneg w404670 _
  have w337467 : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg w404670 _
  have w032394 := w482768.w917368 sc w017283
  have w747348 : w225675 Y * dist (G'.Y w809348 ⊞₂ F) (W'.Y X ⊞₂ F) ≤ (v477383.w117493 ξ + v477383.w117493 y) * w648824.v670591 sc 4 :=
    mul_le_mul w981415 w837062 dist_nonneg hs0
  have w462446 : w225675 (G'.Y w809348) * dist Y (ξ.Y w809348 ⊞₂ y.Y X) ≤ Θ ^ (max (max C₁ C₂) 4) * δ :=
    mul_le_mul w396298 w083952 dist_nonneg (by positivity)
  have w810668 : w225675 (y.Y X) * dist (W.Y X) (W'.Y X) ≤ v477383.w117493 y * w648824.v670591 sc 4 := by
    rw [hny]
    exact mul_le_mul_of_nonneg_left w993545 (w603083 _)
  have w623347 : (v477383.w117493 ξ + v477383.w117493 y) * (2 * w648824.v670591 sc 4) ≤ (v477383.w117493 ξ + v477383.w117493 y) * w648824.v670591 sc 5 :=
    mul_le_mul_of_nonneg_left w032394 hs0
  have w355749 : 0 ≤ v477383.w117493 y * w648824.v670591 sc 4 := mul_nonneg (by rw [hny]; exact w603083 _) w908112
  have w331617 : 0 ≤ v477383.w117493 ξ * w648824.v670591 sc 4 := mul_nonneg (by rw [w303335]; exact w603083 _) w908112
  have a1 := abs_le.1 w674330
  have a3 := abs_le.1 w514551
  have w560602 := abs_le.1 w532452
  rw [← w559697]
  nlinarith [a1.1, a1.2, a3.1, a3.2, w560602.1, w560602.2]

end w920300.Filter
