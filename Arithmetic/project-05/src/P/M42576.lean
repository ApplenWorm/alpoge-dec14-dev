module
public import P.M66931
public import P.M67277
public import P.M27166
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w534333
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w439130.w056610
open w439130.w056610.w637777 (w064691 w974408 w461297 w211533 w968506
  w864752 w557432 v939105 w958761 w576334 w441119)

private theorem w280188 {m k : ℕ} {P : Pair} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)}
    {δ f : P.K} (w083319 : ∀ u : Fin P.n → P.K, P.w965591 u = (w064691 P b).w965591 u * δ)
    (h : w287141 P m k f) : w287141 (w064691 P b) m k (f / δ ^ m) := by
  intro O c hO hc
  obtain ⟨u, hu, hmem, hunit⟩ := h O c hO hc
  have w513829 := w083319 u
  refine ⟨u, fun h0 => hu (by rw [w513829]; exact mul_eq_zero_of_left h0 δ), ?_, hunit⟩
  change f / δ ^ m / (P.x c ^ k * (w064691 P b).w965591 u ^ m) ∈ O
  have e : f / δ ^ m / (P.x c ^ k * (w064691 P b).w965591 u ^ m) = f / (P.x c ^ k * P.w965591 u ^ m) := by
    rw [w513829]
    ring
  rw [e]
  exact hmem

private theorem v050269 {G : ℕ → ℕ} (hG : w767388 G) (w080602 : v074912.v602443 G) (w572634 : w195868 G)
    (hGE : w189289 G) (hHG : w409675 G) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ)
    (w875129 : w493314 e err) (he : ∀ g d, G g ≤ e g d) (w032394 : ∀ g d L, 0 ≤ L → 0 ≤ err g d L)
    (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K) (hB : w906782 g P T m k f)
    (hF : ∀ i, w287141 P m k (f i)) (hq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : w440010 P.x y) :
    w536890 (G (e (G g) (finrank ℚ F) + G g)) (y ∘ T) ∨ w536890 (e (G g) (finrank ℚ F)) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.w372658 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          (m * err (G g) (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + G g) := by
  classical
  have w982678 := hB.1
  have hg : g ≤ G g := (hG.v269580 g).le
  by_cases hf : f = 0
  · right; right
    have w579418 : (fun i => aeval y (p i)) = 0 := funext fun i =>
      hy _ (by rw [← hq i, hf, Pi.zero_apply, mul_zero])
    rw [w579418, logHeight_zero, zero_div]
    have h1 := (w874488.w184405 P F y).2.1
    have h2 := logHeight_nonneg y
    have h3 := w032394 (G g) (finrank ℚ F) _ (w441119 F)
    have h4 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ 1 / (g + 1) := by positivity
    have w911673 : (0 : ℝ) ≤ k + 1 / (g + 1) := by positivity
    have h7 : (0 : ℝ) ≤ m * err (G g) (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) h3) h4
    have w376869 : (0 : ℝ) ≤ m * P.w372658 y := mul_nonneg (Nat.cast_nonneg _) h1
    have w004267 : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) := mul_nonneg w911673 (div_nonneg h2 h4)
    have w754179 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    linarith
  obtain ⟨b, δ, hδ, hD, w083319⟩ := w974408 P T w982678
  have hB' : w906782 g (w064691 P b) T m k fun i => f i / δ ^ m := w461297 w083319 hB
  have hF' : ∀ i, w287141 (w064691 P b) m k (f i / δ ^ m) := fun i => w280188 w083319 (hF i)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
  have hf₀ : f i₀ / δ ^ m ≠ 0 := div_ne_zero hi₀ (pow_ne_zero _ hδ)
  have hf' : (fun i => f i / δ ^ m) ≠ 0 := fun h => hf₀ (congrFun h i₀)
  set d := finrank ℚ F
  have hle : G g ≤ e (G g) d + G g := Nat.le_add_left _ _
  rcases hGE (e (G g) d + G g) P T (w864752 (hg.trans hle) w982678) F y hy with hE | ⟨z, hz, hzy⟩
  · exact Or.inl hE
  rcases hHG e err w875129 g (w064691 P b) T m k N _ hB' hD hF' hf' F z hz with hE | hH
  · refine Or.inr (Or.inl ?_)
    have hc : z.val ∘ P.x ∘ T = y ∘ T := by rw [← hzy]; rfl
    exact hc ▸ hE
  right; right
  change logHeight (z.val ∘ fun i => f i / δ ^ m) / d ≤ m * P.w372658 (z.val ∘ P.x) +
    (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / d) + _ at hH
  rw [hzy] at hH
  refine le_trans ?_ hH
  have hA := (w572634 g (w064691 P b) T m k N _ hB' hD).1
  have hmem : ∀ i, f i / δ ^ m ∈ z.A := fun i => hz _ (w968506 hle (hA i))
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := w982678.2.1 }
  have hinv : (f i₀ / δ ^ m)⁻¹ ∈ z.A :=
    hz _ (w968506 ((he (G g) d).trans (Nat.le_add_right _ _)) ((w080602.1 E (G g) _ _ (hA i₀) (hA i₀)).2.2.2.1))
  have w573277 : z.val 1 = 1 := by rw [w557432 z z.A.one_mem]; exact map_one z.φ
  have hw : (z.val ∘ fun i => f i / δ ^ m) ≠ 0 := by
    intro h0
    have h1 := v939105 z (hmem i₀) hinv
    rw [mul_inv_cancel₀ hf₀, w573277] at h1
    have h2 : z.val (f i₀ / δ ^ m) = 0 := congrFun h0 i₀
    rw [h2, zero_mul] at h1
    exact one_ne_zero h1
  have hxA : ∀ c, P.x c ∈ z.A := fun c => hz _ (w968506 (hg.trans hle) (w982678.2.2.1 c))
  have w107972 : (fun c => z.val (P.x c)) = y := hzy
  have hp : logHeight (fun i => aeval y (p i)) ≤ logHeight (z.val ∘ fun i => f i / δ ^ m) := by
    refine w576334 hw fun i j => ?_
    have hK : aeval P.x (p i) * (f j / δ ^ m) = aeval P.x (p j) * (f i / δ ^ m) := by
      rw [← hq i, ← hq j]
      ring
    have hi := w958761 z P.x hxA (p i)
    have hj := w958761 z P.x hxA (p j)
    rw [w107972] at hi hj
    simp only [Function.comp_apply]
    rw [← hi.2, ← hj.2, ← v939105 z hi.1 (hmem j), ← v939105 z hj.1 (hmem i), hK]
  exact div_le_div_of_nonneg_right hp (Nat.cast_nonneg _)

private theorem w509420 {G G' : ℕ → ℕ} (hL : Lift G G') (g d : ℕ) :
    g * G (G g + d) + G g ≤ G' (g + d) ∧ G (G (G g + d) + G g) ≤ G' (g + d) ∧ G (G g + d) ≤ G' (g + d) ∧
      G (G (G g) + G g) ≤ G' g ∧ G (G g) ≤ G' g := by
  have hG := hL.1
  have h0 : g ≤ G^[0] (g + d) := Nat.le_add_right g d
  have hd : d ≤ G^[0] (g + d) := Nat.le_add_left d g
  have h1 : G g ≤ G^[0 + 1] (g + d) := hG.v073861 h0
  have h2 : G g + d ≤ G^[0 + 1 + 1] (g + d) := hG.v707039 h1 (hG.up hd (by norm_num))
  have h3 : G (G g + d) ≤ G^[0 + 1 + 1 + 1] (g + d) := hG.v073861 h2
  have h4 : g * G (G g + d) ≤ G^[0 + 1 + 1 + 1 + 1] (g + d) := hG.v904578 (hG.up h0 (by norm_num)) h3
  have h5 : G (G g + d) + G g ≤ G^[0 + 1 + 1 + 1 + 1] (g + d) := hG.v707039 h3 (hG.up h1 (by norm_num))
  have w450000 : g ≤ G^[0] g := le_rfl
  have w456038 : G g ≤ G^[0 + 1] g := hG.v073861 w450000
  have w475049 : G (G g) ≤ G^[0 + 1 + 1] g := hG.v073861 w456038
  have w303567 : G (G g) + G g ≤ G^[0 + 1 + 1 + 1] g := hG.v707039 w475049 (hG.up w456038 (by norm_num))
  exact ⟨hL.le (hG.v707039 h4 (hG.up h1 (by norm_num))) (by norm_num), hL.le (hG.v073861 h5) (by norm_num),
    hL.le h3 (by norm_num), hL.le (hG.v073861 w303567) (by norm_num), hL.le w475049 (by norm_num)⟩

theorem w496187 : w439130.w534333.w637777 := by
  intro G G' hL w080602 w572634 hGE hHG
  have hG := hL.1
  refine ⟨fun w875129 => ?_, fun w875129 => ?_⟩
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    have w575453 : m ≤ g := by have := hB.2.1; omega
    have w036682 := w509420 hL g (finrank ℚ F)
    rcases v050269 hG w080602 w572634 hGE hHG _ _ w875129 (fun _ _ => le_rfl)
        (fun _ _ _ h => mul_nonneg (Nat.cast_nonneg _) (by linarith)) g P T m k N f p q hB hF hq F y hy
      with hE | hE | hH
    · exact Or.inl (w211533 w036682.2.2.2.1 hE)
    · exact Or.inl (w211533 w036682.2.2.2.2 hE)
    · refine Or.inr (le_trans hH ?_)
      beta_reduce
      have w262360 := w441119 F
      have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
      have hm : (m : ℝ) ≤ g := by exact_mod_cast w575453
      have hk : (g : ℝ) * G (G g + finrank ℚ F) + G g ≤ G' (g + finrank ℚ F) := by exact_mod_cast w036682.1
      set X : ℝ := ((G (G g + finrank ℚ F) : ℕ) : ℝ)
      set A : ℝ := 1 + Real.log |(discr F : ℝ)|
      have hA : 1 ≤ A := by simp only [A]; linarith
      have hX : 0 ≤ X := Nat.cast_nonneg _
      have s1 : m * (X * A) / finrank ℚ F ≤ m * (X * A) := div_le_self (by positivity) hd
      have s2 : m * (X * A) ≤ g * (X * A) := mul_le_mul_of_nonneg_right hm (by positivity)
      have w624511 : (G g : ℝ) ≤ G g * A := le_mul_of_one_le_right (Nat.cast_nonneg _) hA
      have w886459 : ((g : ℝ) * X + G g) * A ≤ G' (g + finrank ℚ F) * A := mul_le_mul_of_nonneg_right hk (by linarith)
      nlinarith
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    have w575453 : m ≤ g := by have := hB.2.1; omega
    have w036682 := w509420 hL g (finrank ℚ F)
    rcases v050269 hG w080602 w572634 hGE hHG _ _ w875129 (fun g' d => hG.1 (Nat.le_add_right g' d))
        (fun _ _ _ h => add_nonneg h (Nat.cast_nonneg _)) g P T m k N f p q hB hF hq F y hy
      with hE | hE | hH
    · exact Or.inl (w211533 w036682.2.1 hE)
    · exact Or.inl (w211533 w036682.2.2.1 hE)
    · refine Or.inr (le_trans hH ?_)
      beta_reduce
      have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
      have hm : (m : ℝ) ≤ g := by exact_mod_cast w575453
      have hk : (g : ℝ) * G (G g + finrank ℚ F) + G g ≤ G' (g + finrank ℚ F) := by exact_mod_cast w036682.1
      set X : ℝ := ((G (G g + finrank ℚ F) : ℕ) : ℝ)
      set L : ℝ := Real.log |(discr F : ℝ)|
      have hX : 0 ≤ X := Nat.cast_nonneg _
      have e1 : m * (L + X) / finrank ℚ F = m * (L / finrank ℚ F) + m * X / finrank ℚ F := by ring
      have s1 : m * X / finrank ℚ F ≤ m * X := div_le_self (by positivity) hd
      have s2 : m * X ≤ g * X := mul_le_mul_of_nonneg_right hm hX
      linarith

end w439130.w534333
