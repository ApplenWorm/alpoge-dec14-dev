module
public import P.M42375
import P.M54371

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580 w439130.v875870
  w439130.w056610 w439130.w534333
open w439130.w056610.w637777 (w064691 w968506 w864752 w557432 w441119)

namespace w610643

theorem w161788 {g s : ℕ} {G : ℕ → ℕ} (hG : w733139 (g + 1) G) (hs : G^[(2 * G (G g) + 1) * G g] g ≤ s) :
    2 * G (G g) * (4 * g + 2) ≤ s := by
  have h1 := hG.v707039 g
  have h2 := hG.v707039 (G g)
  have hx : G (G g) ≤ g + 1 + G^[2] g := Nat.le_add_left _ _
  have hy : 4 * g + 2 ≤ g + 1 + G^[2] g := by
    change 4 * g + 2 ≤ g + 1 + G (G g)
    omega
  have h3 := hG.w522362 hx hy
  have h4 : G^[2 + 1] g ≤ G^[(2 * G (G g) + 1) * G g] g :=
    hG.w496146 ((show 2 + 1 ≤ G g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl
  have h5 : 2 * G (G g) * (4 * g + 2) ≤ 4 * (G (G g) * (4 * g + 2) + G (G g) + (4 * g + 2) + 1) := by
    nlinarith [Nat.zero_le (G (G g) * g)]
  exact h5.trans (h3.trans (h4.trans hs))

end w610643

theorem w965107 : w777336.w610643 := by
  intro hS s N e err hC w032394 w282145 g P T m f hB hQ hind F _ _ y hy
  obtain ⟨G, hG, w572634, hHG, w285604, hs⟩ := hC g
  have hK := w610643.w161788 hG hs
  have w575453 : m ≤ g := by have := hB.2.1; omega
  rcases Dual.w284972 hS w282145 hB hQ F y hy with hE | ⟨b, δ, z, hδ, hT, hD, hB', hF', hzy, hz⟩
  · exact Or.inl hE
  right
  subst hzy
  have hA := (w572634 g (w064691 P b) T m 0 _ _ hT hB' hD).1
  have w391614 : G (G g) ≤ s g := le_trans (by nlinarith) hK
  have w839725 : g ≤ G g := by have := hG.v707039 g; omega
  have w105903 : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / δ ^ m / (f 0 / δ ^ m) := by
    simpa only [div_div_div_cancel_right₀ (pow_ne_zero m hδ)] using hind
  have w335059 : logHeight (z.val ∘ P.x) ≤
      G (G g) * (finrank ℚ F + logHeight (z.val ∘ fun i => f i / δ ^ m)) :=
    w285604 (G g) (w064691 P b) T (fun i => f i / δ ^ m) hT (w864752 w839725 hB.1) hA w105903 F z
      (fun x hx => hz.w630204 x (w968506 w391614 hx))
  have w262360 := w441119 F
  have w076856 := w032394 g (finrank ℚ F) _ w262360
  have w595136 : 0 ≤ Real.log ((N g : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w579870 : (0 : ℝ) < finrank ℚ F := by linarith
  have ht := w010690.w337037 P (z.val ∘ P.x)
  have w767044 : 0 ≤ logHeight (z.val ∘ P.x) / finrank ℚ F := div_nonneg (logHeight_nonneg _) w579870.le
  have w426862 : 0 ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F := div_nonneg w076856 w579870.le
  have w456038 : (2 * G (G g) * m : ℝ) ≤ s g := by exact_mod_cast (show 2 * G (G g) * m ≤ s g by nlinarith)
  have w475049 : (4 * G (G g) : ℝ) ≤ s g := by exact_mod_cast (show 4 * G (G g) ≤ s g by nlinarith)
  have w303567 : (2 * G (G g) * (4 * m + 2) : ℝ) ≤ s g := by
    exact_mod_cast (show 2 * G (G g) * (4 * m + 2) ≤ s g by nlinarith)
  have w671926 : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ s g := Nat.cast_nonneg _
  have key : logHeight (z.val ∘ P.x) / finrank ℚ F ≤ 2 * G (G g) * (1 + m * P.w372658 (z.val ∘ P.x) +
      (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) +
        1)) := by
    have e1 : logHeight (z.val ∘ P.x) / finrank ℚ F ≤
        G (G g) + G (G g) * (logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F) := by
      rw [div_le_iff₀ w579870]
      calc logHeight (z.val ∘ P.x) ≤ _ := w335059
        _ = (G (G g) + G (G g) * (logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F)) * finrank ℚ F := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ w579870.ne']
          ring
    by_cases h0 : (fun i => f i / δ ^ m) = 0
    · have w961853 : z.val 0 = 0 := by
        rw [w557432 z z.A.zero_mem]
        exact map_zero z.φ
      have hX : (z.val ∘ fun i => f i / δ ^ m) = 0 := by
        funext i
        change z.val (f i / δ ^ m) = 0
        rw [show f i / δ ^ m = 0 from congrFun h0 i, w961853]
      rw [hX, logHeight_zero, zero_div, mul_zero, add_zero] at e1
      have c1 : 0 ≤ (m : ℝ) * P.w372658 (z.val ∘ P.x) := mul_nonneg (Nat.cast_nonneg _) ht
      have c2 : 0 ≤ (m : ℝ) * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) w076856) w579870.le
      have w915672 : 0 ≤ (4 * m + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) := mul_nonneg (by positivity) w595136
      nlinarith
    have hH : logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F ≤ m * P.w372658 (z.val ∘ P.x) +
        (((0 : ℕ) : ℝ) + 1 / (((2 * G (G g) : ℕ) : ℝ) + 1)) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
          (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F +
            (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) + 1) :=
      hHG g (2 * G (G g)) (s g) (N g) _ (w064691 P b) T m 0 _ _ hT hB' hD hF' h0 hs F z hz
    push_cast at hH
    have w539986 : (G (G g) : ℝ) * (0 + 1 / (2 * G (G g) + 1)) ≤ 1 / 2 := by
      rw [zero_add, mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have e2 := mul_le_mul_of_nonneg_left hH w671926
    have w694113 := mul_le_mul_of_nonneg_right w539986 w767044
    nlinarith
  beta_reduce
  have f1 := mul_le_mul_of_nonneg_right w456038 ht
  have f2 := mul_le_mul_of_nonneg_right w303567 w595136
  have w207706 : (2 * G (G g) * m : ℝ) * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) ≤
      s g * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) := mul_le_mul_of_nonneg_right w456038 w426862
  have w816711 : (m : ℝ) * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F =
      m * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) := mul_div_assoc _ _ _
  rw [w816711] at key
  nlinarith

end w439130.w777336
