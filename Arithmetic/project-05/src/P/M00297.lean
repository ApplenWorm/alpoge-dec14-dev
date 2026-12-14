module
public import P.M83746

@[expose] public section

noncomputable section
namespace w439130.w056610.w637777
open w439130.V.w618655

theorem w785592 {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hR : 0 < R) (hE : 0 ≤ E) (hpf : hp ≤ hf)
    (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (w875129 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + E * (1 + L))) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L) := by
  have w579870 : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have w463900 : Real.log R ≤ R :=
    (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * (E * (1 + L)) + (m + 2) * d * Real.log R ≤ C * (1 + L) * d := by
    have hA : (m : ℝ) * (E * (1 + L)) ≤ m * E * (1 + L) * d := by
      have : 0 ≤ (m : ℝ) * E * (1 + L) := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * (1 + L) * d := by
      have w221876 : (0 : ℝ) ≤ R := by positivity
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left w463900 (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ m + 2) w221876)
        (mul_nonneg hL w579870.le)]
    have hC' : ((m : ℝ) * E + (m + 2) * R) * (1 + L) * d ≤ C * (1 + L) * d := by
      apply mul_le_mul_of_nonneg_right _ w579870.le
      exact mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith
  rw [div_le_iff₀ w579870]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + C * (1 + L) * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem w812525 {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H)
    (hR : 0 < R) (hE : 0 ≤ E) (hpf : hp ≤ hf)
    (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (w875129 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + L + E)) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + (m * (L / d) + C) := by
  have w579870 : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have w463900 : Real.log R ≤ R :=
    (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * E + (m + 2) * d * Real.log R ≤ C * d := by
    have hA : (m : ℝ) * E ≤ m * E * d := by
      have : 0 ≤ (m : ℝ) * E := mul_nonneg hm0 hE
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * d := by
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left w463900 (by positivity)
      linarith
    have hC' : ((m : ℝ) * E + (m + 2) * R) * d ≤ C * d := mul_le_mul_of_nonneg_right hC w579870.le
    nlinarith
  rw [div_le_iff₀ w579870]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + (m * (L / d) + C)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + m * L + C * d := by
    field_simp
    ring
  rw [e1]
  have h3 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H + L + E) =
      m * ((1 / (g₁ + 1) : ℝ) * H) + m * L + m * E := by ring
  linarith

section Bounds
variable {G G' : ℕ → ℕ}

theorem w085190 (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R w807418, m ≤ g → R ≤ G g → m * G (G g + w807418) + (m + 2) * R ≤ G' (g + w807418)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi =>
    (w496146 hG hi b).trans (hL.2 b)
  refine ⟨top 2 g (by norm_num), ?_, ?_, ?_⟩
  · have h1 : G g ≤ G^[2] g := w496146 hG (i := 1) (j := 2) (by norm_num) g
    have h2 : G g + G (G g) ≤ G^[3] g := (w522362 hG h1 le_rfl).1
    exact (v073861 hG (v073861 hG h2)).trans (top 5 g (by norm_num))
  · intro m R w807418 hm hR
    set b := g + w807418
    have hg : g ≤ G^[0] b := Nat.le_add_right g w807418
    have hdn : w807418 ≤ G^[1] b :=
      (Nat.le_add_left w807418 g).trans (w496146 hG (Nat.zero_le 1) b)
    have w048693 : G g ≤ G^[1] b := v073861 hG hg
    have h2 : G g + w807418 ≤ G^[2] b := (w522362 hG w048693 hdn).1
    have h3 : G (G g + w807418) ≤ G^[3] b := v073861 hG h2
    have w078760 : m ≤ G^[3] b := (hm.trans hg).trans (w496146 hG (Nat.zero_le 3) b)
    have h4 : m * G (G g + w807418) ≤ G^[4] b := (w522362 hG w078760 h3).2
    have w304552 : m + 2 ≤ G^[1] b := (Nat.add_le_add_right (hm.trans hg) 2).trans (w188650 hG b)
    have h5 : (m + 2) * R ≤ G^[4] b :=
      (w522362 hG w304552 (hR.trans w048693)).2.trans (w496146 hG (by norm_num) b)
    exact (w522362 hG h4 h5).1.trans (top 5 b (by norm_num))
  · intro m hm
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    nlinarith

theorem w468962 (hL : Lift G G') (g d : ℕ) :
    G (G g + d) ≤ G' (g + d) ∧ G (G (G g + G (G g + d))) ≤ G' (g + d) ∧
      (∀ m R, m ≤ g → R ≤ G g → m * G (G g + d) + (m + 2) * R ≤ G' (g + d)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + d + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi =>
    (w496146 hG hi b).trans (hL.2 b)
  have hw := w085190 hL g
  set b := g + d
  have hg : g ≤ G^[0] b := Nat.le_add_right g d
  have hd : d ≤ G^[1] b := (Nat.le_add_left d g).trans (w496146 hG (Nat.zero_le 1) b)
  have w048693 : G g ≤ G^[1] b := v073861 hG hg
  have h2 : G g + d ≤ G^[2] b := (w522362 hG w048693 hd).1
  have h3 : G (G g + d) ≤ G^[3] b := v073861 hG h2
  refine ⟨h3.trans (top 3 b (by norm_num)), ?_, fun m R hm hR => hw.2.2.1 m R d hm hR, ?_⟩
  · have w402996 : G g ≤ G^[3] b := w048693.trans (w496146 hG (by norm_num) b)
    have h4 : G g + G (G g + d) ≤ G^[4] b := (w522362 hG w402996 h3).1
    exact (v073861 hG (v073861 hG h4)).trans (top 6 b (by norm_num))
  · intro m hm
    have := hw.2.2.2 m hm
    omega

end Bounds

end w439130.w056610.w637777
