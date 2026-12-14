module
public import P.M32997
public import P.M12997

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v879065
open w351061 NumberField Height MvPolynomial Module w439130.V.w618655 w439130.V.w618655.Field w439130.V.w618655.w798481 w439130.V.w874488
open w439130.V.w618655.w798481.w557829
open Fintype (card)

namespace w992476

theorem w785592 {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R)
    (hE : 0 ≤ E) (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (w875129 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + L + E)) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d + L / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C := by
  have w579870 : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have w463900 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have w221876 : (0 : ℝ) ≤ R := by positivity
  have h2 : (m : ℝ) * E + (m + 2) * d * Real.log R ≤ C * d := by
    have hA : (m : ℝ) * E ≤ m * E * d := by
      have : 0 ≤ (m : ℝ) * E := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * d := by
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left w463900 (by positivity)
      linarith
    have hC' : ((m : ℝ) * E + (m + 2) * R) * d ≤ C * d := mul_le_mul_of_nonneg_right hC w579870.le
    nlinarith
  rw [div_le_iff₀ w579870]
  have e1 : (m * (S / d + L / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C) * d =
      m * S + m * L + k * H + (1 / (g + 1) : ℝ) * H + C * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem w085190 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R, m ≤ g → R ≤ G g → m * G (G g) + (m + 2) * R ≤ G' g) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  obtain ⟨hb1, hb2, -, w604278⟩ := w557829.w085190 hL g
  have hG := hL.1
  refine ⟨hb1, hb2, fun m R hm hR => ?_, w604278⟩
  have hg : g ≤ G^[0] g := le_rfl
  have w048693 : G g ≤ G^[1] g := v073861 hG hg
  have h2 : G (G g) ≤ G^[2] g := v073861 hG w048693
  have w304552 : m ≤ G^[2] g := hm.trans (w496146 hG (Nat.zero_le 2) g)
  have h3 : m * G (G g) ≤ G^[3] g := (w522362 hG w304552 h2).2
  have hm1 : m + 2 ≤ G^[1] g := (Nat.add_le_add_right hm 2).trans (w188650 hG g)
  have h4 : (m + 2) * R ≤ G^[3] g :=
    (w522362 hG hm1 (hR.trans w048693)).2.trans (w496146 hG (by norm_num) g)
  exact (w522362 hG h3 h4).1.trans ((w496146 hG (by norm_num : 4 ≤ 99) g).trans (hL.2 g))

theorem w726627 {G' : ℕ → ℕ} (w395855 : w919304) {g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : w440010 P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * (P.w372658 y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + G' g := by
  have w579418 : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [w579418, logHeight_zero, zero_div]
  have := (w395855 P F y).2.1
  have := logHeight_nonneg y
  have := w441119 F
  positivity

end w992476

open w992476 in
theorem w770189 : w157843 := by
  classical
  intro w105017 w395855 G G' hL w080602 w694869 w667848 w386317 g P T m k N f 𝒞 p q w241891 w982678 hCB _ hpq F _ _ w795580 y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, w924906, w604278⟩ := w992476.w085190 hL g
  by_cases hf : f = 0
  · exact Or.inr (w992476.w726627 w395855 hf hpq F y hy)
  obtain ⟨n, R, u, w080890, hnR, w642618, w774396, hR, hu, w513829, w335891⟩ := w667848 g P T m k N f 𝒞 hf w982678 w241891 hCB
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (w188650 hG g)
  obtain ⟨w075280, w887203, w748577⟩ := w386317 (G g) P T (Fin n) u (w864752 hg₁ w982678) w241891
    (by rw [Fintype.card_fin]; omega) (fun β i => w326829 hg₁ (hu β i)) w513829
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := w982678.2.1 }
  have w633919 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (w188650 hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (w982678.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := w982678.1; have := w188650 hG g; omega
  have w977455 : E.w889322 (G g + G (G g)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => w968506 (by omega) (w982678.2.2.1 l)⟩
  have w614938 : w133511 (G g + G (G g)) E.y (w080890 ∪ w075280) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add w642618.1 w887203.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact w968506 (by omega) (w642618.2 a ha)
    · exact w968506 (by omega) (w887203.2 a ha)
  obtain ⟨h, w659220, w767044, w835553⟩ := w694869 E _ (Fin (P.M + 1)) P.x (w080890 ∪ w075280) w977455 P.w501751 w614938
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, w152520, w252779, w387121⟩ := w080602.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => w968506 ((hg₁.trans w633919).trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ 2).trans (w188650 hG _)))) (w982678.2.2.1 l)) w659220 w767044
    exact Or.inl ⟨H, w152520, w586498 hb2 w252779, w387121 F y hy hyh⟩
  obtain ⟨z, w893298, hzx⟩ := w835553 F y hy hyh
  have w107972 : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases w748577 F z (w795580.trans hg₁) (fun a ha => w893298 a (Finset.mem_union_right _ ha)) with hE | w875129
  · refine Or.inl (w211533 hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, w276914, w769121, w101753, w636813, w348315, w493937⟩ := w335891 F z (fun a ha => w893298 a (Finset.mem_union_left _ ha))
  rw [w107972] at w493937 w101753
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := w105017 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ w636813 w348315 hR hfz hy0 w276914 w769121
    ((w395855 P F y).2.2 w101753) w493937
  have hmem : ∀ i, f i ∈ z.A := fun i => w893298 _ (Finset.mem_union_left _ (w774396 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine w576334 hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hpq i, ← hpq j]
      ring
    have hi := w958761 z P.x hxA (p i)
    have hj := w958761 z P.x hxA (p j)
    rw [w107972] at hi hj
    rw [← hi.2, ← hj.2, ← v939105 z hi.1 (hmem j), ← v939105 z hj.1 (hmem i), hK]
  have w268779 : ∑ l : Fin m, w449595 (fun a => z.val (P.w965591 (u a))) (fun a i => z.val (u a i)) (w636813 l)
      (w348315 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y + Real.log |(discr F : ℝ)| + (G (G g) : ℝ)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => w875129 (w636813 l) (w348315 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w107972] at this
    exact_mod_cast this
  rw [(w395855 P F y).1]
  exact w992476.w785592 (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR (by positivity)
        hpf hS w268779
    (by exact_mod_cast w604278 m (by have := hCB.1; omega))
    (by exact_mod_cast w924906 m R (by have := hCB.1; omega) (by omega))

end w439130.V.w214750.v879065
