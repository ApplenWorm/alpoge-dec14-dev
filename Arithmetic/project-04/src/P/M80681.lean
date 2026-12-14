module
public import P.M00297
public import P.M17116
public import P.M27166

@[expose] public section

noncomputable section
namespace w439130.w056610.w637777
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.w874488

private theorem w726627 {G' : ℕ → ℕ} {g : ℕ} {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : w440010 P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.w372658 y + (k + 1 / (g + 1) : ℝ) *
      (logHeight y / finrank ℚ F) + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  have w579418 : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [w579418, logHeight_zero, zero_div]
  have := (w184405 P F y).2.1
  have := logHeight_nonneg y
  have := w441119 F
  positivity

theorem w396809 {G G' : ℕ → ℕ}
    (hL : Lift G G') (w080602 : v074912.v602443 G) (w694869 : Field.w659887 G) (w695771 : w659322 G)
    (w386317 : w798481.w998252 G)
    (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K) (hD : w798481.w360299 P T)
    (hB : w906782 g P T m k f)
    (hF : w461013 g P m k f) (hq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : w440010 P.x y) :
    w536890 (G' g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.w372658 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG := hL.1
  have w982678 := hB.1
  have w575453 : m ≤ g := by have := hB.2.1; omega
  obtain ⟨hb1, hb2, w924906, w604278⟩ := w085190 hL g
  by_cases hf : f = 0
  · exact Or.inr (w726627 hf hq F y hy)
  obtain ⟨n, R, u, w080890, hnR, w642618, w774396, hR, hu, w513829, w335891⟩ := w695771 g P T m k N f hf hD hB hF
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (w188650 hG g)
  obtain ⟨w075280, w887203, w748577⟩ := w386317 (G g) P T (Fin n) u (w864752 hg₁ w982678) hD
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
  · obtain ⟨H, w152520, w252779, w387121⟩ :=
      w080602.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => w968506 ((hg₁.trans w633919).trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ 2).trans (w188650 hG _)))) (w982678.2.2.1 l)) w659220 w767044
    exact Or.inl ⟨H, w152520, w586498 hb2 w252779, w387121 F y hy hyh⟩
  obtain ⟨z, w893298, hzx⟩ := w835553 F y hy hyh
  have w107972 : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases w748577 F z (fun a ha => w893298 a (Finset.mem_union_right _ ha)) with hE | w875129
  · refine Or.inl (w211533 hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, w276914, w769121, w101753, w636813, w348315, w493937⟩ :=
    w335891 F z (fun a ha => w893298 a (Finset.mem_union_left _ ha))
  rw [w107972] at w493937 w101753
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := w716125 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ w636813 w348315
    hR hfz hy0 w276914 w769121 ((w184405 P F y).2.2 w101753) w493937
  have hmem : ∀ i, f i ∈ z.A := fun i => w893298 _ (Finset.mem_union_left _ (w774396 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine w576334 hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hq i, ← hq j]
      ring
    have hi := w958761 z P.x hxA (p i)
    have hj := w958761 z P.x hxA (p j)
    rw [w107972] at hi hj
    rw [← hi.2, ← hj.2, ← v939105 z hi.1 (hmem j), ← v939105 z hj.1 (hmem i), hK]
  have w268779 : ∑ l : Fin m, w449595 (fun a => z.val (P.w965591 (u a)))
      (fun a i => z.val (u a i)) (w636813 l) (w348315 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y +
        (G (G g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _
      fun l _ => w875129 (w636813 l) (w348315 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w107972] at this
    exact_mod_cast this
  rw [(w184405 P F y).1]
  exact w785592 (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y)
    (w441119 F) hR (by positivity) hpf hS w268779 (by exact_mod_cast w604278 m w575453)
    (by exact_mod_cast w924906 m R _ w575453 (by omega))

end w439130.w056610.w637777
