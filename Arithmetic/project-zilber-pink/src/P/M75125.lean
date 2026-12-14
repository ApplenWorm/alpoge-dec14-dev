module
public import P.M33898
public import P.M48122
public import P.M23247
public import P.M21884

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {w886607 : w911996 D} {n : ℕ}
  {w651553 w479881 : w131897 → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset v642603}
  {G : Subgroup w328301} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η w009972 ζ : ℝ}

theorem w461121 (F : w914889 w886607 n w651553 w479881 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η w009972 ζ)
    (x : Fin k → (Bool × Fin H') × G) (hx : w618067 (w102199 p Y H' G) (w739813 p H' k) x) :
    dist (lam.toNNReal⁻¹ • (w504988 p (w102199 p Y H' G) (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G) x).v892529
        ((0 : w702044 p) : OnePoint (w702044 p))) (w255659 w886607 n (w218785 t lam e om) w651553 ⊞₂ w255659 w886607 n (w356057 e om) w479881) ^ 2 ≤
      2 * lam⁻¹ ^ 2 * (w225675 (w504988 p (w102199 p Y H' G) (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G) x) ^ 2 -
        lam ^ 2 * (v376252 p n (w218785 t lam e om) (w218785 t lam e om) + v376252 p n (w356057 e om) (w356057 e om))) +
      1440 * M ^ 4 * (η + ε₁) := by
  classical
  obtain ⟨hinj, -⟩ := hx
  have w809222 := F.w809222
  let c : Fin k → OnePoint (ZMod p) := fun j => (((w739280.v272779 Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
  have hc : ∀ j, w102199 p Y H' G (x j) = v343061 (K := w702044 p) p (c j) := fun j => rfl
  have w985009 : Function.Injective c := fun i j h => hinj (by simp only [Function.comp, hc, h])
  let N : Finset (OnePoint (ZMod p)) := Finset.univ.image c
  let jx : OnePoint (ZMod p) → Fin k := fun u => if h : ∃ j, c j = u then h.choose else ⟨0, by omega⟩
  have w537968 : ∀ j, jx (c j) = j := fun j => by
    have h : ∃ j', c j' = c j := ⟨j, rfl⟩
    simp only [jx, dif_pos h]
    exact w985009 h.choose_spec
  have w692520 : ∀ u ∈ N, c (jx u) = u := by
    intro u hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    rw [w537968]
  let z : OnePoint (ZMod p) → W.M.F := fun u => w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G (x (jx u))
  let L : OnePoint (ZMod p) → w131897 → ZMod (p ^ n) :=
    fun u o => w651553 o + ((w739280.v272779 Y H' (x (jx u)).1 : ℤ) : ZMod (p ^ n)) * w479881 o
  let y : OnePoint (ZMod p) → W.M.F := fun u => (w707057 F (x (jx u))).choose
  let B : OnePoint (ZMod p) → w036615 := fun u => ⟨((x (jx u)).2 : w328301), I₀⟩
  have w423081 : ∀ s, (w504988 p (w102199 p Y H' G) (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G) x).v892529 s =
      (w784561 N z).v892529 s := by
    intro s
    unfold w504988 w784561
    rw [w865830, w865830]
    have w194011 : N.map (v343061 (K := w702044 p) p) = Finset.univ.image (w102199 p Y H' G ∘ x) := by
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    rw [w194011]
    apply w771558
    intro v w573381
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp w573381
    have h : ∃ j', w102199 p Y H' G (x j') = (w102199 p Y H' G ∘ x) j := ⟨j, rfl⟩
    have hj' : h.choose = j := hinj h.choose_spec
    rw [dif_pos h, hj']
    simp only [Function.comp, hc, Function.leftInverse_invFun (v343061 (K := w702044 p) p).injective (c j), z, w537968]
  have w254702 : w225675 (w504988 p (w102199 p Y H' G) (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G) x) = w225675 (w784561 N z) := by
    rw [← w628217.w528274 _ ((0 : w702044 p) : OnePoint (w702044 p)), ← w628217.w528274 (w784561 N z) ((0 : w702044 p) : OnePoint (w702044 p)),
      w423081]
  have hN : N.card = k := by
    rw [Finset.card_image_of_injective _ w985009]
    simp
  have w487474 : p ≤ Y + H' := by
    have h1 : (p : ℝ) ≤ Y + H' := by
      have := mul_le_mul_of_nonneg_right F.hζ (Nat.cast_nonneg (α := ℝ) H')
      linarith [F.w395747]
    exact_mod_cast h1
  have hNN : Disjoint N (w553284 p H' k) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hu'
    have w729057 : b = ((w739280.v272779 Y H' (x j).1 : ℤ) : ZMod p) := OnePoint.coe_injective hbe
    exact w739280.w247850 F.w439650 w487474 F.w331660 (x j).1 (w729057 ▸ hb)
  have hF : ∀ u ∈ N, w999350 w651553 w479881 u (L u) ((fun _ => w479881) u) := by
    intro u hu
    have := w202505 w651553 w479881 (w739280.v272779 Y H' (x (jx u)).1)
    rwa [show (((w739280.v272779 Y H' (x (jx u)).1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = u from w692520 u hu] at this
  have hy : ∀ u ∈ N, w406324 (y u) := fun u _ => (w707057 F (x (jx u))).choose_spec.1
  have hz : ∀ u ∈ N, dist (z u) (t.toNNReal • (((w255659 w886607 n (w551851 om n) (L u) ⊞₂
      w255659 w886607 n om ((fun _ => w479881) u)) ⊞₂ y u) ⊞₂ (w579144.w456816 e).toNNReal • (B u).v480196 W)) ≤ t * η :=
    fun u _ => (w707057 F (x (jx u))).choose_spec.2
  have w387727 : η ≤ 1 := by linarith [F.w553653, F.hδ1, F.hη, F.w604525, F.w604623, F.w472162]
  have hε₀ : 0 ≤ ε₁ := F.w604623.trans F.w472162
  have hε₁ : ε₁ ≤ 1 := by linarith [F.w553653, F.hδ1, F.hη, F.w604525]
  have w627551 : 1 ≤ 36 * M ^ 4 := by have := one_le_pow₀ (n := 4) F.hM; linarith
  have hl := w024038 w886607 F.hyps F.w405995 F.T hN hNN L (fun _ => w479881) hF y hy B z F.hη w387727 hz (M := 36 * M ^ 4) w627551
    (w957730 F) hε₀ hε₁ F.w604623 F.w472162
  rw [w479357, w926424, ← w423081, ← w254702] at hl
  have w605702 : 0 < lam := by
    rw [F.hyps.w193262]
    have := F.hyps.w162176
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have w308160 : lam.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr w605702).ne'
  have hP : w255659 w886607 n (w218785 t lam e om) w651553 ⊞₂ w255659 w886607 n (w356057 e om) w479881 =
      lam.toNNReal⁻¹ • (lam.toNNReal • (w255659 w886607 n (w218785 t lam e om) w651553 ⊞₂ w255659 w886607 n (w356057 e om) w479881)) := by
    rw [smul_smul, inv_mul_cancel₀ w308160, one_smul]
  rw [hP, w903466.v039638, NNReal.coe_inv, Real.coe_toNNReal _ w605702.le]
  have w667311 : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  calc (lam⁻¹ * dist _ _) ^ 2 = lam⁻¹ ^ 2 * dist ((w504988 p (w102199 p Y H' G)
        (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G) x).v892529 ((0 : w702044 p) : OnePoint (w702044 p)))
        (lam.toNNReal • (w255659 w886607 n (w218785 t lam e om) w651553 ⊞₂ w255659 w886607 n (w356057 e om) w479881)) ^ 2 := by ring
    _ ≤ lam⁻¹ ^ 2 * (2 * (w225675 (w504988 p (w102199 p Y H' G) (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G) x) ^ 2 -
        lam ^ 2 * (v376252 p n (w218785 t lam e om) (w218785 t lam e om) + v376252 p n (w356057 e om) (w356057 e om))) +
        40 * lam ^ 2 * (36 * M ^ 4) * (η + ε₁)) := by gcongr
    _ = _ := by linear_combination (1440 * M ^ 4 * (η + ε₁)) * w667311

open Classical in
theorem w650813 [NeZero H'] (F : w914889 w886607 n w651553 w479881 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η w009972 ζ) :
    (𝔼 x : Fin k → (Bool × Fin H') × G, if w618067 (w102199 p Y H' G) (w739813 p H' k) x then
        dist (lam.toNNReal⁻¹ • (w504988 p (w102199 p Y H' G) (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G) x).v892529 ((0 : w702044 p) : OnePoint (w702044 p)))
          (w255659 w886607 n (w218785 t lam e om) w651553 ⊞₂ w255659 w886607 n (w356057 e om) w479881) ^ 2 else 0) ≤
      10 ^ 6 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') := by
  have w809222 := F.w809222
  have w605702 : 0 < lam := by
    rw [F.hyps.w193262]
    have := F.hyps.w162176
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have w190203 : 0 ≤ η + ε₁ := by linarith [F.hη, F.w604623, F.w472162]
  have w167635 : ∀ x : Fin k → (Bool × Fin H') × G,
      (if w618067 (w102199 p Y H' G) (w739813 p H' k) x then
        dist (lam.toNNReal⁻¹ • (w504988 p (w102199 p Y H' G) (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G) x).v892529
          ((0 : w702044 p) : OnePoint (w702044 p))) (w255659 w886607 n (w218785 t lam e om) w651553 ⊞₂ w255659 w886607 n (w356057 e om) w479881) ^ 2
        else 0) ≤
      2 * lam⁻¹ ^ 2 * (if w618067 (w102199 p Y H' G) (w739813 p H' k) x then
        w225675 (w504988 p (w102199 p Y H' G) (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G) x) ^ 2 -
          lam ^ 2 * (v376252 p n (w218785 t lam e om) (w218785 t lam e om) + v376252 p n (w356057 e om) (w356057 e om)) else 0) +
      1440 * M ^ 4 * (η + ε₁) := by
    intro x
    split_ifs with hx
    · exact w461121 F x hx
    · rw [mul_zero, zero_add]
      exact mul_nonneg (by positivity) w190203
  refine (Finset.expect_le_expect fun x _ => w167635 x).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
  have hmn := mul_le_mul_of_nonneg_left (w772499 F) (by positivity : (0 : ℝ) ≤ 2 * lam⁻¹ ^ 2)
  have w667311 : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.w522544]
  have w449993 : η + ε₁ ≤ δ := by nlinarith [F.w553653, F.hη, F.w604525, F.w522544]
  have hX : δ ≤ δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H' := by
    have h1 := F.w396909
    have h2 : 0 ≤ 1 / t := by have := F.ht; positivity
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    have h4 : 0 ≤ (k : ℝ) ^ 3 / H' := by positivity
    linarith
  have w627551 : 0 ≤ M ^ 4 := by positivity
  have w754126 : 0 ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') :=
    mul_nonneg w627551 (F.w522544.trans hX)
  have he : 2 * lam⁻¹ ^ 2 * (10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H')) =
      2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H')) := by
    linear_combination (2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H'))) * w667311
  have hq : M ^ 4 * (η + ε₁) ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') :=
    mul_le_mul_of_nonneg_left (w449993.trans hX) w627551
  nlinarith

theorem w034479 (F : w914889 w886607 n w651553 w479881 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η w009972 ζ)
    (x : Fin k → (Bool × Fin H') × G) :
    dist (lam.toNNReal⁻¹ • (w504988 p (w102199 p Y H' G) (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G) x).v892529 ((0 : w702044 p) : OnePoint (w702044 p)))
      (w255659 w886607 n (w218785 t lam e om) w651553 ⊞₂ w255659 w886607 n (w356057 e om) w479881) ≤ 20 * M ^ 2 := by
  classical
  have w605702 : 0 < lam := by
    rw [F.hyps.w193262]
    have := F.hyps.w162176
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have ht := F.hyps.w162176
  have hM := F.hM
  have w423081 : w225675 ((w504988 p (w102199 p Y H' G) (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G) x).v892529
      ((0 : w702044 p) : OnePoint (w702044 p))) ≤ k * (8 * t * M ^ 2) := by
    unfold w504988
    rw [w865830]
    refine (w575052 p _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (8 * t * M ^ 2) fun v _ => ?_).trans ?_)
    · split_ifs
      · exact w411552 F _
      · rw [w986523]
        positivity
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have w631905 := dist_triangle (lam.toNNReal⁻¹ • (w504988 p (w102199 p Y H' G)
    (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G) x).v892529 ((0 : w702044 p) : OnePoint (w702044 p))) 0
    (w255659 w886607 n (w218785 t lam e om) w651553 ⊞₂ w255659 w886607 n (w356057 e om) w479881)
  rw [dist_comm 0] at w631905
  have h1 : dist (lam.toNNReal⁻¹ • (w504988 p (w102199 p Y H' G)
      (w733407 w886607 n om w651553 w479881 t e Y N' H' I₀ G) x).v892529 ((0 : w702044 p) : OnePoint (w702044 p))) 0 ≤ 8 * M ^ 2 := by
    change w225675 _ ≤ _
    rw [w889675, NNReal.coe_inv, Real.coe_toNNReal _ w605702.le]
    have w376869 : lam⁻¹ * (k * (8 * t * M ^ 2)) = 8 * M ^ 2 := by
      rw [F.hyps.w193262]
      have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
      have : (k : ℝ) ≠ 0 := by linarith
      field_simp
    calc lam⁻¹ * w225675 _ ≤ lam⁻¹ * (k * (8 * t * M ^ 2)) := by gcongr
      _ = 8 * M ^ 2 := w376869
  have h2 : dist (w255659 w886607 n (w218785 t lam e om) w651553 ⊞₂ w255659 w886607 n (w356057 e om) w479881) 0 ≤ 6 * M ^ 2 := w306202 F
  have : 0 ≤ M ^ 2 := by positivity
  linarith

end w883580
