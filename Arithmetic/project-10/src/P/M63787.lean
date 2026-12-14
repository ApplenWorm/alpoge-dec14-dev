module
public import P.M62182
public import P.M56671
public import P.M93213
public import P.M62692
public import P.M92595
public import P.M58462
public import P.M76690

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma w853327 : exp (-4 * π) ≤ 1 / 8 := by
  have h1 : 4 * π + 1 ≤ exp (4 * π) := Real.add_one_le_exp _
  have h2 : (8 : ℝ) ≤ exp (4 * π) := by linarith [Real.pi_gt_three]
  rw [show -4 * π = -(4 * π) by ring, Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

private lemma w316958 : 4 * ENNReal.ofReal (exp (-4 * π)) ≤ 1 / 2 := by
  have h : 4 * ENNReal.ofReal (exp (-4 * π)) = ENNReal.ofReal (4 * exp (-4 * π)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [h, h2]
  exact ENNReal.ofReal_le_ofReal (by linarith [w853327])

private lemma w450557 {P L c : ℝ≥0∞} (hP : P ≠ ⊤) (hc : c ≤ 1 / 2)
    (h : P ≤ L + c * P) : P ≤ 2 * L := by
  have h1 : c * P ≤ P / 2 := by
    calc c * P ≤ 1 / 2 * P := by gcongr
      _ = P / 2 := by rw [one_div, ENNReal.div_eq_inv_mul]
  have h3 : P / 2 ≤ L := by
    have := tsub_le_iff_right.mpr (h.trans (add_le_add le_rfl h1))
    rwa [ENNReal.sub_half hP] at this
  calc P = P / 2 + P / 2 := (ENNReal.add_halves P).symm
    _ = 2 * (P / 2) := (two_mul _).symm
    _ ≤ 2 * L := by gcongr

theorem w923702 : w178209 := by
  intro w983884 w837749 M f hM
  have w646646 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w616058 : ∀ (γ : SL(2, ℤ)) (Y : ℝ), 0 < Y →
      w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (v815277 M Y) ≠ ⊤ := by
    intro γ Y hY
    obtain ⟨b, w055743, hb⟩ := w776020 hM f γ
    exact (w983884 _ M Y b w646646 hY w055743 hb).2
  have w237077 : ∀ Y : ℝ, v815277 1 Y ⊆ v815277 M Y := fun Y τ hτ ↦
    ⟨hτ.1, lt_of_lt_of_le hτ.2.1 hM1, hτ.2.2⟩
  have hcover : ∀ (h : ℍ → ℂ) (Y : ℝ),
      w570503 h (ModularGroup.fd ∩ {τ | Y ≤ τ.im}) ≤
        w570503 h (v815277 1 Y) + w570503 (h ∣[(2 : ℤ)] ModularGroup.T⁻¹) (v815277 1 Y) := by
    intro h Y
    calc w570503 h (ModularGroup.fd ∩ {τ | Y ≤ τ.im})
        ≤ w570503 h (v815277 1 Y ∪ (fun τ ↦ ModularGroup.T⁻¹ • τ) '' v815277 1 Y) :=
          w829408 _ (w106645 Y)
      _ ≤ _ := w371420 _ _ _
      _ = _ := by rw [w837749 h ModularGroup.T⁻¹ _ (w416060 1 Y)]
  have hfd : ∀ σ : SL(2, ℤ) ⧸ Gamma0 M,
      w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ≠ ⊤ := by
    intro σ
    have hY : (0 : ℝ) < 1 / 2 := by norm_num
    have hsub : ModularGroup.fd ⊆ ModularGroup.fd ∩ {τ | 1 / 2 ≤ τ.im} :=
      fun τ hτ ↦ ⟨hτ, w429767 hτ⟩
    refine ne_top_of_le_ne_top ?_ ((w829408 _ hsub).trans (hcover _ _))
    rw [← SlashAction.slash_mul]
    exact ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top (w616058 _ _ hY) (w829408 _ (w237077 _)),
        ne_top_of_le_ne_top (w616058 _ _ hY) (w829408 _ (w237077 _))⟩
  have hP := w589394 hM f hfd
  refine ⟨hP, ?_⟩
  rw [hP]
  set P := ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd
    with w799076
  have w730649 : P ≠ ⊤ := hP ▸ ENNReal.ofReal_ne_top
  have w826143 : ∀ Y : ℝ,
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (v815277 M Y) =
        M * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (v815277 1 Y) := by
    intro Y
    simp_rw [w172643 _ M Y]
    have hs := fun (g : ℍ → ℂ) (γ : SL(2, ℤ)) ↦ w837749 g γ _ (w416060 1 Y)
    simp_rw [← hs]
    rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
    simp_rw [w743203 f _ (fun h ↦ w570503 h (v815277 1 Y))]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have w313712 : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (v815277 1 1) ≤ 2 * P := by
    calc _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          (w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd +
            w570503 (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] ModularGroup.T) ModularGroup.fd) := by
          refine ENNReal.tsum_le_tsum fun σ ↦ ?_
          refine (w829408 _ w755322).trans ((w371420 _ _ _).trans ?_)
          rw [w837749 _ ModularGroup.T _ w257200]
      _ = 2 * P := by
          rw [ENNReal.tsum_add, w743203 f _ (fun h ↦ w570503 h ModularGroup.fd)]
          exact (two_mul P).symm
  have w862007 : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (v815277 M (2 * M)) ≤
        ENNReal.ofReal (exp (-4 * π)) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (v815277 M 1) := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun σ ↦ ?_
    obtain ⟨b, w055743, hb⟩ := w776020 hM f (σ.out)⁻¹
    rw [(w983884 _ M (2 * M) b w646646 (by positivity) w055743 hb).1, (w983884 _ M 1 b w646646 one_pos w055743 hb).1]
    exact w871569 M hM b
  set E := ENNReal.ofReal (exp (-4 * π)) with hE
  set X := ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
    w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (v815277 1 (2 * M)) with hX
  have w948457 : X ≤ 2 * E * P := by
    have w839736 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have key : (M : ℝ≥0∞) * X ≤ M * (2 * E * P) := by
      calc (M : ℝ≥0∞) * X = _ := (w826143 _).symm
        _ ≤ E * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (v815277 M 1) := w862007
        _ = E * (M * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (v815277 1 1)) := by
            rw [w826143 1]
        _ ≤ E * (M * (2 * P)) := by gcongr
        _ = M * (2 * E * P) := by ring
    exact (ENNReal.mul_le_mul_iff_right w839736 (ENNReal.natCast_ne_top M)).mp key
  have htail : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | 2 * M ≤ τ.im}) ≤
        4 * E * P := by
    calc _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          (w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (v815277 1 (2 * M)) +
            w570503 (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] ModularGroup.T⁻¹)
              (v815277 1 (2 * M))) :=
          ENNReal.tsum_le_tsum fun σ ↦ hcover _ _
      _ = 2 * X := by
          rw [ENNReal.tsum_add,
            w743203 f _ (fun h ↦ w570503 h (v815277 1 (2 * M)))]
          exact (two_mul X).symm
      _ ≤ 2 * (2 * E * P) := by gcongr
      _ = 4 * E * P := by ring
  have hsplit : P ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      w570503 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}) +
        4 * E * P := by
    refine le_trans ?_ (add_le_add le_rfl htail)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun σ ↦ (w829408 _ ?_).trans (w371420 _ _ _)
    intro τ hτ
    rcases le_total τ.im (2 * M) with h | h
    · exact Or.inl ⟨hτ, h⟩
    · exact Or.inr ⟨hτ, h⟩
  exact w450557 w730649 w316958 hsplit

end w387988
