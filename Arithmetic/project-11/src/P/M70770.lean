import P.M94647
import P.M89334
import P.M53846

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w466854

open w357961 w357961.w075803 w903466 w403962.w982958

variable {A : v746865} {σ : Type} [DecidableEq σ] {Z : σ → w226370} {α γ : σ} {y : A.M.F}
  {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}

private theorem w904566 (d : v622112 A) (F : w954849 Z α γ y ρ k N H π') :
    ∑ v, d.D (F.w220366.z v) = k * d.D y := by
  have h v : d.D (F.w220366.z v) = d.D y := by
    have e := d.w316874 (F.translation v)⁻¹ (F.w220366.fin v)
    rw [F.w529160] at e ⊢
    rw [show A.tow058570.v481252 (F.translation v)⁻¹ (F.translation v • y) = y from
      inv_smul_smul (F.translation v) y] at e
    exact e.symm
  simp [h]

private theorem w611894 (F : w954849 Z α γ y ρ k N H π') :
    (F.w220366.w492462 : ℝ) = k * ρ := by
  change ((∑ v, F.w220366.R v : ℕ) : ℝ) = _
  simp [F.w282092]

private theorem w511960 {s : ℤ × ℤ} {T : ℝ} (hs : s.2 ≠ 0)
    (hT : ht s + Real.log (H + 1) ≤ T) :
    ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| ≤ Real.exp T := by
  have hpos : (0 : ℝ) < (max s.1.natAbs s.2.natAbs : ℕ) := by
    exact_mod_cast lt_max_of_lt_right (Int.natAbs_pos.2 hs)
  calc ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| = Real.exp (ht s + Real.log (H + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity), ht, Real.exp_log hpos]
        push_cast [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
        ring
    _ ≤ Real.exp T := Real.exp_le_exp.2 hT

def w894020 : Prop :=
  ∀ {A : v746865} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → w226370} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : w954849 Z α γ y ρ k N H π') {d : v622112 A} {n : ℕ}
        (S : w361980 d n) (s : ℤ × ℤ) (T : ℝ),
    F.v732368 s → 2 * H < S.w475238 → ht s + Real.log (H + 1) ≤ T →
    S.w992336 (4 * (k * ρ) * F.w247197 S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.w420401 P (F.v368323 s))
          (v568159 (K := AlgebraicClosure (ZMod P)) P (fun v => w910115 (N v : ZMod P))
        (fun v => A.w420401 P (F.w220366.z v)) (w910115 ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

theorem w247893 : w894020 := by
  rintro A σ _ _ Z α γ y ρ k H N π' F d n S s T ⟨-, hs₂, w925635⟩ hH hT
  obtain ⟨w336717, w810437, w231145, w938749⟩ := S.w872210.goodReduction F.w220366
  have w181890 := w611894 F
  have hbound := w511960 hs₂ hT
  have w467286 : |((s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    nlinarith [le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|, abs_nonneg (s.2 : ℝ)]
  have w223094 v : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    have hN : |((N v : ℤ) : ℝ)| ≤ H := by exact_mod_cast F.abs_le v
    have h₁ := le_max_left |(s.1 : ℝ)| |(s.2 : ℝ)|
    have h₂ := le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|
    push_cast
    calc |(s.1 : ℝ) - N v * s.2| ≤ |(s.1 : ℝ)| + |((N v : ℤ) : ℝ)| * |(s.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| := by
          nlinarith [abs_nonneg ((N v : ℤ) : ℝ), abs_nonneg (s.2 : ℝ)]
      _ ≤ Real.exp T := hbound
  obtain ⟨B₁, hB₁, h₁⟩ := w580846 S w336717 (2 * (k * ρ) * F.w247197 S) S.η w810437
    S.w890138 fun t => (w231145 t).trans_eq <| by
      rw [w181890, w904566, F.w634693, w954849.w247197]
  obtain ⟨B₂, hB₂, h₂⟩ := w155634 S s.2 T hs₂ (by exact_mod_cast w467286)
  obtain ⟨B₃, w028606, h₃⟩ := w028742 S Finset.univ (2 * T) _ fun v _ =>
    w155634 S (s.1 - N v * s.2) T (sub_ne_zero.2 (w925635 v)) (by exact_mod_cast w223094 v)
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, fun P hP hB => ?_⟩
  · rw [Finset.card_univ, Fintype.card_fin] at w028606
    have hcard : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    calc ((B₁ ∪ B₂ ∪ B₃).card : ℝ)
        ≤ 2 * (2 * (k * ρ) * F.w247197 S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  simp only [Finset.mem_union, not_or] at hB
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := hB
  have w647923 := h₁ P hP hP₁
  obtain ⟨hdvd, -⟩ := h₂ P hP hP₂
  have hunit : ((s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have w951296 v : ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    (h₃ P hP hP₃ v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have hinj : Function.Injective fun v => (N v : ZMod P) := by
    intro v w e
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (N v) (N w) P).1 e
    have w269587 := (S.w535101 P hP).1
    obtain ⟨a₁, a₂⟩ := abs_le.1 (F.abs_le v)
    obtain ⟨b₁, b₂⟩ := abs_le.1 (F.abs_le w)
    exact F.injective (Int.eq_of_sub_eq_zero
      (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩))).symm
  have w305471 := w353126.w320967 F.w220366 F.w255162 P (b := 4 * (k * ρ) * S.η)
    (fun E' w418967 hoff => ((w938749 P E' w418967).2 s hoff).trans <| by rw [w181890]; gcongr) hinj hunit
    w951296
  exact ⟨hdvd, hinj, w951296, Real.le_sqrt_of_sq_le w305471⟩

end w403962.w466854
