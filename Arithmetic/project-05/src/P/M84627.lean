module
public import P.M41487

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField IsDedekindDomain Polynomial w351061 w439130.V.w618655

variable {F : Type} [Field F] [NumberField F]

private theorem w771181 (R : Finset F) {x : F} (hx : x ∉ R) :
    {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1}.Finite := by
  have hρ : ∀ ρ ∈ (R : Set F),
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F (x - ρ) < 1}.Finite := by
    intro ρ hρ
    have w713276 : x - ρ ≠ 0 := sub_ne_zero.mpr fun h => hx (h ▸ hρ)
    refine (HeightOneSpectrum.Support.finite (𝓞 F) (x - ρ)⁻¹).subset fun v w573381 => ?_
    change 1 < v.valuation F (x - ρ)⁻¹
    rwa [Valuation.one_lt_val_iff _ (inv_ne_zero w713276), inv_inv]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (R.finite_toSet.biUnion hρ)).subset ?_
  rintro v (w573381 | ⟨ρ, hρ, w573381⟩)
  · exact Or.inl w573381
  · exact Or.inr (Set.mem_biUnion hρ w573381)

private theorem w741784 (R : Finset F) (x : F)
    (v : HeightOneSpectrum (𝓞 F))
    (h : v.valuation F ((∏ ρ ∈ R, (X - C ρ)).eval x) < 1) :
    ∃ ρ ∈ R, v.valuation F (x - ρ) < 1 := by
  by_contra! hle
  simp only [eval_prod, eval_sub, eval_X, eval_C, map_prod] at h
  exact h.not_ge (Finset.one_le_prod hle)

private theorem w089249 (R : Finset F) {x : F} (hx : x ∉ R) :
    w654998 (∏ ρ ∈ R, (X - C ρ)) x ≤ w757555 R x := by
  classical
  have hB := w771181 R hx
  have hsub : ∀ v : HeightOneSpectrum (𝓞 F),
      (1 < v.valuation F x ∨ v.valuation F ((∏ ρ ∈ R, (X - C ρ)).eval x) < 1) →
        1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1 := by
    rintro v (h | h)
    · exact Or.inl h
    · exact Or.inr (w741784 R x v h)
  unfold w654998 w757555
  simp only [finsum_eq_if]
  refine div_le_div_of_nonneg_right (finsum_le_finsum ?_ ?_ fun v => ?_) (Nat.cast_nonneg _)
  · exact hB.subset fun v w573381 => hsub v (by_contra fun h => w573381 (ite_eq_right h))
  · exact hB.subset fun v w573381 => by_contra fun h => w573381 (ite_eq_right h)
  · split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (hsub v h₁) h₂
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

private theorem w555579 {G : ℕ → ℕ} {g₀ g g₁ : ℕ} (w728137 : w651457)
    (w706694 : w682805 F G g₀) (hg : g₀ ≤ g) (hgg : g ≤ g₁) (hg₁ : 2 ^ g * (g + 1) ≤ g₁)
    (R : Finset F) (hcard : R.card ≤ g) (hR : ∀ ρ ∈ R, ht ρ ≤ g) {x : F} (hx : x ∉ R) :
    ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ w757555 R x + G g₁ := by
  have w795580 : (∏ ρ ∈ R, (X - C ρ)).natDegree = R.card := by
    rw [Finset.prod_eq_multiset_prod, natDegree_multiset_prod_X_sub_C_eq_card, Finset.card_val]
  have hP : w499515 g₁ (∏ ρ ∈ R, (X - C ρ)) := by
    refine ⟨w795580.le.trans (hcard.trans hgg), fun k => ?_⟩
    have hk := w728137 F R.val g (Nat.cast_nonneg g) (fun r hr => hR r hr) k
    rw [← Finset.prod_eq_multiset_prod, Finset.card_val] at hk
    refine hk.trans ?_
    calc (2 : ℝ) ^ R.card * ((g : ℝ) + 1) ≤ 2 ^ g * ((g : ℝ) + 1) := by
          gcongr
          norm_num
      _ ≤ g₁ := by exact_mod_cast hg₁
  have hsep : (∏ ρ ∈ R, (X - C ρ)).Separable :=
    separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h => h
  have heval : (∏ ρ ∈ R, (X - C ρ)).eval x ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro ρ hρ
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    rintro rfl
    exact hx hρ
  have key := w706694 g₁ _ (hg.trans hgg) hP hsep x heval
  rw [w795580] at key
  have hε : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hgg 1)
  calc ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x
      ≤ ((R.card : ℝ) - 1 - 1 / ((g₁ : ℝ) + 1)) * ht x :=
        mul_le_mul_of_nonneg_right (by linarith) (w552000 x)
    _ ≤ w654998 (∏ ρ ∈ R, (X - C ρ)) x + G g₁ := key
    _ ≤ w757555 R x + G g₁ := by
        have := w089249 R hx
        linarith

theorem w467751 : w066739 := by
  intro G G' hG w728137 F _ _ g₀ w706694 g R hg hcard hR x hx
  have hgg : g ≤ 2 ^ g * (g + 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ g.succ_pos)
  have h₁ : g + 1 ≤ G^[1] g := hG.1.v269580 g
  have h₂ : 2 ^ g ≤ G^[1] g := hG.1.w089393 (i := 0) le_rfl
  have w048693 : G (2 ^ g * (g + 1)) ≤ G' g := hG.le (hG.1.v073861 (hG.1.v904578 h₂ h₁)) (by norm_num)
  have := w555579 w728137 w706694 hg hgg le_rfl R hcard hR hx
  have hcast : (G (2 ^ g * (g + 1)) : ℝ) ≤ G' g := by exact_mod_cast w048693
  linarith

end w387988.w206840
