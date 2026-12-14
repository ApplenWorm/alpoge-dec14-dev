module

public import P.M44667

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace w357961.v174784.w693706
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset w656522} {E : Finset ℝ} {j n : ℕ}
  {s : w911996 w656522 ρ κ} {τ : w992292 E → κ ⊕ ρ → ℕ}

theorem w437661 {Y Y' : v973332 w656522} (h : Y ≤ Y') : w856124 Y' I j ≤ w856124 Y I j := by
  cases isEmpty_or_nonempty (w731238 I j)
  · simp [w856124]
  unfold w856124
  have hf : (w731238.w501155 Y' : w731238 I j → w199009 I j).FactorsThrough (w731238.w501155 Y) :=
    fun _ _ => w731238.w622120 h
  refine Real.log_le_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))) (Nat.cast_le.2 ?_)
  refine card_le_card_of_surjOn (Function.extend (w731238.w501155 Y) (w731238.w501155 Y') id) fun _ hb => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hb
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem w429616 {x : w142571 w656522} (hx : x.w892331 I) (j : ℕ) :
    IntegrableOn (fun t => w856124 (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => w856124 (x t) I j := fun _ _ h => w437661 (hx.mono h)
  refine ((hanti.antitoneOn _).integrableOn_isCompact (isCompact_Icc (a := 0) (b := t₀)))
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  rw [top_unique (ht₀.symm.le.trans (hx.mono (not_le.1 fun h => ht.2 ⟨le_of_lt ht.1, h⟩).le)),
    w874901]

theorem w421488 (x : w142571 w656522) (I : Finset w656522) (j : ℕ) :
    w514920 x I j = (∫ t in Set.Ioi (0 : ℝ), w856124 (x (t * (v489123 j)⁻¹)) I j) / 2 := by
  have h := integral_comp_mul_right_Ioi (fun t => w856124 (x t) I j) 0 (inv_pos.2 (w529570 j))
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  rw [h, w514920]
  ring

theorem w019514 (hx : ∀ c, (s.x c).w892331 I) {M : ℝ} (w646646 : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M)
    (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    w740093 (w136502 s I E j n τ) (fun e : E => e * v489123 j) ≤
      ∑ c, w297801 τ c * w514920 (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := w529570 j
  have hL : 0 ≤ (n : ℝ) * Real.log (Fintype.card κ) :=
    mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ,
      A = (Set.Ioc 0 (M * v489123 j)).indicator fun _ => n * Real.log (Fintype.card κ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : κ → ℝ → ℝ,
      B = fun c t => w297801 τ c * w856124 (s.x c (t * (v489123 j)⁻¹)) I j := ⟨_, rfl⟩
  have hBi (c : κ) : IntegrableOn (B c) (Set.Ioi 0) := by
    subst hB
    exact ((integrableOn_Ioi_comp_mul_right_iff (fun t => w856124 (s.x c t) I j) 0
      (inv_pos.2 hw)).2 (by simpa using w429616 (hx c) j)).const_mul _
  have w908940 : IntegrableOn A (Set.Ioi 0) := by
    subst hA
    exact ((integrableOn_const (μ := volume) (s := Set.Ioc 0 (M * v489123 j))
      measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have hR (t : ℝ) : 0 ≤ A t + ∑ c, B c t := by
    subst hA hB
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => hL) _)
      (sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have hS := integrable_finsetSum univ fun c _ => hBi c
  have key : w740093 (w136502 s I E j n τ) (fun e : E => e * v489123 j) * 2 ≤
      ∫ t in Set.Ioi 0, (A t + ∑ c, B c t) := by
    rw [w740093, div_mul_cancel₀ _ two_ne_zero]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_) (w908940.add hS)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Real.iSup_le (fun e => ?_) (hR t))
    · split_ifs
      exacts [w783136 _ _, le_rfl]
    · split_ifs with hte
      · have w181303 : t * (v489123 j)⁻¹ ≤ e := by
          simpa [hw.ne'] using mul_le_mul_of_nonneg_right hte (inv_nonneg.2 hw.le)
        subst hA hB
        dsimp only
        rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 (M * v489123 j) from
          ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩)]
        exact (w101764 hn h e).trans (add_le_add le_rfl (sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (w437661 ((hx c).mono w181303)) (Nat.cast_nonneg _)))
      · exact hR t
  have hAint : ∫ t in Set.Ioi 0, A t = M * v489123 j * (n * Real.log (Fintype.card κ)) := by
    rw [hA, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self,
      setIntegral_const, Real.volume_real_Ioc_of_le (mul_nonneg w646646 hw.le), smul_eq_mul, sub_zero]
  have hBint (c : κ) : ∫ t in Set.Ioi 0, B c t = 2 * (w297801 τ c * w514920 (s.x c) I j) := by
    subst hB
    rw [integral_const_mul, w421488]
    ring
  rw [integral_add w908940 hS, integral_finsetSum univ fun c _ => hBi c] at key
  simp only [hAint, hBint, ← mul_sum] at key
  nlinarith [w433810 j, mul_nonneg w646646 hL]

end w357961.v174784.w693706
