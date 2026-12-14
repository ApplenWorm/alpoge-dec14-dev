module

public import P.M44667

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace w357961.v174784.w693706
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset w656522} {E : Finset ℝ} {j n : ℕ}
  {s : w911996 w656522 ρ κ} {τ : w992292 E → κ ⊕ ρ → ℕ}

theorem w925731 (Y : v973332 w656522) (I : Finset w656522) (j : ℕ) : 0 ≤ w856124 Y I j := Real.log_natCast_nonneg _

theorem w437661 {Y Y' : v973332 w656522} (h : Y ≤ Y') : w856124 Y' I j ≤ w856124 Y I j := by
  classical
  have hf : Function.FactorsThrough (w731238.w501155 Y' : w731238 I j → _) (w731238.w501155 Y) := fun _ _ => w731238.w622120 h
  refine w949677 (card_le_card_of_surjOn (Function.extend (w731238.w501155 Y) (w731238.w501155 Y') id) fun l hl => ?_)
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hl
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem w429616 {x : w142571 w656522} (hx : x.w892331 I) (j : ℕ) :
    IntegrableOn (fun t => w856124 (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => w856124 (x t) I j := fun _ _ h => w437661 (hx.mono h)
  have h1 : IntegrableOn (fun t => w856124 (x t) I j) (Set.Icc 0 t₀) :=
    (hanti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  have : t₀ ≤ t := le_of_not_ge fun h => ht.2 ⟨le_of_lt ht.1, h⟩
  rw [top_le_iff.1 (ht₀.ge.trans (hx.mono this)), w874901]

theorem w421488 (x : w142571 w656522) (I : Finset w656522) (j : ℕ) :
    w514920 x I j = (∫ t in Set.Ioi (0 : ℝ), w856124 (x (t * (v489123 j)⁻¹)) I j) / 2 := by
  rw [integral_comp_mul_right_Ioi (fun t => w856124 (x t) I j) 0 (inv_pos.2 (w529570 j)), w514920, zero_mul, inv_inv,
    smul_eq_mul]
  ring

theorem w019514 (hx : ∀ c, (s.x c).w892331 I) {M : ℝ} (w646646 : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M) (hn : 0 < n)
    (h : w136502 s I E j n τ ≠ 0) : w740093 (w136502 s I E j n τ) (fun e : E => e * v489123 j) ≤
      ∑ c, w297801 τ c * w514920 (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := w529570 j
  have hκ : 0 ≤ n * Real.log (Fintype.card κ) := mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  set a : ℝ → ℝ := (Set.Ioc 0 (M * v489123 j)).indicator fun _ => n * Real.log (Fintype.card κ) with ha
  set b : κ → ℝ → ℝ := fun c t => w297801 τ c * w856124 (s.x c (t * (v489123 j)⁻¹)) I j with hb
  have hai : IntegrableOn a (Set.Ioi 0) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  have w521748 (c : κ) : IntegrableOn (b c) (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_right_iff (fun t => w856124 (s.x c t) I j) 0 (inv_pos.2 hw)).2
      (by simpa using w429616 (hx c) j)
    exact this.const_mul _
  have w055743 (t : ℝ) : 0 ≤ ∑ c, b c t := sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (w925731 ..)
  have ha0 (t : ℝ) : 0 ≤ a t := Set.indicator_nonneg (fun _ _ => hκ) t
  have hle : (∫ t in Set.Ioi (0 : ℝ), ⨆ e : E, if t ≤ e * v489123 j then w539481 (w136502 s I E j n τ) (.inr e) else 0) ≤
      ∫ t in Set.Ioi (0 : ℝ), (a t + ∑ c, b c t) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_)
      (hai.add (integrable_finsetSum _ fun c _ => w521748 c)) ?_
    · split_ifs
      exacts [w783136 .., le_rfl]
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    refine Real.iSup_le (fun e => ?_) (add_nonneg (ha0 t) (w055743 t))
    split_ifs with hte
    · have hmem : t ∈ Set.Ioc 0 (M * v489123 j) := ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩
      refine (w101764 hn h e).trans (add_le_add (by rw [ha, Set.indicator_of_mem hmem]) ?_)
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (w437661 ((hx c).mono ?_)) (Nat.cast_nonneg _)
      exact (mul_inv_le_iff₀ hw).2 hte
    · exact add_nonneg (ha0 t) (w055743 t)
  have hA : ∫ t in Set.Ioi (0 : ℝ), a t = M * v489123 j * (n * Real.log (Fintype.card κ)) := by
    rw [ha, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (mul_nonneg w646646 hw.le), sub_zero, smul_eq_mul]
  have hB : ∑ c, ∫ t in Set.Ioi (0 : ℝ), b c t = 2 * ∑ c, w297801 τ c * w514920 (s.x c) I j := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [hb, integral_const_mul, w421488]
    ring
  rw [integral_add hai (integrable_finsetSum _ fun c _ => w521748 c), integral_finsetSum _ fun c _ => w521748 c,
    hA, hB] at hle
  rw [w740093]
  nlinarith [mul_le_mul_of_nonneg_left (w433810 j) (mul_nonneg w646646 hκ)]

end w357961.v174784.w693706
