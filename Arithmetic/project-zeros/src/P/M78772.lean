module

public import P.M62702

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w114815


def v668546 (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def w321324 (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => v668546 (φ b) b x

section w321324
variable {φ : ℝ → ℝ}

private theorem w344183 (c b : ℝ) :
    v668546 c b = (Ici b).indicator fun _ => ENNReal.ofReal (Real.exp c) := by
  ext x; simp [v668546, indicator_apply]

theorem w315653 (c b : ℝ) : Measurable (v668546 c b) := by
  rw [w344183]; exact measurable_const.indicator measurableSet_Ici

theorem w270194 (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, v668546 c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [w344183, lintegral_indicator_const measurableSet_Ici]

theorem w080925 (b : ℝ) (B : Finset ℝ) (x : ℝ) :
    w321324 φ (insert b B) x = v668546 (φ b) b x ⊔ w321324 φ B x :=
  Finset.sup_insert

theorem w085825 (B : Finset ℝ) : Measurable (w321324 φ B) :=
  Monotone.measurable fun _ _ h => Finset.sup_mono_fun fun b _ => by
    unfold v668546; split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; linarith)

theorem w116225 (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) :
    w321324 φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold v668546; split_ifs with hb
    exacts [ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)), zero_le]

theorem w081940 (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) (x : ℝ) :
    v668546 (φ b) b x ⊓ w321324 φ B x = v668546 (φ b') b x := by
  unfold v668546; split_ifs with hx
  · have hs : w321324 φ B x = ENNReal.ofReal (Real.exp (φ b')) := le_antisymm
      (Finset.sup_le fun c hc => by
        rw [v668546, if_pos ((last c hc).trans (hb.trans hx))]; gcongr; exact hφ (last c hc))
      ((if_pos (hb.trans hx)).symm.trans_le (Finset.le_sup (f := fun c => v668546 (φ c) c x) hb'))
    rw [hs, inf_eq_right]; gcongr; exact hφ hb
  · exact inf_le_left.antisymm zero_le

theorem w161277 (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤
      ⨆ t : Finset ℚ, ∫⁻ x, w321324 φ (t.image (↑)) x ∂μ := by
  calc _ ≤ ∫⁻ x, ⨆ t : Finset ℚ, w321324 φ (t.image (↑)) x ∂μ := lintegral_mono fun x => by
        obtain ⟨u, -, hu, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
        exact le_of_tendsto'
          (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hφ)).tendsto x).comp lim)
          fun n => le_iSup_of_le {u n} (by simp [w321324, v668546, (hu n).le])
    _ = _ := lintegral_iSup_directed_of_measurable (fun _ => w085825 _)
        (Monotone.directed_le fun _ _ h _ => Finset.sup_mono (Finset.image_subset_image h))

end w321324

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : w879198 E E}

def w880191 (ρ : w256928 r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.v804236 e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem w542498 (ρ : w256928 r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    w880191 ρ e φ (insert b B) = ρ.v804236 e b ⟨0, φ b⟩ ⊔ w880191 ρ e φ B := by
  simp [w880191, sup_assoc]

theorem w354578 (ρ : w256928 r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) :
    ρ.K ⟨0, 0⟩ ≤ w880191 ρ e φ B :=
  le_sup_right

theorem w486200 (ρ : w256928 r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.v804236 e b ⟨0, φ b⟩ ≤ w880191 ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.v804236 e b ⟨0, φ b⟩) hb)

variable (h : w461013 r) {ρ : w256928 r} (W : w875043 ρ) {φ : ℝ → ℝ}
include h

theorem w252743 (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.v804236 e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, v668546 c b x ∂(v538031 h W e).v008408 := by
  rw [w270194, h.w951641, ← w238480 h ρ, ← w416912 h W,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem w927391 (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) :
    ρ.v804236 e b ⟨0, φ b⟩ ⊓ w880191 ρ e φ B = ρ.v804236 e b ⟨0, φ b'⟩ :=
  le_antisymm ((h.w787443 ρ e b _ _).trans' (inf_le_inf_left _ (sup_le (Finset.sup_le
    fun c hc => (w761334 ρ e (hφ (last c hc)) le_rfl).trans (w228764 ρ e c _))
      le_sup_right)))
    (le_inf (w761334 ρ e (hφ hb) le_rfl)
      ((w761334 ρ e le_rfl hb).trans (w486200 ρ e φ hb')))

theorem w494381 (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (w880191 ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, w321324 φ B x ∂(v538031 h W e).v008408 := by
  induction B using Finset.induction_on_max with
  | empty => simp [w880191, w321324, ρ.M.w616425]
  | insert a s hlt ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [w880191, w321324, ρ.M.w899563] using w252743 h W e a (φ a)
    have w245098 := w680505 (w028741 ρ e a ⟨0, φ a⟩) (w354578 ρ e φ s)
    have key := w081940 hφ (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le
    rw [w927391 h hφ e (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le,
      ← w542498, w252743 h W, w252743 h W, ih] at w245098
    refine (ENNReal.add_left_inj ?_).1 (w245098.trans ?_)
    · rw [← w252743 h W]; exact w071116 h ρ e a _
    rw [← lintegral_add_left (w315653 _ _), ← lintegral_add_left (w085825 _)]
    exact lintegral_congr fun x => by
      rw [w080925, ← key]; exact (min_add_max _ _).symm.trans (add_comm _ _)

theorem w163350 (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit}
    (hK : ρ.K ⟨0, 0⟩ ≤ T) (below : ∀ b, ρ.v804236 e b ⟨0, φ b⟩ ≤ T)
    (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (w880191 ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(v538031 h W e).v008408 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    ((w161277 hφ' _).trans (iSup_le fun t => ?_))
  · obtain ⟨B, hB⟩ := span ε (ENNReal.coe_pos.2 hε)
    rw [add_comm]
    exact (ρ.M.w668624 _ _ _).trans (add_le_add hB
      ((w494381 h W hφ e B).trans_le (lintegral_mono (w116225 hφ B))))
  · rw [← w494381 h W hφ]
    exact ρ.M.w473026 (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem w186445 (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(v538031 h W e).v008408 =
      ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  simpa [w383284 h] using (w163350 h W (φ := fun x => 0 + x) (monotone_id.const_add 0)
    (by fun_prop) e le_sup_right (fun b => w679327 ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.w814277 ρ e 0 hε
      exact ⟨B, (ρ.M.w473026 (sup_le_sup_left (w354578 ρ e _ B) _) _).trans
        ((ρ.M.w899563 _ _).trans_le hB)⟩).symm

theorem w401373 (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.v804236 e b ⟨0, c⟩) ≤ ε := by
  obtain ⟨δ, -, hδ, w456419⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log δ - c - ‖e‖ ^ 2 / 2 := ⟨_, rfl⟩
  refine ⟨b, ((ENNReal.le_sub_of_add_le_right (w071116 h ρ e b c)
    (ρ.M.rel_add (w028741 ρ e b _) (w228764 ρ e b c)).ge).trans (le_trans ?_ w456419.le))⟩
  have key : Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) = δ := by
    rw [← Real.exp_add, ← Real.exp_add, hb]; ring_nf; exact Real.exp_log (ENNReal.ofReal_pos.1 hδ)
  rw [w383284 h, h.w951641, ← w238480 h ρ, ← ENNReal.ofReal_mul (Real.exp_pos c).le,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (w507867 ρ e b))]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [w802045 h ρ e b, Real.exp_pos c])

theorem w259450 (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(v538031 h W ξ).v008408 := by
  rw [← ρ.M.w899563]
  refine w163350 h W (φ := fun x => max (x + β) β')
    (fun a b hab => max_le_max_right β' (add_le_add_left hab β)) (by fun_prop) ξ le_sup_right
    (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (w228764 ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (w679327 ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.w814277 ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b₀, hb₀⟩ := w401373 h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b₀ B, ?_⟩
  rw [sup_assoc, ← ENNReal.add_halves ε]
  refine (w662142 _ _ _).trans (add_le_add ((ρ.M.w895721 _ (sup_le
    (Finset.sup_le fun b hb => ?_) (w354578 ρ ξ _ _))).trans hB)
    ((ρ.M.w895721 _ ?_).trans hb₀))
  · exact (w761334 ρ ξ (le_max_of_le_left (add_comm β b).le) le_rfl).trans
      (w486200 ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_of_mem hb))
  · exact (w761334 ρ ξ (le_max_right _ _) le_rfl).trans
      (w486200 ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_self _ _))

end w357961.v174784.w114815
