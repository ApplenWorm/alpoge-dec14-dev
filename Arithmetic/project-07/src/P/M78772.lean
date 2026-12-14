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

theorem w315653 (c b : ℝ) : Measurable (v668546 c b) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem w270194 (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, v668546 c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [← lintegral_indicator_const measurableSet_Ici]
  rfl

theorem w080925 (b : ℝ) (B : Finset ℝ) (x : ℝ) : w321324 φ (insert b B) x = v668546 (φ b) b x ⊔ w321324 φ B x :=
  Finset.sup_insert

theorem w085825 (B : Finset ℝ) : Measurable (w321324 φ B) := by
  induction B using Finset.induction_on with
  | empty => exact measurable_const
  | insert b B _ ih => exact funext (w080925 b B) ▸ (w315653 _ _).sup ih

theorem w116225 (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) : w321324 φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold v668546
    split_ifs with hb
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb))
    · exact zero_le

theorem w081940 (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) (x : ℝ) : v668546 (φ b) b x ⊓ w321324 φ B x = v668546 (φ b') b x := by
  by_cases hx : b ≤ x
  · have top : w321324 φ B x = ENNReal.ofReal (Real.exp (φ b')) := by
      refine le_antisymm (Finset.sup_le fun c hc => ?_) (Finset.le_sup_of_le hb' (ite_eq_left (hb.trans hx)).ge)
      rw [v668546, ite_eq_left (((last c hc).trans hb).trans hx)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ (last c hc)))
    rw [top, v668546, v668546, ite_eq_left hx, ite_eq_left hx,
      inf_eq_right.2 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)))]
  · simp [v668546, hx]

theorem w161277 (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤ ⨆ t : Finset ℚ, ∫⁻ x, w321324 φ (t.image (↑)) x ∂μ := by
  have mono : Monotone fun t : Finset ℚ => w321324 φ (t.image (↑)) :=
    fun _ _ hst _ => Finset.sup_mono (Finset.image_subset_image hst)
  rw [← lintegral_iSup_directed_of_measurable (fun _ => w085825 _) mono.directed_le]
  refine lintegral_mono fun x => ?_
  obtain ⟨u, -, lt, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
  have cont : Continuous fun y => ENNReal.ofReal (Real.exp (φ y)) := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto' ((cont.tendsto x).comp lim) fun n => le_iSup_of_le {u n} ?_
  simp [w321324, v668546, (lt n).le]

end w321324

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : w879198 E E}

def w880191 (ρ : w256928 r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.v804236 e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem w542498 (ρ : w256928 r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    w880191 ρ e φ (insert b B) = ρ.v804236 e b ⟨0, φ b⟩ ⊔ w880191 ρ e φ B := by
  rw [w880191, Finset.sup_insert, sup_assoc, w880191]

theorem w354578 (ρ : w256928 r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.K ⟨0, 0⟩ ≤ w880191 ρ e φ B := le_sup_right

theorem w486200 (ρ : w256928 r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.v804236 e b ⟨0, φ b⟩ ≤ w880191 ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.v804236 e b ⟨0, φ b⟩) hb)

variable (h : w461013 r) {ρ : w256928 r} (W : w875043 ρ) {φ : ℝ → ℝ}
include h

theorem w252743 (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.v804236 e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, v668546 c b x ∂(v538031 h W e).v008408 := by
  rw [w270194, h.w951641, ← w238480 h, ← w416912 h W, ofReal_measureReal]

theorem w927391 (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) : ρ.v804236 e b ⟨0, φ b⟩ ⊓ w880191 ρ e φ B = ρ.v804236 e b ⟨0, φ b'⟩ := by
  refine le_antisymm (le_trans (inf_le_inf_left _ ?_) (h.w787443 ρ e b _ ⟨0, φ b'⟩))
    (le_inf (w761334 ρ e (hφ hb) le_rfl) ((w761334 ρ e le_rfl hb).trans (w486200 ρ e φ hb')))
  refine sup_le (Finset.sup_le fun c hc => (w761334 ρ e (hφ (last c hc)) le_rfl).trans ?_) le_sup_right
  exact w228764 ρ e c _

theorem w494381 (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (w880191 ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, w321324 φ B x ∂(v538031 h W e).v008408 := by
  induction B using Finset.induction_on_max with
  | empty => simp [w880191, w321324, ρ.M.w616425]
  | insert b B hB ih =>
    rcases B.eq_empty_or_nonempty with rfl | ne
    · simp [w880191, w321324, ρ.M.w899563, w252743 h W]
    have hb' := B.max'_mem ne
    have w741925 := w680505 (w028741 ρ e b ⟨0, φ b⟩) (w354578 ρ e φ B)
    rw [← w542498, w927391 h hφ e hb' B.le_max' (hB _ hb').le, ih, w252743 h W e b (φ b),
      ← lintegral_add_left (w315653 _ _)] at w741925
    refine (ENNReal.add_left_inj (w071116 h ρ e b (φ (B.max' ne)))).1 (w741925.trans ?_)
    rw [w252743 h W, ← lintegral_add_left (w085825 _)]
    refine lintegral_congr fun x => ?_
    rw [w080925, ← w081940 hφ hb' B.le_max' (hB _ hb').le, max_add_min]

theorem w163350 (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit} (hK : ρ.K ⟨0, 0⟩ ≤ T)
    (below : ∀ b, ρ.v804236 e b ⟨0, φ b⟩ ≤ T) (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (w880191 ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(v538031 h W e).v008408 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) ?_
  · obtain ⟨B, hB⟩ := span ε (by exact_mod_cast hε)
    refine (ρ.M.w668624 T (w880191 ρ e φ B) _).trans ?_
    rw [add_comm, w494381 h W hφ]
    exact add_le_add (lintegral_mono (w116225 hφ B)) hB
  · refine (w161277 hφ' _).trans (iSup_le fun t => ?_)
    rw [← w494381 h W hφ]
    exact ρ.M.w473026 (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem w186445 (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(v538031 h W e).v008408 = ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  have := w163350 h W (φ := fun b => 0 + b) (fun _ _ hb => by simpa using hb) (by fun_prop) e
    le_sup_right (fun b => w679327 ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.w814277 ρ e 0 hε
      refine ⟨B, le_trans ?_ hB⟩
      simpa only [w880191, sup_assoc, sup_idem] using
        ρ.M.w650781 (ρ.U ⟨e, 0⟩) (w880191 ρ e (fun b => 0 + b) B) (ρ.K ⟨0, 0⟩)
  simpa only [w383284 h, zero_add] using this.symm

theorem w401373 (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.v804236 e b ⟨0, c⟩) ≤ ε := by
  have lim : Tendsto (fun b => ENNReal.ofReal (Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b))) atBot (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_mul (Real.exp c))
  obtain ⟨b, hb⟩ := (lim.eventually (ge_mem_nhds hε)).exists
  refine ⟨b, le_trans ?_ hb⟩
  have add := ρ.M.rel_add (w028741 ρ e b ⟨0, c⟩) (w228764 ρ e b c)
  rw [w383284 h, h.w951641, ← w238480 h, ← ENNReal.ofReal_mul (Real.exp_pos c).le] at add
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top add.symm,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (w507867 ρ e b))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (w802045 h ρ e b) (Real.exp_pos c).le
  simpa [mul_sub] using this

theorem w259450 (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(v538031 h W ξ).v008408 := by
  rw [← ρ.M.w899563]
  refine w163350 h W (φ := fun x => max (x + β) β')
    (fun _ _ hb => max_le_max_right _ (by simpa using hb)) (by fun_prop) ξ le_sup_right (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (w228764 ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (w679327 ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.w814277 ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b, hb⟩ := w401373 h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b B, ?_⟩
  set φ : ℝ → ℝ := fun x => max (x + β) β'
  have h₁ : ρ.M.rel (ρ.U ⟨ξ, β⟩) (w880191 ρ ξ φ (insert b B)) ≤ ε / 2 := by
    refine (ρ.M.w895721 _ (sup_le (Finset.sup_le fun c hc => ?_) (w354578 ρ ξ φ _))).trans hB
    exact (w761334 ρ ξ ((add_comm β c).trans_le (le_max_left _ _)) le_rfl).trans
      (w486200 ρ ξ φ (Finset.mem_insert_of_mem hc))
  have h₂ : ρ.M.rel (ρ.U ⟨0, β'⟩ ⊔ ρ.K ⟨0, 0⟩) (w880191 ρ ξ φ (insert b B)) ≤ ε / 2 :=
    (ρ.M.w895721 _ ((w761334 ρ ξ (le_max_right _ _) le_rfl).trans
      (w486200 ρ ξ φ (Finset.mem_insert_self b B)))).trans hb
  rw [sup_assoc, ← ENNReal.add_halves ε]
  exact (w662142 _ _ _).trans (add_le_add h₁ h₂)

end w357961.v174784.w114815
