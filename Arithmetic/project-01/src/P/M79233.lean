module

public import P.M80258

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912.w927665
variable {L : Type*} [w694147 L]

theorem w706848 (x y : w560912 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (v078602 x y).step (a + b) := by
  rw [w358225]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem v812981 {x y z : w560912 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : v078602 x y ≤ z := fun c => by
  rw [w358225, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem v539261 {x x' y y' : w560912 L} (h : x ≤ x') (h' : y ≤ y') : v078602 x y ≤ v078602 x' y' :=
  v812981 fun a b => (inf_le_inf (h a) (h' b)).trans (w706848 x' y' a b)

theorem v740152 (x : w560912 L) (c : ℝ) : v078602 x (const c) = x.v933416 c := by
  refine le_antisymm (v812981 fun a b => ?_) fun a => ?_
  · rcases le_or_gt b c with h | h
    · exact inf_le_left.trans (x.anti (by linarith))
    · rw [w185575 h, inf_bot_eq]; exact bot_le
  · have := w706848 x (const c) (a - c) c
    rwa [w747297 le_rfl, inf_top_eq, sub_add_cancel] at this

theorem w389737 (x y : w560912 L) (c : ℝ) : v078602 (x.v933416 c) y ≤ (v078602 x y).v933416 c :=
  v812981 fun a b => by
    rw [w328518, w328518, ← sub_add_eq_add_sub]
    exact w706848 x y (a - c) b

theorem w795778 (x y : w560912 L) (c : ℝ) : v078602 (x.v933416 c) y = (v078602 x y).v933416 c := by
  refine le_antisymm (w389737 x y c) fun a => ?_
  have := w389737 (x.v933416 c) y (-c) (a - c)
  rwa [w028171, add_neg_cancel, w352774, w328518, sub_neg_eq_add, sub_add_cancel] at this

section Comp
variable {φ : ℝ → ℝ} (h : w143928 φ) (x : w560912 L) {a : ℝ}

theorem w677939 {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a :=
  le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb

theorem w120236 {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c :=
  le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb)) (w677939 h x ((hc c).2 le_rfl))

theorem w378893 (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ :=
  top_le_iff.1 (x.top ▸ iSup_le fun b => w677939 h x (ha b))

theorem w165091 (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun b hb => absurd hb (ha b).not_ge)

theorem w543562 {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) : (comp φ h x).step a ⊓ S ≤ T := by
  rw [w900059, iSup_subtype']
  rcases isEmpty_or_nonempty {b // b ∈ {b | a ≤ φ b}} with he | w713276
  · simp
  · have dir : Directed (· ≤ ·) fun b : {b // b ∈ {b | a ≤ φ b}} => x.step b :=
      (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [inf_comm, w694147.w140345 dir]
    exact iSup_le fun b => (inf_comm S _).trans_le (hS b b.2)

end Comp

theorem v637671 (h : w143928 id) (x : w560912 L) : comp id h x = x := by
  ext a; exact w120236 h x fun _ => Iff.rfl

theorem w967083 (t : ℝ≥0) (h : w143928 fun a => t * a) (x : w560912 L) : v563462 t x = comp _ h x := by
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · rw [w994537, ite_eq_left rfl]
    rcases le_or_gt a 0 with ha | ha
    · rw [w747297 ha, w378893 h x fun b => by simpa using ha]
    · rw [w185575 ha, w165091 h x fun b => by simpa using ha]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [w803702 ht, w120236 h x fun b => (div_le_iff₀' pos).symm]

theorem w789865 (A : ℝ≥0) (h : w143928 fun a => max (-A) (min A a)) (x : w560912 L) : v311397 A x = comp _ h x := by
  ext a
  rw [w664324]
  split_ifs with h₁ h₂
  · rw [w378893 h x fun b => h₁.trans (le_max_left _ _)]
  · rw [w120236 h x (c := a) fun b => by simp [h₁, h₂]]
  · rw [w165091 h x fun b =>
      max_lt (not_le.1 h₁) ((min_le_left _ _).trans_lt (not_le.1 h₂))]

theorem w137357 {δ θ : ℝ} (hδ : 0 < δ) (h : w143928 fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : w560912 L) :
    v189190 δ θ hδ x = comp _ h x := by
  ext a
  rw [w722726, w120236 h x fun b => ?_]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ, le_sub_iff_add_le']

theorem w867610 {x y : w560912 L} {δ : ℝ} (h : x ≤ y.v933416 δ) : ∀ᵐ p ∂w663959 x y, p.1 ≤ p.2 + δ := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂w663959 x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a - δ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      w229428, w076839, ← w328518, inf_eq_left.2 (h a), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge (sub_le_iff_le_add.1 hmem.2)⟩

theorem w811940 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1) (w663959 x y) :=
  (w317781 x y).integrable one_le_two

theorem w495244 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.2) (w663959 x y) :=
  (w039952 x y).integrable one_le_two

theorem w858248 (x y : w560912 L) : x.v463997 = ∫ p, p.1 ∂w663959 x y := by
  rw [v463997, ← w687610 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem w734201 (x y : w560912 L) : y.v463997 = ∫ p, p.2 ∂w663959 x y := by
  rw [v463997, ← w362420 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem w192795 {x y : w560912 L} (h : x ≤ y) (hm : y.v463997 ≤ x.v463997) : x = y := by
  have le : ∀ᵐ p ∂w663959 x y, p.1 ≤ p.2 := by
    simpa using w867610 (δ := 0) (by rwa [w352774])
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[w663959 x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (w811940 x y) (w495244 x y) le]
    refine le_antisymm (integral_mono_ae (w811940 x y) (w495244 x y) le) ?_
    rwa [← w858248, ← w734201]
  have w727006 : x.v008408 = y.v008408 := by
    rw [← w687610 x y, ← w362420 x y]
    exact Measure.map_congr eq
  ext a
  exact w919496.w088851 (h a) (by rw [← w212221, ← w212221, w727006])

theorem w516820 (x y : w560912 L) : (v078602 x y).v463997 = x.v463997 + y.v463997 := by
  rw [v463997, w862918, integral_map (by fun_prop) (by fun_prop),
    integral_add (w811940 x y) (w495244 x y), ← w858248, ← w734201]

theorem w053346 {φ : ℝ → ℝ} (h : w143928 φ) (x : w560912 L) : (comp φ h x).v008408 = x.v008408.map φ := by
  have m := h.mono.measurable
  rw [v008408, w658064, v008408, Measure.map_map measurable_fst (by fun_prop), Measure.map_map m measurable_fst]
  rfl

theorem w306626 {φ : ℝ → ℝ} (h : w143928 φ) (x : w560912 L) : Integrable φ x.v008408 := by
  have := (w292617 (comp φ h x)).integrable one_le_two
  rw [w053346] at this
  exact this.comp_measurable h.mono.measurable

theorem w641032 {φ : ℝ → ℝ} (h : w143928 φ) (x : w560912 L) : (comp φ h x).v463997 = ∫ a, φ a ∂x.v008408 := by
  rw [v463997, w053346, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

theorem w344297 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (h : w143928 (φ + ψ)) (V x : w560912 L) :
    v078602 (comp φ hφ V) (v078602 (comp ψ hψ V) x) = v078602 (comp (φ + ψ) h V) x := by
  refine (w192795 (v812981 fun u v => w543562 h V fun b hb => ?_) (le_of_eq ?_)).symm
  · calc V.step b ⊓ x.step v = V.step b ⊓ (V.step b ⊓ x.step v) := by rw [← inf_assoc, inf_idem]
      _ ≤ (comp φ hφ V).step (φ b) ⊓ ((comp ψ hψ V).step (ψ b) ⊓ x.step v) :=
        inf_le_inf (w677939 hφ V le_rfl) (inf_le_inf_right _ (w677939  hψ V le_rfl))
      _ ≤ (comp φ hφ V).step (φ b) ⊓ (v078602 (comp ψ hψ V) x).step (ψ b + v) := inf_le_inf_left _ (w706848 ..)
      _ ≤ (v078602 (comp φ hφ V) (v078602 (comp ψ hψ V) x)).step (φ b + (ψ b + v)) := w706848 ..
      _ ≤ (v078602 (comp φ hφ V) (v078602 (comp ψ hψ V) x)).step (u + v) :=
        w560912.anti _ (by rw [Pi.add_apply] at hb; linarith)
  · simp only [w516820, w641032, Pi.add_apply]
    rw [integral_add (w306626 hφ V) (w306626 hψ V), add_assoc]

theorem w035470 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (h : w143928 (φ + ψ)) (x : w560912 L) :
    v078602 (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  simpa only [v740152, w352774] using w344297 φ ψ hφ hψ h x (const 0)

end w560912.w927665
end w357961
