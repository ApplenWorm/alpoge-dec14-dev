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
  exact le_iInf₂ fun c hc => le_iSup_of_le a
    (inf_le_inf_left _ (y.anti (by have := Set.mem_Iio.1 hc; linarith)))

theorem v812981 {x y z : w560912 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) :
    v078602 x y ≤ z := by
  intro c
  rw [w358225, z.left c]
  exact iInf₂_mono fun c' _ => iSup_le fun a =>
    (h a (c' - a)).trans_eq (congrArg z.step (by ring))

theorem v539261 {x x' y y' : w560912 L} (h : x ≤ x') (h' : y ≤ y') : v078602 x y ≤ v078602 x' y' :=
  v812981 fun a b => (inf_le_inf (h a) (h' b)).trans (w706848 x' y' a b)

theorem v740152 (x : w560912 L) (c : ℝ) : v078602 x (const c) = x.v933416 c := by
  refine le_antisymm (v812981 fun a b => ?_) fun d => ?_
  · rw [w328518, w683294]
    split_ifs with hb
    · exact inf_le_left.trans (x.anti (by linarith))
    · simp
  · simpa [w328518, w747297] using w706848 x (const c) (d - c) c

theorem w389737 (x y : w560912 L) (c : ℝ) : v078602 (x.v933416 c) y ≤ (v078602 x y).v933416 c :=
  v812981 fun a b => by
    rw [w328518, w328518]
    exact (w706848 x y (a - c) b).trans_eq (congrArg (v078602 x y).step (by ring))

theorem w795778 (x y : w560912 L) (c : ℝ) : v078602 (x.v933416 c) y = (v078602 x y).v933416 c := by
  refine le_antisymm (w389737 x y c) fun d => ?_
  simpa [w028171] using w389737 (x.v933416 c) y (-c) (d - c)

section Comp
variable {φ : ℝ → ℝ} (h : w143928 φ) (x : w560912 L) {a : ℝ}

theorem w677939 {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a := by
  rw [w900059]
  exact le_iSup₂_of_le b hb le_rfl

theorem w120236 {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c := by
  simp only [w900059, hc]
  exact le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le c (le_refl c) le_rfl)

theorem w378893 (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ := by
  simp [w900059, ha, x.top]

theorem w165091 (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ := by
  simp [w900059, fun b => not_le.2 (ha b)]

theorem w543562 {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) :
    (comp φ h x).step a ⊓ S ≤ T := by
  rw [w900059, iSup_subtype', inf_comm]
  rcases isEmpty_or_nonempty {b // b ∈ {b : ℝ | a ≤ φ b}} with hB | hB
  · simp
  exact (w694147.w140345 (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    S).trans_le (iSup_le fun b => (inf_comm _ _).trans_le (hS b b.2))

end Comp

private theorem w969813 {φ ψ χ : ℝ → ℝ} (hφ : w143928 φ) (hψ : w143928 ψ) (hχ : w143928 χ) (x : w560912 L)
    {a b c : ℝ} (hc : ∀ s t, a ≤ φ s → b ≤ ψ t → c ≤ χ (max s t)) :
    (comp φ hφ x).step a ⊓ (comp ψ hψ x).step b ≤ (comp χ hχ x).step c :=
  w543562 hφ x fun s hs => by
    rw [inf_comm]
    refine w543562 hψ x fun t ht => ?_
    refine le_trans ?_ (w677939 hχ x (hc s t hs ht))
    rcases le_total s t with hst | hst <;> simp [hst]

theorem v637671 (h : w143928 id) (x : w560912 L) : comp id h x = x :=
  w560912.ext (funext fun a => w120236 h x (c := a) fun _ => Iff.rfl)

theorem w967083 (t : ℝ≥0) (h : w143928 fun a => t * a) (x : w560912 L) : v563462 t x = comp _ h x := by
  refine w560912.ext (funext fun a => ?_)
  simp only [w994537, w683294]
  split_ifs with ht ha
  · exact (w378893 h x fun b => by simpa [ht] using ha).symm
  · exact (w165091 h x fun b => by simpa [ht] using not_le.1 ha).symm
  · have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    exact (w120236 h x fun b => (div_le_iff₀' ht').symm).symm

theorem w789865 (A : ℝ≥0) (h : w143928 fun a => max (-A) (min A a)) (x : w560912 L) :
    v311397 A x = comp _ h x := by
  refine w560912.ext (funext fun a => ?_)
  rw [w664324]
  have hA : (0 : ℝ) ≤ A := A.coe_nonneg
  split_ifs with h1 h2
  · exact (w378893 h x fun b => le_max_of_le_left h1).symm
  · refine (w120236 h x fun b => ⟨fun hb => ?_, fun hb => ?_⟩).symm
    · exact ((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _)
    · exact le_max_of_le_right (le_min h2 hb)
  · exact (w165091 h x fun b =>
      (max_le (by linarith) (min_le_left _ _)).trans_lt (not_le.1 h2)).symm

theorem w137357 {δ θ : ℝ} (hδ : 0 < δ) (h : w143928 fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : w560912 L) :
    v189190 δ θ hδ x = comp _ h x := by
  refine w560912.ext (funext fun a => ?_)
  rw [w722726]
  refine (w120236 h x fun b => ?_).symm
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ,
    le_sub_iff_add_le']

theorem w867610 {x y : w560912 L} {δ : ℝ} (h : x ≤ y.v933416 δ) :
    ∀ᵐ p ∂w663959 x y, p.1 ≤ p.2 + δ := by
  have h0 : ∀ q : ℚ, w663959 x y (Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ)) = 0 := fun q => by
    have hs : Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ) =
        Ici (q : ℝ) ×ˢ univ \ Ici (q : ℝ) ×ˢ Ici ((q : ℝ) - δ) := by
      ext; simp +contextual [Prod.le_def, lt_sub_iff_add_lt]
    rw [← measureReal_eq_zero_iff, hs, measureReal_sdiff (prod_mono subset_rfl (subset_univ _))
      (measurableSet_Ici.prod measurableSet_Ici), w229428, w076839,
      inf_eq_left.2 ((h q).trans_eq (by simp)), sub_self]
  refine ae_iff.2 (measure_mono_null (fun p hp => ?_) (measure_iUnion_null h0))
  obtain ⟨q, w094685, w423175⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, w423175.le, mem_Iio.2 (by linarith)⟩

theorem w811940 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1) (w663959 x y) :=
  (w317781 x y).integrable one_le_two

theorem w495244 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.2) (w663959 x y) :=
  (w039952 x y).integrable one_le_two

theorem w858248 (x y : w560912 L) : x.v463997 = ∫ p, p.1 ∂w663959 x y := by
  rw [v463997, ← w687610 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem w734201 (x y : w560912 L) : y.v463997 = ∫ p, p.2 ∂w663959 x y := by
  rw [v463997, ← w362420 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem w192795 {x y : w560912 L} (h : x ≤ y) (hm : y.v463997 ≤ x.v463997) : x = y := by
  have hle : ∀ᵐ p ∂w663959 x y, p.1 ≤ p.2 := by
    simpa using w867610 (x := x) (y := y) (δ := 0) (by simpa using h)
  have heq := (integral_eq_iff_of_ae_le (w811940 x y) (w495244 x y) hle).1
    (le_antisymm (integral_mono_ae (w811940 x y) (w495244 x y) hle)
      (by rwa [← w858248, ← w734201]))
  refine w560912.ext (funext fun a => w919496.w088851 (h a) ?_)
  rw [← w509481 x y a, ← w229428 x y a]
  exact (congrArg ENNReal.toReal (measure_congr
    (eventuallyEqSet_iff.2 (heq.mono fun p hp => by simp [hp])))).symm.le

theorem w516820 (x y : w560912 L) : (v078602 x y).v463997 = x.v463997 + y.v463997 := by
  rw [v463997, w862918, integral_map (by fun_prop) (by fun_prop),
    integral_add (w811940 x y) (w495244 x y), ← w858248, ← w734201]

theorem w053346 {φ : ℝ → ℝ} (h : w143928 φ) (x : w560912 L) : (comp φ h x).v008408 = x.v008408.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  rw [v008408, w658064 φ φ h h x x, Measure.map_map measurable_fst (by fun_prop), v008408,
    Measure.map_map hφ measurable_fst]
  rfl

theorem w306626 {φ : ℝ → ℝ} (h : w143928 φ) (x : w560912 L) : Integrable φ x.v008408 := by
  obtain ⟨C, hC⟩ := h.w127987
  refine Integrable.mono'
    (((integrable_const 1).add ((w292617 x).integrable one_le_two).abs).const_mul C)
    h.mono.measurable.aestronglyMeasurable (ae_of_all _ fun a => ?_)
  simpa [Real.norm_eq_abs] using hC a

theorem w641032 {φ : ℝ → ℝ} (h : w143928 φ) (x : w560912 L) : (comp φ h x).v463997 = ∫ a, φ a ∂x.v008408 := by
  rw [v463997, w053346, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

private theorem w946506 {φ ψ : ℝ → ℝ} (hφ : w143928 φ) (hψ : w143928 ψ) (h : w143928 (φ + ψ))
    (x : w560912 L) : (comp (φ + ψ) h x).v463997 = (comp φ hφ x).v463997 + (comp ψ hψ x).v463997 := by
  rw [w641032, w641032, w641032]
  exact integral_add (w306626 hφ x) (w306626 hψ x)

theorem w344297 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (h : w143928 (φ + ψ)) (V x : w560912 L) :
    v078602 (comp φ hφ V) (v078602 (comp ψ hψ V) x) = v078602 (comp (φ + ψ) h V) x := by
  refine (w192795 (v812981 fun a b => w543562 h V fun s hs => ?_) ?_).symm
  · have hs' : a ≤ φ s + ψ s := hs
    refine le_trans ?_ ((w706848 _ _ (φ s) (ψ s + b)).trans ((v078602 _ _).anti (by linarith)))
    exact le_inf (inf_le_left.trans (w677939 hφ V le_rfl))
      ((inf_le_inf_right _ (w677939 hψ V le_rfl)).trans (w706848 _ x (ψ s) b))
  · rw [w516820, w516820, w516820, w946506 hφ hψ, add_assoc]

theorem w035470 (φ ψ : ℝ → ℝ) (hφ : w143928 φ) (hψ : w143928 ψ) (h : w143928 (φ + ψ)) (x : w560912 L) :
    v078602 (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  refine w192795 (v812981 fun a b => w969813 hφ hψ h x fun s t hs ht => ?_) ?_
  · exact add_le_add (hs.trans (hφ.mono (le_max_left s t))) (ht.trans (hψ.mono (le_max_right s t)))
  · rw [w516820, w946506 hφ hψ]

end w560912.w927665
end w357961
