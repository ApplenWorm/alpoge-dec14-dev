module

public import P.M81603

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w575358
variable {L : Type*} [w694147 L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι] [Nonempty ι]
  [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem w905682 (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hs)
  exact tendsto_nhds_unique (lim.congr h) (w694147.w446637 hu)

theorem w975964 (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) hs ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)
  exact tendsto_nhds_unique (lim.congr h) (w694147.w630051 hu)
end Limits

def w098123 (x y : w560912 L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : w560912 L)

theorem w727895 : Antitone (w098123 x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem w304445 (p : ℝ × ℝ) : (w663959 x y).real (Ici p) = val (w098123 x y p) := by
  rw [w098123, ← w076839, Ici_prod_Ici]

theorem w060675 {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    w098123 x y p ⊓ s.sup (fun i => w098123 x y (f i)) = s.sup fun i => w098123 x y (p ⊔ f i) := by
  classical
  have h := w526293 x.anti y.anti {p} (s.image f)
  rw [Finset.sup_singleton, Finset.sup_image, Finset.singleton_product, Finset.sup_map, Finset.sup_image] at h
  exact h

theorem w626391 {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (w663959 x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => w098123 x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [w694147.val_bot]
  | insert j s _ ih =>
    have w766448 := measureReal_union_add_inter (μ := w663959 x y) (s := Ici (f j)) (t := ⋃ i ∈ s, Ici (f i))
      (s.measurableSet_biUnion fun i _ => measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
    have w391512 := w919496.w391512 (w098123 x y (f j)) (s.sup fun i => w098123 x y (f i))
    simp only [inter_iUnion, Ici_inter_Ici] at w766448
    rw [w060675] at w391512
    rw [ih, ih, w304445] at w766448
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem w004431 {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (w663959 x y).real (⋃ i, Ici (f i)) = val (⨆ i, w098123 x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  refine w905682 (fun s t h => biUnion_subset_biUnion_left h) (fun s t h => biSup_mono h) fun s => ?_
  rw [w626391, Finset.sup_eq_iSup]

theorem w804176 {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ) (g : κ → ℝ × ℝ) :
    (w663959 x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) = val ((⨆ i, w098123 x y (f i)) ⊓ ⨆ k, w098123 x y (g k)) := by
  have w766448 := measureReal_union_add_inter (μ := w663959 x y) (s := ⋃ i, Ici (f i)) (t := ⋃ k, Ici (g k))
    (.iUnion fun _ => measurableSet_Ici)
  have w391512 := w919496.w391512 (⨆ i, w098123 x y (f i)) (⨆ k, w098123 x y (g k))
  have both := w004431 x y (Sum.elim f g)
  rw [iUnion_sum, iSup_sum] at both
  simp only [Sum.elim_inl, Sum.elim_inr] at both
  rw [both, w004431, w004431] at w766448
  linarith

theorem w323597 (a : ℝ) : ⨆ n : ℕ, w098123 x y (a, -n) = x.step a := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  have top : ⨆ n : ℕ, y.step (-n) = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun b => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    exact le_iSup_of_le n (y.anti (by linarith))
  simp only [w098123]
  rw [← w694147.w140345 mono.directed_le, top, inf_top_eq]

theorem w334770 (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-p.2)
  exact ⟨n, h, by linarith⟩

def w652623 (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (w652623 c) := Subtype.countable

def w652623.v749107 {c : ℝ} (q : w652623 c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem w965236 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : w652623 c, q.v749107 ≤ p := by
  obtain ⟨q₁, l₁, r₁⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 h)
  obtain ⟨q₂, l₂, r₂⟩ := exists_rat_btwn (show c - q₁ < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by linarith⟩, r₁.le, r₂.le⟩

theorem w952083 (c : ℝ) : ⋃ q : w652623 c, Ici q.v749107 = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, h⟩ => q.2.trans_le (add_le_add h.1 h.2), w965236⟩

def w755921 (c : ℝ) : L := ⨆ q : w652623 c, w098123 x y q.v749107

theorem w317942 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : w098123 x y p ≤ w755921 x y c :=
  (w965236 h).elim fun q hq => le_iSup_of_le q (w727895 x y hq)

theorem w352381 : Antitone (w755921 x y) := fun _ _ h => iSup_le fun q => w317942 x y (h.trans_lt q.2)

theorem w815306 (a c : ℝ) :
    (w663959 x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ w755921 x y c) := by
  rw [← w334770, ← w952083, w804176, w323597, w755921]

theorem w942934 (c : ℝ) : (v078602 x y).step c = ⨅ c' : Iio c, w755921 x y c' := by
  rw [w358225, iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => w317942 x y (p := (a, d - a)) (by simpa using l))
  · exact le_iSup_of_le q.v749107.1 (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 q.2.le)))

theorem w793837 : w663959 x (v078602 x y) = (w663959 x y).map fun p => (p.1, p.1 + p.2) :=
  w562734 _ _ fun a c => by
    have : Nonempty (Iio c) := nonempty_Iio.to_subtype
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), w942934, inf_iInf,
      ← w975964 (s := fun c' : Iio c => {p : ℝ × ℝ | a ≤ p.1} ∩ {p : ℝ × ℝ | c' < p.1 + p.2})
        (fun _ => by measurability)
        (fun c₁ c₂ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
        (fun c₁ c₂ l => inf_le_inf_left _ (w352381 x y (Subtype.coe_le_coe.2 l))) fun c' => w815306 x y a c',
      ← inter_iInter]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iio]
    exact and_congr_right fun _ => ⟨fun h b hb => hb.trans_le h, le_of_forall_lt⟩

theorem w862918 : (v078602 x y).v008408 = (w663959 x y).map fun p => p.1 + p.2 := by
  rw [← w362420 x (v078602 x y), w793837, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end w357961.w560912.w575358
