module

public import P.M81603

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w575358
variable {L : Type*} [w694147 L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι]
  [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem w905682 (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop hs)).congr h) (w694147.w446637 hu)

theorem w975964 (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun i => (hm i).nullMeasurableSet) hs
      ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)).congr h) (w694147.w630051 hu)
end Limits

def w098123 (x y : w560912 L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : w560912 L)

theorem w727895 : Antitone (w098123 x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem w304445 (p : ℝ × ℝ) : (w663959 x y).real (Ici p) = val (w098123 x y p) :=
  Ici_prod_eq p ▸ w076839 x y p.1 p.2

theorem w060675 {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    w098123 x y p ⊓ s.sup (fun i => w098123 x y (f i)) = s.sup fun i => w098123 x y (p ⊔ f i) := by
  classical
  simpa [w098123, Finset.sup_image, Function.comp_def] using w526293 x.anti y.anti {p} (s.image f)

theorem w626391 {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (w663959 x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => w098123 x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [w694147.val_bot]
  | insert j s hj ih =>
    have e1 := measureReal_union_add_inter (μ := w663959 x y) (s := Ici (f j))
      (Finset.measurableSet_biUnion s fun i _ => measurableSet_Ici (a := f i))
      (measure_ne_top _ _) (measure_ne_top _ _)
    have e2 := w919496.w391512 (w098123 x y (f j)) (s.sup fun i => w098123 x y (f i))
    simp only [inter_iUnion₂, Ici_inter_Ici, ih, w304445] at e1
    rw [w060675] at e2
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem w004431 {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (w663959 x y).real (⋃ i, Ici (f i)) = val (⨆ i, w098123 x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  exact w905682
    (fun _ _ h => iUnion₂_mono' fun i hi => ⟨i, Finset.mem_of_subset h hi, le_rfl⟩)
    (fun _ _ h => biSup_mono fun _ => Finset.mem_of_subset h)
    fun t => by rw [w626391, Finset.sup_eq_iSup]

theorem w804176 {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ)
    (g : κ → ℝ × ℝ) :
    (w663959 x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) =
      val ((⨆ i, w098123 x y (f i)) ⊓ ⨆ k, w098123 x y (g k)) := by
  have e1 := measureReal_union_add_inter (μ := w663959 x y) (s := ⋃ i, Ici (f i))
    (MeasurableSet.iUnion fun k => measurableSet_Ici (a := g k))
  have w694113 := w004431 x y (Sum.elim f g)
  simp only [iUnion_sum, iSup_sum, Sum.elim_inl, Sum.elim_inr] at w694113
  rw [w004431 x y f, w004431 x y g] at e1
  linarith [w919496.w391512 (⨆ i, w098123 x y (f i)) (⨆ k, w098123 x y (g k))]

theorem w323597 (a : ℝ) : ⨆ n : ℕ, w098123 x y (a, -n) = x.step a := by
  have hm : Monotone fun n : ℕ => y.step (-n) := fun _ _ h => y.anti (by simpa)
  have htop : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun b =>
    (exists_nat_ge (-b)).elim fun n hn =>
      (y.anti (neg_le.1 hn)).trans (le_iSup (fun n : ℕ => y.step (-n)) n)
  exact (w694147.w140345 hm.directed_le (x.step a)).symm.trans (by rw [htop, inf_top_eq])

theorem w334770 (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => (exists_nat_ge (-p.2)).imp fun n hn => ⟨h, neg_le.1 hn⟩⟩

def w652623 (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (w652623 c) := inferInstanceAs (Countable {q : ℚ × ℚ // c < q.1 + q.2})

def w652623.v749107 {c : ℝ} (q : w652623 c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem w965236 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : w652623 c, q.v749107 ≤ p := by
  obtain ⟨q₁, h₁, h₁'⟩ := exists_rat_btwn (show p.1 - (p.1 + p.2 - c) / 2 < p.1 by linarith)
  obtain ⟨q₂, h₂, h₂'⟩ := exists_rat_btwn (show p.2 - (p.1 + p.2 - c) / 2 < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by push_cast; linarith⟩, h₁'.le, h₂'.le⟩

theorem w952083 (c : ℝ) : ⋃ q : w652623 c, Ici q.v749107 = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, hq⟩ => (show c < q.v749107.1 + q.v749107.2 from q.2).trans_le (add_le_add hq.1 hq.2),
    w965236⟩

def w755921 (c : ℝ) : L := ⨆ q : w652623 c, w098123 x y q.v749107

theorem w317942 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : w098123 x y p ≤ w755921 x y c := by
  obtain ⟨q, hq⟩ := w965236 h
  exact (w727895 x y hq).trans (le_iSup (fun q : w652623 c => w098123 x y q.v749107) q)

theorem w352381 : Antitone (w755921 x y) := fun _ _ h =>
  iSup_le fun q => w317942 x y (h.trans_lt (show _ < q.v749107.1 + q.v749107.2 from q.2))

theorem w815306 (a c : ℝ) :
    (w663959 x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ w755921 x y c) := by
  simpa only [w334770, w952083, w323597, w755921] using
    w804176 x y (fun n : ℕ => (a, (-n : ℝ))) (fun q : w652623 c => q.v749107)

theorem w942934 (c : ℝ) : (v078602 x y).step c = ⨅ c' : Iio c, w755921 x y c' := by
  rw [w358225]
  apply le_antisymm
  · refine le_iInf fun c' => ?_
    obtain ⟨m, h1, h2⟩ := exists_between c'.2
    exact (iInf₂_le m h2).trans (iSup_le fun a => w317942 x y (p := (a, m - a)) (by simpa))
  · refine le_iInf₂ fun c' hc' => (iInf_le _ ⟨c', hc'⟩).trans (iSup_le fun q => ?_)
    have hle : ((q.v749107.1, c' - q.v749107.1) : ℝ × ℝ) ≤ q.v749107 :=
      ⟨le_rfl, sub_le_iff_le_add'.2 (show c' < q.v749107.1 + q.v749107.2 from q.2).le⟩
    exact (w727895 x y hle).trans (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) q.v749107.1)

theorem w793837 : w663959 x (v078602 x y) = (w663959 x y).map fun p => (p.1, p.1 + p.2) := by
  refine w562734 x (v078602 x y) fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  obtain ⟨d, hd, hdb, hdt⟩ := exists_seq_strictMono_tendsto b
  have hpre : (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) ⁻¹' (Ici a ×ˢ Ici b) =
      ⋂ n, ({p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2}) :=
    ext fun p => ⟨fun h => mem_iInter.2 fun n => ⟨h.1, (hdb n).trans_le h.2⟩,
      fun h => ⟨(mem_iInter.1 h 0).1, le_of_tendsto' hdt fun n => (mem_iInter.1 h n).2.le⟩⟩
  rw [hpre, w975964 (s := fun n => {p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2})
    (u := fun n => x.step a ⊓ w755921 x y (d n)) (fun _ => by measurability)
    (fun _ _ h => inter_subset_inter_right _ fun _ hp => (hd.monotone h).trans_lt hp)
    (fun _ _ h => inf_le_inf_left _ (w352381 x y (hd.monotone h)))
    (fun n => w815306 x y a (d n)), ← inf_iInf, w942934]
  congr 2
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun n => iInf_le_of_le ⟨d n, hdb n⟩ le_rfl)
  obtain ⟨n, hn⟩ := (hdt.eventually (lt_mem_nhds c'.2)).exists
  exact iInf_le_of_le n (w352381 x y hn.le)

theorem w862918 : (v078602 x y).v008408 = (w663959 x y).map fun p => p.1 + p.2 := by
  rw [← w362420 x (v078602 x y), w793837, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end w357961.w560912.w575358
