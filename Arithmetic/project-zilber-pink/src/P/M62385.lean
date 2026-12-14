module

public import P.M56139
public import P.M50206

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961
namespace v887503
open w529494 w919496
variable {L : Type*} [Lattice L] [w529494 L]

theorem w916921 (F G : v887503 L) (r : ℝ) : 0 ≤ w282760 F G r := w858848 _ _

theorem w581343 (F G : v887503 L) : Antitone (w282760 F G) :=
  fun _ _ h => w895721 _ (G.w728060 h)

theorem w375710 (F G : v887503 L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (w282760 F G r + w282760 G F r) := by
  rw [w299754, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (w916921 F G r) (w916921 G F r)))]

theorem w569229 {a : L} (ha : ∀ s, 0 ≤ s → a ≤ w529494.shift s a) :
    Monotone fun s => w529494.shift s a := fun s t h => by
  simpa [← w529494.shift_add] using (w529494.shift s).monotone (ha (t - s) (sub_nonneg.2 h))

theorem w744598 (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ w529494.shift s a)
    {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (w529494.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (w529494.shift r a)) (Ioi 0) :=
  hf.mono' (Antitone.measurable fun _ _ h =>
    w895721 x (w569229 ha h)).aestronglyMeasurable
    (.of_forall fun r => (Real.norm_of_nonneg (w858848 _ _)).trans_le (h r))

theorem w113597 (F G : v887503 L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊓ G.pt ≤ w529494.shift s (F.pt ⊓ G.pt) :=
  (inf_le_inf (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_inf _ _ _).symm

theorem w186558 (F G : v887503 L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊔ G.pt ≤ w529494.shift s (F.pt ⊔ G.pt) :=
  (sup_le_sup (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_sup _ _ _).symm

def v467638 (F G : v887503 L) : v887503 L where
  pt := F.pt ⊓ G.pt
  chain := w113597 F G
  w342715 := w744598 _ w529494.w944690 F.w342715 fun _ => w473026 inf_le_left _
  w217880 := w744598 _ (w113597 F G) (Integrable.add F.w217880 G.w217880) fun _ =>
    (congrArg (rel _) (OrderIso.map_inf _ _ _)).trans_le (w449074 _ _ _)

def v479243 (F G : v887503 L) : v887503 L where
  pt := F.pt ⊔ G.pt
  chain := w186558 F G
  w342715 := w744598 _ w529494.w944690 (Integrable.add F.w342715 G.w342715)
    fun _ => w055940 _ _ _
  w217880 := w744598 _ (w186558 F G) F.w217880
    fun r => w895721 _ ((w529494.shift r).monotone le_sup_left)

@[simp] theorem w486578 (F G : v887503 L) : (F.v467638 G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem w658198 (F G : v887503 L) : (F.v479243 G).pt = F.pt ⊔ G.pt := rfl

private theorem w350133 (H A B : v887503 L) (r : ℝ) :
    w282760 H (A.v479243 B) r + w282760 (A.v479243 B) H r + (w282760 H (A.v467638 B) r + w282760 (A.v467638 B) H r) ≤
      w282760 H A r + w282760 A H r + (w282760 H B r + w282760 B H r) := by
  simp only [w282760, rel, w658198, w486578, OrderIso.map_sup, OrderIso.map_inf,
    inf_comm _ (w529494.shift r H.pt)]
  linarith [w982858 H.pt (w529494.shift r A.pt) (w529494.shift r B.pt),
    w982858 (w529494.shift r H.pt) A.pt B.pt, w919496.w391512 A.pt B.pt]

private theorem w427055 (F G : v887503 L) :
    IntegrableOn (fun r => w282760 F G r + w282760 G F r) (Ioi 0) :=
  Integrable.add (w119537 F G) (w119537 G F)

theorem w453993 (H A B : v887503 L) :
    dist H (A.v479243 B) ^ 2 + dist H (A.v467638 B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  simp only [w375710, ← mul_add]
  rw [← integral_add (w427055 H _) (w427055 H _),
    ← integral_add (w427055 H _) (w427055 H _)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ((w427055 H _).add
    (w427055 H _)) ((w427055 H _).add (w427055 H _))
    measurableSet_Ioi fun r _ => w350133 H A B r) zero_le_two

theorem w049956 (F : v887503 L) (s t : ℝ) :
    rel (w529494.shift s F.pt) (w529494.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · exact (w644840 (F.w728060 h)).trans_le (mul_nonneg (abs_nonneg _) w529494.w725575)
  · rw [rel, inf_eq_right.2 (F.w728060 h), w529494.w439090, w529494.w439090,
      abs_of_nonneg (sub_nonneg.2 h)]
    linarith

theorem w017907 (F G : v887503 L) (s t : ℝ) :
    dist ((F.shift s).v467638 G) ((F.shift t).v467638 G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ,
      ((F.shift s).v467638 G).pt ≤ w529494.shift |s - t| ((F.shift t).v467638 G).pt := fun s t => by
    simpa [← w529494.shift_add] using inf_le_inf (F.w728060
      (by linarith [le_abs_self (s - t)] : s ≤ |s - t| + t)) (G.chain _ (abs_nonneg _))
  exact w980220 (abs_nonneg _) (key s t) (abs_sub_comm s t ▸ key t s)

theorem w278460 (F G : v887503 L) : Continuous fun s => (F.shift s).v467638 G :=
  (LipschitzWith.of_dist_le' fun s t =>
    (w017907 F G s t).trans_eq (by rw [Real.dist_eq, mul_comm])).continuous

private theorem w207883 (F G : v887503 L) (s : ℝ) :
    ∫ r in Ioi (0:ℝ), w282760 G (F.shift s) r = ∫ u in Ioi s, w282760 G F u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_add_right_eq_self _ s]
  congr 1 with r
  simp [Set.indicator, w282760, ← w529494.shift_add]

theorem w128851 (F G : v887503 L) : Tendsto (fun s => (F.shift s).v467638 G) atTop (𝓝 G) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hg := ((tendsto_setIntegral_of_antitone (μ := volume) (f := w282760 G F)
    (fun _ => measurableSet_Ioi) (fun _ _ h => Ioi_subset_Ioi h)
    ⟨0, w119537 G F⟩).const_mul 2).sqrt
  simp only [(iInter_eq_empty_iff (f := (Ioi : ℝ → Set ℝ))).2 fun x => ⟨x, lt_irrefl x⟩,
    Measure.restrict_empty, integral_zero_measure, mul_zero, Real.sqrt_zero] at hg
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) hg
  rw [← w207883 F G s]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ((w375710 _ _).trans_le ?_))
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (w427055 _ _)
    (w119537 _ _) measurableSet_Ioi fun r hr => ?_) zero_le_two
  have h := w449074 G.pt (w529494.shift r (F.shift s).pt) (w529494.shift r G.pt)
  rw [w644840 (G.chain r hr.le)] at h
  simp only [w282760, w486578, OrderIso.map_inf, w644840 (inf_le_right.trans (G.chain r hr.le))]
  linarith

end v887503
end w357961
